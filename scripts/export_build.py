"""Export the static FitSH workspace into a new directory (Python 3.11+)."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[2]
MEMBERS = [
    "base/sys", "base/field", "base/field/field-derive", "protocol/field",
    "protocol/policy", "protocol/sys", "hvm/address",
    "hvm/wire", "hvm/codegen", "fitshc/compiler", "fitshc/view", "fitshc",
]


def table(name, values):
    def literal(value):
        if isinstance(value, dict):
            return "{ " + ", ".join(f"{k} = {literal(v)}" for k, v in value.items()) + " }"
        return json.dumps(value)

    return f"[{name}]\n" + "".join(f"{k} = {literal(v)}\n" for k, v in values.items())


def manifest(member):
    source = ROOT / member
    data = tomllib.loads((source / "Cargo.toml").read_text())
    workspace = tomllib.loads((ROOT / member.split("/")[0] / "Cargo.toml").read_text())
    package = data["package"]
    for key in ("version", "edition"):
        if package[key] == {"workspace": True}:
            package[key] = workspace["workspace"]["package"][key]
    features = data.get("features", {})
    deps = data["dependencies"]
    disabled = []
    if member == "fitshc":
        build = features["build"]
        keep = {edge.removeprefix("dep:").split("/")[0] for edge in build}
        deps = {name: spec for name, spec in deps.items() if name in keep or not isinstance(spec, dict) or not spec.get("optional")}
        disabled = sorted(set(features) - {"build", "default"})
        features = {"default": ["build"], "build": build}
    elif member == "fitshc/compiler":
        disabled = ["deploy-action"]
        del features["deploy-action"]
    elif member == "hvm/wire":
        disabled = ["actions"]
        del features["actions"], deps["base"], deps["action-derive"]
    elif member == "protocol/sys":
        # vmwire needs the protocol error catalog without account support.
        disabled = ["accounts", "secp-static-context"]
        features = {"default": []}
        deps = {"hacash-sys": deps["hacash-sys"]}
    elif member == "protocol/field":
        disabled = ["signing"]
        features = {"default": []}
        del deps["protocol-sys"]
    text = table("package", package) + table("features", features) + table("dependencies", deps)
    if "lib" in data:
        text += table("lib", data["lib"])
    if "lints" in data:
        text += table("lints.rust", data["lints"]["rust"])
    if disabled:
        # Recognize the cfg names in shared sources without exposing unusable features.
        values = ", ".join(map(json.dumps, disabled))
        text += table("lints.rust", {"unexpected_cfgs": {
            "level": "warn", "check-cfg": [f"cfg(feature, values({values}))"]}})
    if member == "base/sys":
        text += table("target.'cfg(unix)'.dependencies", data["target"]["cfg(unix)"]["dependencies"])
    return text


def export(destination):
    destination.mkdir(parents=True)
    for member in MEMBERS:
        source, target = ROOT / member, destination / member
        shutil.copytree(source / "src", target / "src")
        (target / "Cargo.toml").write_text(manifest(member))
    shutil.copytree(ROOT / "fitshc/shared", destination / "fitshc/shared")
    shutil.copy2(ROOT / "fitshc/compiler/README.md", destination / "fitshc/compiler")
    (destination / "Cargo.toml").write_text(table("workspace", {
        "resolver": "2", "members": MEMBERS, "default-members": ["fitshc"]}))
    # Cargo prunes unused entries while retaining the repository's pinned versions.
    shutil.copy2(ROOT / "fitshc/Cargo.lock", destination)
    subprocess.run(["cargo", "tree", "-p", "fitshc"], cwd=destination,
                   check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    export(parser.parse_args().destination)
