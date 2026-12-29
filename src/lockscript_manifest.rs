//! Encode the compiled lockscript and Merkle proofs for the build artifacts.
use crate::vm::fitshc::CompiledLockscript;
use serde_json::{Value, json};

pub fn lockscript_manifest_json(script: &CompiledLockscript) -> Value {
    let leaves: Vec<Value> = script
        .leaves
        .iter()
        .map(|leaf| {
            let proof: Vec<Value> = leaf
                .proof
                .as_list()
                .iter()
                .map(|p| {
                    json!({
                        "posi": p.posi.uint(),
                        "hash": format!("0x{}", hex::encode(p.hash.as_bytes())),
                    })
                })
                .collect();
            let libs: Vec<String> = leaf.libs.iter().map(|a| a.to_readable()).collect();
            json!({
                "index": leaf.index,
                "name": leaf.name,
                "lockbox": format!("0x{}", hex::encode(&leaf.lockbox)),
                "leaf_hash": format!("0x{}", hex::encode(leaf.leaf_hash.as_bytes())),
                "proof": proof,
                "libs": libs,
            })
        })
        .collect();
    json!({
        "lockscript": script.name,
        "address": script.address.to_readable(),
        "codeconf": script.codeconf,
        "leaves": leaves,
    })
}
