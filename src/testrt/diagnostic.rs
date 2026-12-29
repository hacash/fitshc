//! Machine-readable failure facts, independent of rendered error messages.
//! The lock deliberately omits human wording, source paths, PCs and code hashes.
use super::dispatch::fail_kind_text;
use crate::runner::Receipt;
use crate::vm::{Value, diag::ExitObservation};
use serde_json::{Value as Json, json};

/// A trap identifies a more specific cause than its surrounding entry.
/// Entry hops are recorded from the innermost to the outermost failure.
pub(super) fn cause(obs: &ExitObservation) -> u16 {
    obs.trap
        .as_ref()
        .map(|trap| trap.code)
        .or_else(|| obs.chain.first().map(|hop| hop.code))
        .unwrap_or(obs.code)
}

fn value_key(value: &Value) -> Json {
    // Preserve widths and the original bytes, even for large unsigned integers
    // and printable strings. Compound results are runtime-only values.
    let data = match value {
        Value::Nil => Json::Null,
        Value::Bool(b) => json!(b),
        Value::U8(n) => json!(n),
        Value::U16(n) => json!(n),
        Value::U32(n) => json!(n),
        Value::U64(n) => json!(n),
        Value::U128(n) => json!(n.to_string()),
        Value::Bytes(bytes) => json!(hex::encode(bytes)),
        Value::Address(addr) => json!(hex::encode(addr.as_bytes())),
        Value::Tuple(t) => Json::Array(t.as_slice().iter().map(value_key).collect()),
        Value::Compo(c) if c.is_list() => c
            .with_list(|xs| Ok(Json::Array(xs.iter().map(value_key).collect())))
            .unwrap_or(Json::Null),
        Value::Compo(c) => c
            .with_map(|pairs| {
                Ok(Json::Object(
                    pairs
                        .iter()
                        .map(|(key, v)| (hex::encode(key), value_key(v)))
                        .collect(),
                ))
            })
            .unwrap_or(Json::Null),
        Value::Handle(_) => Json::Null,
    };
    json!({ "type": value.ty().name(), "data": data })
}

pub fn failure_key(receipt: &Receipt) -> Json {
    use hvm::diag::ExitKind;
    let mut key = json!({});
    if let Some(failure) = &receipt.failure {
        key["stage"] = json!(failure.stage.as_str());
        key["exit"] = json!(match failure.kind {
            ExitKind::Revert => "revert",
            ExitKind::Fault => "fault",
            ExitKind::Abort => "abort",
        });
        key["code"] = json!(failure.code);
        key["origin"] = json!(failure.origin);
        if let Some(class) = failure.class {
            key["class"] = json!(class);
        }
    }
    if let Some(obs) = &receipt.exit_obs {
        key["vm"] = json!(obs.code);
        key["cause"] = json!(cause(obs));
        key["kind"] = json!(fail_kind_text(obs));
        if let Some(trap) = &obs.trap {
            key["depth"] = json!(trap.depth);
            if let Some(value) = &trap.value {
                key["value"] = value_key(value);
            }
        } else if let Some(value) = &obs.returned {
            key["value"] = value_key(value);
        }
        if let Some(host) = &obs.host {
            key["host"] = json!({ "action": host.kind, "code":host.code,
                "origin":host.origin, "class":host.class, "revert":host.revert });
        }
    }
    key.sort_all_objects();
    key
}
