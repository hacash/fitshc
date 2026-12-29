//! Fetch a storage quote from a configured node.
use super::{NodeQuote, parse_operation_quote, parse_quote};

/// Supply raw bytes. The node applies the operation-specific allowance.
pub fn fetch_quote(api: &str, charge_bytes: u64) -> Result<NodeQuote, String> {
    fetch_operation(api, charge_bytes, "deploy")
}

pub fn fetch_update_quote(api: &str, charge_bytes: u64) -> Result<NodeQuote, String> {
    fetch_operation(api, charge_bytes, "update")
}

fn fetch_operation(api: &str, charge_bytes: u64, operation: &str) -> Result<NodeQuote, String> {
    let base = api.trim_end_matches('/');
    if base.ends_with("/query") {
        let url = format!("{base}/contract/storage_fee?charge_bytes={charge_bytes}");
        return parse_quote(&http_get(&url)?).map_err(|e| format!("{url}: {e}"));
    }
    let url =
        format!("{base}/contract/storage_fee?charge_bytes={charge_bytes}&operation={operation}");
    let (status, body) = http_response(&url)?;
    // Only retry a read on the same origin for an explicit missing Next route.
    let missing = matches!(status, 200 | 404)
        && serde_json::from_str::<serde_json::Value>(&body).map_or(status == 404, |v| {
            match v.get("code") {
                Some(code) if !code.is_null() => v["ret"] == 1 && code == "route_not_found",
                _ => status == 404 || (v["ret"] == 1 && v["err"] == "404 Not Found"),
            }
        });
    if missing && !base.ends_with("/v2") {
        let legacy = format!("{base}/query/contract/storage_fee?charge_bytes={charge_bytes}");
        return parse_quote(&http_get(&legacy)?).map_err(|e| format!("{legacy}: {e}"));
    }
    if status != 200 {
        return Err(format!(
            "storage fee query {url} returned HTTP {status}: {body}"
        ));
    }
    parse_operation_quote(&body, Some((charge_bytes, operation))).map_err(|e| format!("{url}: {e}"))
}

pub fn http_get(url: &str) -> Result<String, String> {
    match http_response(url)? {
        (200, body) => Ok(body),
        (status, body) => Err(format!(
            "storage fee query {url} returned HTTP {status}: {body}"
        )),
    }
}

fn http_response(url: &str) -> Result<(u16, String), String> {
    if !url.starts_with("http://") {
        return Err(format!("deploy quotes use http:// URLs, got {url}"));
    }
    let agent = ureq::Agent::new_with_config(
        ureq::Agent::config_builder()
            .http_status_as_error(false)
            .max_redirects(0)
            .proxy(None)
            .timeout_global(Some(std::time::Duration::from_secs(10)))
            .build(),
    );
    let mut response = agent
        .get(url)
        .header("Accept", "application/json")
        .call()
        .map_err(|e| format!("storage fee request {url}: {e}"))?;
    let body = response
        .body_mut()
        .with_config()
        .limit(1024 * 1024)
        .read_to_vec()
        .map_err(|e| format!("read storage fee response: {e}"))?;
    Ok((
        response.status().as_u16(),
        String::from_utf8(body).map_err(|_| "invalid storage fee response encoding")?,
    ))
}
