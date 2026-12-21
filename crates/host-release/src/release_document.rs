//! Read a GitHub release document within the consumer's remaining time budget.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn seconds_field(raw: &[u8]) -> (valid: bool)
    ensures valid == (0 < raw.len() <= 18 && forall |i:int| 0 <= i < raw.len()
        ==> 48 <= #[trigger] raw@[i] <= 57),
{
    if raw.is_empty() || raw.len() > 18 { return false; }
    let mut i = 0;
    while i < raw.len()
        invariant 0 < raw.len() <= 18, i <= raw.len(),
            forall |j:int| 0 <= j < i ==> 48 <= #[trigger] raw@[j] <= 57,
        decreases raw.len() - i,
    {
        if raw[i] < 48 || raw[i] > 57 { return false; }
        i += 1;
    }
    true
}

/// Absolute dates are observed as signed seconds from the Unix epoch.
pub enum RetryAfter { Absent, Seconds(u64), Date(i128), Invalid }

pub fn retry_bounds(after: RetryAfter, exhausted: bool, reset: Option<Option<u64>>, now: i128)
    -> (out: Result<(Option<i128>, Option<i128>), &'static str>)
    requires
        -(u64::MAX as int) <= now <= u64::MAX,
        after matches RetryAfter::Date(t) ==> -(u64::MAX as int) <= t <= u64::MAX,
    ensures
        (out == Err("invalid GitHub Retry-After header")) == (after is Invalid),
        (out == Err("invalid GitHub X-RateLimit-Reset header")) ==
            (!(after is Invalid) && exhausted && reset == Some(None)),
        out.is_ok() == (!(after is Invalid) && (!exhausted || reset != Some(None))),
        out matches Ok((wait, limit)) ==> (
            match after {
                RetryAfter::Absent => wait.is_none(),
                RetryAfter::Seconds(s) => wait == Some(s as i128),
                RetryAfter::Date(t) => wait.is_some() && wait.unwrap() == t - now,
                RetryAfter::Invalid => false,
            }) && (
                if exhausted && reset.is_some() {
                    limit.is_some() && limit.unwrap() == reset.unwrap().unwrap() - now + 1
                } else { limit.is_none() }
            ),
{
    let wait = match after {
        RetryAfter::Absent => None,
        RetryAfter::Seconds(s) => Some(s as i128),
        RetryAfter::Date(t) => Some(t - now),
        RetryAfter::Invalid => return Err("invalid GitHub Retry-After header"),
    };
    let limit = match reset {
        Some(value) if exhausted => match value {
            Some(t) => Some(t as i128 - now + 1),
            None => return Err("invalid GitHub X-RateLimit-Reset header"),
        },
        _ => None,
    };
    Ok((wait, limit))
}

/// The next attempt needs time strictly after the whole-second delay.
pub fn retry_fits(delay: u64, seconds: u64, nanos: u32) -> (fits: bool)
    requires nanos < 1_000_000_000,
    ensures fits == (delay * 1_000_000_000 < seconds * 1_000_000_000 + nanos),
{
    delay < seconds || (delay == seconds && nanos > 0)
}

/// Retry-After and the rate reset are simultaneous lower bounds. Fall back only if both are absent.
pub fn retry_delay(retry: Option<i128>, reset: Option<i128>, attempt: usize) -> (seconds: i128)
    ensures
        seconds >= 1,
        retry is Some ==> seconds >= retry.unwrap(),
        reset is Some ==> seconds >= reset.unwrap(),
        retry is Some || reset is Some ==> seconds == 1 || Some(seconds) == retry || Some(seconds) == reset,
        retry is None && reset is None ==> seconds == (if attempt == 0 { 60int }
            else if attempt == 1 { 120int } else if attempt == 2 { 240int } else { 480int }),
{
    let delay = match (retry, reset) {
        (Some(r), Some(s)) => if r > s { r } else { s },
        (Some(r), None) => r,
        (None, Some(s)) => s,
        (None, None) => if attempt == 0 { 60 } else if attempt == 1 { 120 }
            else if attempt == 2 { 240 } else { 480 },
    };
    if delay > 0 { delay } else { 1 }
}

pub enum Action { Document, Missing, Retry, Fail }

pub fn response(status: u16, exited_ok: bool, throttled: bool, attempt: usize) -> (result: Action)
    ensures
        (result is Document) == (status == 200 && exited_ok),
        (result is Missing) == (status == 404 && !exited_ok),
        (result is Retry) == (!exited_ok && attempt < 7 && (status == 429 || (status == 403 && throttled))),
        (result is Fail) == (!(status == 200 && exited_ok) && !(status == 404 && !exited_ok)
            && !(!exited_ok && attempt < 7 && (status == 429 || (status == 403 && throttled)))),
{
    if status == 200 && exited_ok { Action::Document }
    else if status == 404 && !exited_ok { Action::Missing }
    else if !exited_ok && attempt < 7 && (status == 429 || (status == 403 && throttled)) { Action::Retry }
    else { Action::Fail }
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Action, RetryAfter, response, retry_bounds, retry_fits, seconds_field};
    use crate::{
        files::{file_identity, resolve_program},
        observed::{CommandSpec, MAX_OUTPUT_BYTES, run_process_observed_for},
        verified_recipe::delivery::name,
    };
    use std::{
        collections::BTreeMap,
        io::Write,
        path::Path,
        thread,
        time::{Duration, Instant, SystemTime, UNIX_EPOCH},
    };

    // verus-boundary 0d66dae0403d1a7a198c6319602e1fa602c79ca0f49572f449b0dc27460c5afd Use the Rust decimal parser after seconds_field checks the HTTP grammar and limit.
    fn seconds(raw: &str) -> Option<u64> {
        if !seconds_field(raw.as_bytes()) {
            return None;
        }
        raw.parse().ok()
    }

    // verus-boundary f2c63bcc0032acc66269005b0ce1905fb65ef1fe8d685ac22fa08879f99f6ebe Read wall-clock time for the retry deadline.
    fn epoch(time: SystemTime) -> i128 {
        match time.duration_since(UNIX_EPOCH) {
            Ok(d) => i128::from(d.as_secs()),
            Err(e) => -i128::from(e.duration().as_secs()),
        }
    }

    // verus-boundary c72343093af7369b006ed3dc376cbdf4bdfcf5233602a29e1d0825f9dfbd5e26 Observe nonempty header values, HTTP dates and the clock for retry_bounds and retry_delay.
    fn backoff(headers: &BTreeMap<String, String>, attempt: usize) -> Result<Duration, String> {
        let now = epoch(
            headers
                .get("date")
                .and_then(|s| httpdate::parse_http_date(s).ok())
                .unwrap_or_else(SystemTime::now),
        );
        let after = match headers.get("retry-after").filter(|s| !s.is_empty()) {
            None => RetryAfter::Absent,
            Some(raw) => match seconds(raw) {
                Some(value) => RetryAfter::Seconds(value),
                None => match httpdate::parse_http_date(raw) {
                    Ok(date) => RetryAfter::Date(epoch(date)),
                    Err(_) => RetryAfter::Invalid,
                },
            },
        };
        let exhausted = headers
            .get("x-ratelimit-remaining")
            .is_some_and(|s| s == "0");
        let reset = headers
            .get("x-ratelimit-reset")
            .filter(|s| !s.is_empty())
            .map(|raw| seconds(raw));
        let (wait, reset) = retry_bounds(after, exhausted, reset, now)?;
        Ok(Duration::from_secs(
            u64::try_from(super::retry_delay(wait, reset, attempt)).map_err(|e| e.to_string())?,
        ))
    }

    // verus-boundary 4a52c81d679b1d198aab920d609bc220ca03a2f4a4c52ec2b665b691e5d4f6b8 Decode the HTTP status, header fields and body.
    pub(crate) fn split(raw: &[u8]) -> Result<(u16, BTreeMap<String, String>, &[u8]), String> {
        let mut lines = raw.split_inclusive(|&b| b == b'\n');
        let first = std::str::from_utf8(lines.next().ok_or("missing GitHub response")?)
            .map_err(|e| e.to_string())?;
        let mut fields = first.split_whitespace();
        if !fields.next().is_some_and(|s| s.starts_with("HTTP/")) {
            return Err("invalid GitHub response status".into());
        }
        let status = fields
            .next()
            .and_then(|s| s.parse::<u16>().ok())
            .ok_or("invalid GitHub HTTP status")?;
        let mut offset = first.len();
        let mut headers = BTreeMap::new();
        for line in lines {
            offset += line.len();
            if line == b"\n" || line == b"\r\n" {
                return Ok((status, headers, &raw[offset..]));
            }
            let line = std::str::from_utf8(line).map_err(|e| e.to_string())?;
            let (key, value) = line
                .split_once(':')
                .ok_or("invalid GitHub response header")?;
            headers
                .entry(key.to_ascii_lowercase())
                .or_insert_with(|| value.trim().to_owned());
        }
        Err("incomplete GitHub response headers".into())
    }

    // verus-boundary 631809d2404e4f0cec7c39f9f8e6372a4d37309a53d60f84a12d727b2cfe68ed Execute HTTP requests, observe response fields and check retry_fits against the remaining monotonic clock budget before sleeping.
    pub fn run(args: &[String], mut out: impl Write) -> Result<(), String> {
        let [repo, tag, millis] = args else {
            return Err(
                "usage: chrono-host-release release-document OWNER/REPO TAG BUDGET_MILLISECONDS"
                    .into(),
            );
        };
        let (owner, project) = repo.split_once('/').ok_or("invalid repository")?;
        if !name(owner.as_bytes())
            || !name(project.as_bytes())
            || tag.is_empty()
            || tag.chars().any(char::is_control)
        {
            return Err("invalid GitHub repository or tag".into());
        }
        let budget = millis
            .parse::<u64>()
            .map_err(|_| "invalid release read budget")?;
        let end = Instant::now()
            .checked_add(Duration::from_millis(budget))
            .ok_or("invalid release read budget")?;
        let root = Path::new(".");
        let program = resolve_program(root, "gh", None)?;
        let (digest, _) = file_identity(&program)?;
        let parameter: String = tag
            .bytes()
            .map(|b| {
                if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
                    char::from(b).to_string()
                } else {
                    format!("%{b:02X}")
                }
            })
            .collect();
        let request = CommandSpec {
            program: program.to_str().ok_or("invalid gh path")?.to_owned(),
            args: vec![
                "api".into(),
                "--include".into(),
                "--hostname".into(),
                "github.com".into(),
                format!("repos/{repo}/releases/tags/{parameter}"),
            ],
            env: std::env::vars_os()
                .filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?)))
                .collect(),
            timeout_seconds: 120,
            output_limit_bytes: MAX_OUTPUT_BYTES,
        };
        for attempt in 0..8 {
            let remaining = end
                .checked_duration_since(Instant::now())
                .ok_or("release read budget exhausted")?;
            let observation = run_process_observed_for(
                root,
                &request,
                &[],
                &digest,
                remaining.min(Duration::from_secs(120)),
            )?;
            if let Some(failure) = observation.failure {
                return Err(failure);
            }
            if observation.exit_signal.is_some()
                || !observation.stdout_complete
                || !observation.stderr_complete
            {
                return Err("incomplete gh release response".into());
            }
            let (status, headers, body) = split(&observation.stdout_bytes)?;
            let throttled = headers
                .get("x-ratelimit-remaining")
                .is_some_and(|s| s == "0")
                || headers.get("retry-after").is_some_and(|s| !s.is_empty())
                || String::from_utf8_lossy(body)
                    .to_ascii_lowercase()
                    .contains("rate limit");
            match response(status, observation.exit_code == 0, throttled, attempt) {
                Action::Document => {
                    let json: serde_json::Value =
                        serde_json::from_slice(body).map_err(|e| e.to_string())?;
                    if json["tag_name"].as_str() != Some(tag) {
                        return Err("release tag differs from request".into());
                    }
                    return out.write_all(body).map_err(|e| e.to_string());
                }
                Action::Missing => return out.write_all(b"null\n").map_err(|e| e.to_string()),
                Action::Retry => {
                    let delay = backoff(&headers, attempt)?;
                    let left = end.saturating_duration_since(Instant::now());
                    if !retry_fits(delay.as_secs(), left.as_secs(), left.subsec_nanos()) {
                        return Err("GitHub rate limit exceeds release read budget".into());
                    }
                    thread::sleep(delay);
                }
                Action::Fail => {
                    return Err(format!(
                        "gh release request failed (HTTP {status}, exit {})",
                        observation.exit_code
                    ));
                }
            }
        }
        Err("GitHub release retry limit reached".into())
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::run;

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::split;
