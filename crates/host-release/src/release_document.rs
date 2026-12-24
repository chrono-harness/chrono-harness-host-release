//! Read a GitHub release document within the consumer's remaining time budget.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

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

/// Observe native fields and decoders. The clock is sampled only if Date is unusable.
pub(crate) trait RetryHeaders {
    spec fn value(&self, key: Seq<char>) -> Option<&str>;
    spec fn decimal(&self, raw: Seq<char>) -> Option<u64>;
    spec fn date(&self, raw: Seq<char>) -> Option<i128>;
    spec fn clock(&self) -> i128;

    fn field(&self, key: &str) -> (raw: Option<&str>)
        ensures raw == self.value(key@);

    fn number(&self, raw: &str) -> (n: Option<u64>)
        ensures n == self.decimal(raw@);

    fn timestamp(&self, raw: &str) -> (time: Option<i128>)
        ensures time == self.date(raw@),
            time matches Some(t) ==> -(u64::MAX as int) <= t <= u64::MAX;

    fn now(&self) -> (time: i128)
        ensures time == self.clock(), -(u64::MAX as int) <= time <= u64::MAX;
}

pub(crate) open spec fn numeric<H: RetryHeaders>(h: &H, raw: &str) -> Option<u64> {
    let b = raw.spec_bytes();
    if 0 < b.len() <= 18 && forall|i:int| 0 <= i < b.len() ==> 48 <= #[trigger] b[i] <= 57 {
        h.decimal(raw@)
    } else { None }
}

fn seconds<H: RetryHeaders>(h: &H, raw: &str) -> (n: Option<u64>)
    ensures n == numeric(h, raw),
{
    if seconds_field(raw.as_bytes()) { h.number(raw) } else { None }
}

pub(crate) open spec fn reference<H: RetryHeaders>(h: &H) -> i128 {
    match h.value("date"@) {
        Some(raw) => match h.date(raw@) { Some(t) => t, None => h.clock() },
        None => h.clock(),
    }
}

pub(crate) open spec fn requested<H: RetryHeaders>(h: &H) -> RetryAfter {
    match h.value("retry-after"@) {
        Some(raw) if raw.spec_bytes().len() != 0 => match numeric(h,raw) {
            Some(n) => RetryAfter::Seconds(n),
            None => match h.date(raw@) {
                Some(t) => RetryAfter::Date(t),
                None => RetryAfter::Invalid,
            },
        },
        _ => RetryAfter::Absent,
    }
}

pub(crate) open spec fn quota<H: RetryHeaders>(h: &H) -> Option<Option<u64>> {
    match h.value("x-ratelimit-reset"@) {
        Some(raw) if raw.spec_bytes().len() != 0 => Some(numeric(h,raw)),
        _ => None,
    }
}

pub(crate) open spec fn exhausted<H: RetryHeaders>(h: &H) -> bool {
    h.value("x-ratelimit-remaining"@) matches Some(raw) && raw@ == "0"@
}

pub(crate) open spec fn respects_headers<H: RetryHeaders>(h: &H, attempt: usize, out: Result<i128,&'static str>) -> bool {
    let after = requested(h);
    let now = reference(h);
    if after is Invalid {
        out == Err("invalid GitHub Retry-After header")
    } else if exhausted(h) && quota(h) == Some(None) {
        out == Err("invalid GitHub X-RateLimit-Reset header")
    } else {
        let wait = match after {
            RetryAfter::Seconds(n) => Some(n as int),
            RetryAfter::Date(t) => Some(t - now),
            _ => None,
        };
        let limit = if exhausted(h) && quota(h).is_some() {
            Some(quota(h).unwrap().unwrap() - now + 1)
        } else { None };
        out matches Ok(s) && s >= 1
            && (wait.is_some() ==> s >= wait.unwrap())
            && (limit.is_some() ==> s >= limit.unwrap())
            && (if wait.is_none() && limit.is_none() {
                s == (if attempt == 0 { 60int } else if attempt == 1 { 120int }
                    else if attempt == 2 { 240int } else { 480int })
            } else { s == 1 || Some(s as int) == wait || Some(s as int) == limit })
    }
}

pub(crate) fn header_delay<H: RetryHeaders>(h: &H, attempt: usize) -> (out: Result<i128,&'static str>)
    ensures respects_headers(h, attempt, out),
{
    let date = match h.field("date") {
        Some(raw) => h.timestamp(raw),
        None => None,
    };
    let now = match date { Some(t) => t, None => h.now() };
    let after = match h.field("retry-after") {
        Some(raw) if !raw.as_bytes().is_empty() => match seconds(h, raw) {
            Some(n) => RetryAfter::Seconds(n),
            None => match h.timestamp(raw) {
                Some(t) => RetryAfter::Date(t),
                None => RetryAfter::Invalid,
            },
        },
        _ => RetryAfter::Absent,
    };
    let depleted = match h.field("x-ratelimit-remaining") {
        Some(raw) => str::eq(raw, "0"),
        None => false,
    };
    let reset = match h.field("x-ratelimit-reset") {
        Some(raw) if !raw.as_bytes().is_empty() => Some(seconds(h, raw)),
        _ => None,
    };
    let (wait, limit) = retry_bounds(after, depleted, reset, now)?;
    Ok(retry_delay(wait, limit, attempt))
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
    use super::{Action, response, retry_fits};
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

    impl super::RetryHeaders for BTreeMap<String, String> {
        // verus-boundary 9ebfdfdb0dee32323de674e9ba53b546cd2866230d5b9ad40cd701c5591fc3ce Borrow the exact value from the decoded HTTP header map.
        fn field(&self, key: &str) -> Option<&str> {
            self.get(key).map(String::as_str)
        }

        // verus-boundary c5f7aceff2daaa00b0db4155bb6fbb4783576d7447c390b00365503036440cce Use the standard decimal parser on the selected digits.
        fn number(&self, raw: &str) -> Option<u64> {
            raw.parse().ok()
        }

        // verus-boundary 10c91179d57dbf7b75a14d7d20e6761462553323a087dcd605f03fe1f0c740d3 Observe HTTP dates as signed Unix seconds.
        fn timestamp(&self, raw: &str) -> Option<i128> {
            httpdate::parse_http_date(raw).ok().map(epoch)
        }

        // verus-boundary 4129fa7cb2aa6cf312dabf1b38e4793b724d7dd73f8d35dc1e37c5c3ab2d10c3 Read the fallback system clock in signed Unix seconds.
        fn now(&self) -> i128 {
            epoch(SystemTime::now())
        }
    }

    // verus-boundary f2c63bcc0032acc66269005b0ce1905fb65ef1fe8d685ac22fa08879f99f6ebe Read wall-clock time for the retry deadline.
    fn epoch(time: SystemTime) -> i128 {
        match time.duration_since(UNIX_EPOCH) {
            Ok(d) => i128::from(d.as_secs()),
            Err(e) => -i128::from(e.duration().as_secs()),
        }
    }

    // verus-boundary 096fa9429f9b6b82a289ff65bd23e2478eea3d8b3f01137934f0c9407b656997 Convert the verified delay to a Duration, propagating header and conversion errors.
    fn backoff(headers: &BTreeMap<String, String>, attempt: usize) -> Result<Duration, String> {
        let seconds = super::header_delay(headers, attempt)?;
        Ok(Duration::from_secs(
            u64::try_from(seconds).map_err(|e| e.to_string())?,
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
