//! Read a GitHub release document within the consumer's remaining time budget.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::Ghost;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(not(verus_keep_ghost))]
pub(crate) struct ResponseTrace<'a>(std::marker::PhantomData<&'a ()>);

verus! {
/// Convert an observed whole-second magnitude without moving fractional
/// pre-epoch timestamps toward the previous second.
pub(crate) fn unix_seconds(observed: Result<u64, u64>) -> (seconds: i128)
    ensures match observed {
        Ok(after) => seconds == after as int,
        Err(before) => seconds == -(before as int),
    },
{
    match observed {
        Ok(after) => after as i128,
        Err(before) => -(before as i128),
    }
}

pub(crate) fn http_status_prefix(word: &[u8]) -> (valid: bool)
    ensures valid == (word.len() >= 5 && word@.take(5) == seq![72u8, 84u8, 84u8, 80u8, 47u8]),
{
    let valid = word.len() >= 5 && word[0] == b'H' && word[1] == b'T'
        && word[2] == b'T' && word[3] == b'P' && word[4] == b'/';
    proof {
        if word.len() >= 5 {
            assert((word@.take(5) == seq![72u8, 84u8, 84u8, 80u8, 47u8])
                == (word@.take(5) =~= seq![72u8, 84u8, 84u8, 80u8, 47u8]));
        }
    }
    valid
}

pub(crate) open spec fn line_boundary(raw: Seq<u8>, at: int) -> bool {
    0 < at <= raw.len() && (at == raw.len() || raw[at - 1] == 10)
        && forall|i: int| 0 <= i < at - 1 ==> #[trigger] raw[i] != 10
}

pub(crate) fn http_line(raw: &[u8]) -> (at: usize)
    requires raw.len() > 0,
    ensures line_boundary(raw@, at as int),
{
    let mut end = 0;
    while end < raw.len()
        invariant
            0 <= end <= raw.len(), raw.len() > 0,
            forall|i: int| 0 <= i < end ==> #[trigger] raw[i] != 10,
        decreases raw.len() - end,
    {
        if raw[end] == b'\n' { return end + 1; }
        end += 1;
    }
    end
}

pub(crate) open spec fn empty_header_line(line: Seq<u8>) -> bool {
    line == seq![10u8] || line == seq![13u8, 10u8]
}

pub(crate) fn header_break(line: &[u8]) -> (blank: bool)
    ensures blank == empty_header_line(line@),
{
    let blank = (line.len() == 1 && line[0] == b'\n')
        || (line.len() == 2 && line[0] == b'\r' && line[1] == b'\n');
    proof {
        assert((line@ == seq![10u8]) == (line@ =~= seq![10u8]));
        assert((line@ == seq![13u8, 10u8]) == (line@ =~= seq![13u8, 10u8]));
    }
    blank
}

pub(crate) trait ResponseHeaders {
    spec fn observed(&self) -> Map<Seq<char>, String>;
    spec fn trimmed(raw: &str) -> String;

    fn has(&self, key: &str) -> (present: bool)
        ensures present == self.observed().contains_key(key@);
    fn insert(&mut self, key: String, raw: &str)
        ensures final(self).observed() == old(self).observed().insert(key@, Self::trimmed(raw));
}

pub(crate) fn remember_header<H: ResponseHeaders>(headers: &mut H, key: String, raw: &str)
    ensures final(headers).observed() == first_value::<H>(old(headers).observed(), key, raw),
{
    if !headers.has(key.as_str()) { headers.insert(key, raw); }
}

pub(crate) open spec fn first_value<H: ResponseHeaders>(
    table: Map<Seq<char>, String>, key: String, raw: &str,
) -> Map<Seq<char>, String> {
    if table.contains_key(key@) { table } else { table.insert(key@, H::trimmed(raw)) }
}

/// Successful observations in byte order, with the table after each insertion.
#[cfg(verus_keep_ghost)]
pub(crate) ghost struct HeaderRow<'a> {
    pub(crate) line: &'a [u8],
    pub(crate) end: int,
    pub(crate) key: String,
    pub(crate) value: &'a str,
    pub(crate) table: Map<Seq<char>, String>,
}

#[cfg(verus_keep_ghost)]
pub(crate) ghost struct ResponseTrace<'a> {
    pub(crate) status: Option<(&'a [u8], Result<u16, String>)>,
    pub(crate) rows: Seq<HeaderRow<'a>>,
    pub(crate) stop: Option<&'a [u8]>,
}

pub(crate) open spec fn exact_line(raw: Seq<u8>, start: int, line: &[u8]) -> bool {
    0 <= start <= raw.len()
        && line_boundary(raw.skip(start), line.len() as int)
        && line@ == raw.subrange(start, start + line.len())
}

pub(crate) open spec fn header_offset<'a>(rows: Seq<HeaderRow<'a>>, first: int, n: int) -> int {
    if n == 0 { first } else { rows[n - 1].end }
}

pub(crate) open spec fn header_table<'a>(
    rows: Seq<HeaderRow<'a>>, initial: Map<Seq<char>, String>, n: int,
) -> Map<Seq<char>, String> {
    if n == 0 { initial } else { rows[n - 1].table }
}

#[verifier::prophetic]
pub(crate) open spec fn decoded_header<'a, H: ResponseHeaders, D>(
    raw: Seq<u8>, decode: D, row: HeaderRow<'a>, start: int, table: Map<Seq<char>, String>,
) -> bool
    where D: Fn(&'a [u8]) -> Result<(String, &'a str), String>,
{
    exact_line(raw, start, row.line) && !empty_header_line(row.line@)
        && row.end == start + row.line.len()
        && decode.ensures((row.line,), Ok((row.key, row.value)))
        && row.table == first_value::<H>(table, row.key, row.value)
}

#[verifier::prophetic]
pub(crate) open spec fn header_prefix<'a, H: ResponseHeaders, D>(
    raw: Seq<u8>, decode: D, rows: Seq<HeaderRow<'a>>, first: int, initial: Map<Seq<char>, String>,
) -> bool
    where D: Fn(&'a [u8]) -> Result<(String, &'a str), String>,
{
    forall|i: int| 0 <= i < rows.len() ==> decoded_header::<H, D>(
        raw, decode, #[trigger] rows[i], header_offset(rows, first, i), header_table(rows, initial, i),
    )
}

#[verifier::prophetic]
/// The first line and every accepted header determine the only place to stop.
pub(crate) open spec fn response_result<'a, H: ResponseHeaders, S, D>(
    raw: Seq<u8>, initial: Map<Seq<char>, String>, status: S, decode: D,
    result: Result<(u16, H, usize), String>, trace: ResponseTrace<'a>,
) -> bool
    where S: FnOnce(&'a [u8]) -> Result<u16, String>,
        D: Fn(&'a [u8]) -> Result<(String, &'a str), String>,
{
    match trace.status {
        None => raw.len() == 0 && trace.rows.len() == 0 && trace.stop.is_none()
            && (result matches Err(e) && e@ == "missing GitHub response"@),
        Some((line, outcome)) => exact_line(raw, 0, line) && status.ensures((line,), outcome)
            && match outcome {
                Err(e) => trace.rows.len() == 0 && trace.stop.is_none() && result == Err(e),
                Ok(code) => {
                    let rows = trace.rows;
                    let next = header_offset(rows, line.len() as int, rows.len() as int);
                    header_prefix::<H, D>(raw, decode, rows, line.len() as int, initial)
                        && match trace.stop {
                            Some(last) => exact_line(raw, next, last) && (
                                if empty_header_line(last@) {
                                    result matches Ok((observed, headers, end))
                                        && observed == code && end == next + last.len()
                                        && headers.observed() == header_table(rows, initial, rows.len() as int)
                                } else {
                                    result matches Err(e) && decode.ensures((last,), Err(e))
                                }
                            ),
                            None => next == raw.len()
                                && (result matches Err(e) && e@ == "incomplete GitHub response headers"@),
                        }
                },
            },
    }
}

pub(crate) fn read_response<'a, H, S, D>(raw: &'a [u8], initial_headers: H, status: S, decode: D)
    -> (out: (Result<(u16, H, usize), String>, Ghost<ResponseTrace<'a>>))
    where H: ResponseHeaders,
        S: FnOnce(&'a [u8]) -> Result<u16, String>,
        D: Fn(&'a [u8]) -> Result<(String, &'a str), String>,
    requires
        forall|line: &'a [u8]| #[trigger] exact_line(raw@, 0, line) ==> status.requires((line,)),
        forall|at: int, line: &'a [u8]| #[trigger] exact_line(raw@, at, line)
            && !empty_header_line(line@) ==> decode.requires((line,)),
    ensures response_result(raw@, initial_headers.observed(), status, decode, out.0, out.1@),
{
    let ghost initial = initial_headers.observed();
    let mut headers = initial_headers;
    let ghost mut rows = Seq::<HeaderRow<'a>>::empty();
    if raw.is_empty() {
        return (Err("missing GitHub response".to_string()),
            Ghost(ResponseTrace { status: None, rows, stop: None }));
    }
    let first = http_line(raw);
    let first_line = slice_subrange(raw, 0, first);
    assert(exact_line(raw@, 0, first_line));
    let observed = status(first_line);
    assert(status.ensures((first_line,), observed));
    let code = match observed {
        Ok(code) => code,
        Err(e) => return (Err(e), Ghost(ResponseTrace {
            status: Some((first_line, Err(e))), rows, stop: None,
        })),
    };
    let ghost found = Some((first_line, Ok(code)));
    let mut offset = first;
    while offset < raw.len()
        invariant
            first <= offset <= raw.len(), first_line.len() == first,
            initial == initial_headers.observed(),
            exact_line(raw@, 0, first_line), status.ensures((first_line,), Ok(code)),
            found == Some((first_line, Ok(code))),
            header_prefix::<H, D>(raw@, decode, rows, first as int, initial),
            offset == header_offset(rows, first as int, rows.len() as int),
            headers.observed() == header_table(rows, initial, rows.len() as int),
            forall|at: int, line: &'a [u8]| #[trigger] exact_line(raw@, at, line)
                && !empty_header_line(line@) ==> decode.requires((line,)),
        decreases raw.len() - offset,
    {
        let remaining = slice_subrange(raw, offset, raw.len());
        let count = http_line(remaining);
        let end = offset + count;
        let line = slice_subrange(raw, offset, end);
        assert(remaining@ =~= raw@.skip(offset as int));
        assert(exact_line(raw@, offset as int, line));
        if header_break(line) {
            let ghost trace = ResponseTrace { status: found, rows, stop: Some(line) };
            let result = Ok((code, headers, end));
            assert(end == header_offset(rows, first as int, rows.len() as int) + line.len());
            assert(response_result(raw@, initial, status, decode, result, trace));
            return (result, Ghost(trace));
        }
        let decoded = decode(line);
        assert(decode.ensures((line,), decoded));
        let (key, value) = match decoded {
            Ok(pair) => pair,
            Err(e) => {
                let ghost trace = ResponseTrace { status: found, rows, stop: Some(line) };
                let result = Err(e);
                assert(response_result::<H, S, D>(raw@, initial, status, decode, result, trace));
                return (result, Ghost(trace));
            },
        };
        let ghost original_key = key;
        let ghost before = headers.observed();
        remember_header(&mut headers, key, value);
        proof {
            let row = HeaderRow { line, end: end as int, key: original_key, value, table: headers.observed() };
            assert(decoded_header::<H, D>(raw@, decode, row, offset as int, before));
            let next = rows.push(row);
            assert forall|i: int| 0 <= i < next.len() implies decoded_header::<H, D>(
                raw@, decode, #[trigger] next[i], header_offset(next, first as int, i), header_table(next, initial, i)
            ) by {
                if i < rows.len() {
                    assert(next[i] == rows[i]);
                }
            }
            rows = next;
        }
        offset = end;
    }
    (Err("incomplete GitHub response headers".to_string()),
        Ghost(ResponseTrace { status: found, rows, stop: None }))
}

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

    // verus-boundary 0de77539b103d30e46de92fa8f194c4d9d1264f5c655edfcc567042947e830b8 Read wall-clock time for the retry deadline.
    fn epoch(time: SystemTime) -> i128 {
        super::unix_seconds(
            time.duration_since(UNIX_EPOCH)
                .map(|duration| duration.as_secs())
                .map_err(|error| error.duration().as_secs()),
        )
    }

    // verus-boundary 096fa9429f9b6b82a289ff65bd23e2478eea3d8b3f01137934f0c9407b656997 Convert the verified delay to a Duration, propagating header and conversion errors.
    fn backoff(headers: &BTreeMap<String, String>, attempt: usize) -> Result<Duration, String> {
        let seconds = super::header_delay(headers, attempt)?;
        Ok(Duration::from_secs(
            u64::try_from(seconds).map_err(|e| e.to_string())?,
        ))
    }

    impl super::ResponseHeaders for BTreeMap<String, String> {
        // verus-boundary 78b72fa798e351a1b38fbefbe3027914fcc88f8eb8b76500bec5f67697c427a6 Observe the normalized header key in the native map.
        fn has(&self, key: &str) -> bool {
            self.contains_key(key)
        }

        // verus-boundary 9c0d71d2acc43bc71bf17d6b2e95aa6f2add0f0be3db836d7226101c0e8949be Store the trimmed value for the selected header.
        fn insert(&mut self, key: String, raw: &str) {
            BTreeMap::insert(self, key, raw.trim().to_owned());
        }
    }

    // verus-boundary a89497102cef7d89df37f8a03b519af4e1e0fec47158b4e489a5c6aff8ec91e5 Decode the UTF-8 status line and its numeric token.
    fn status_line(raw: &[u8]) -> Result<u16, String> {
        let first = std::str::from_utf8(raw).map_err(|error| error.to_string())?;
        let mut fields = first.split_whitespace();
        if !fields
            .next()
            .is_some_and(|word| super::http_status_prefix(word.as_bytes()))
        {
            return Err("invalid GitHub response status".into());
        }
        fields
            .next()
            .and_then(|s| s.parse::<u16>().ok())
            .ok_or_else(|| "invalid GitHub HTTP status".to_owned())
    }

    // verus-boundary 8cc475edfcaaaca8cafd60220ee2b41ecede2cf41c828fc7779639613b252733 Decode one UTF-8 header and fold its key to ASCII lowercase.
    fn header(raw: &[u8]) -> Result<(String, &str), String> {
        let line = std::str::from_utf8(raw).map_err(|error| error.to_string())?;
        let (key, value) = line
            .split_once(':')
            .ok_or("invalid GitHub response header")?;
        Ok((key.to_ascii_lowercase(), value))
    }

    // verus-boundary 53b32a947168112acd4bcbf0c32d77bb503cdd351d8aeb79cec061e1d7c780eb Supply native header decoding and retain the original body bytes.
    pub(crate) fn split(raw: &[u8]) -> Result<(u16, BTreeMap<String, String>, &[u8]), String> {
        let (parsed, _) = super::read_response(raw, BTreeMap::new(), status_line, header);
        let (status, headers, end) = parsed?;
        Ok((status, headers, &raw[end..]))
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
