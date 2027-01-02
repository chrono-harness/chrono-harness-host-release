//! Publish an accepted Copier template or binary release from the GitHub workflow.
use super::component_cli::diagnostic::Failure;
#[cfg(verus_keep_ghost)]
use super::native_delivery as numbers;
#[cfg(not(verus_keep_ghost))]
use crate::delivery as numbers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// gh's accepted response uses the first CRLF separator if one exists,
/// even when an LF separator occurs earlier in the captured bytes.
pub(crate) fn http_separator(raw: &[u8]) -> (out: Option<(usize, usize)>)
    ensures ({
        let crlf = seq![13u8, 10, 13, 10];
        let lf = seq![10u8, 10];
        let no_crlf = forall|i:int| !super::roadmap::marker_at(raw@, crlf, i);
        match out {
            Some((at, width)) =>
                at + width <= raw.len()
                && (width == 4 && super::roadmap::first_at(raw@, crlf, at as int)
                    || width == 2 && no_crlf && super::roadmap::first_at(raw@, lf, at as int)),
            None => no_crlf && forall|i:int| !super::roadmap::marker_at(raw@, lf, i),
        }
    }),
{
    let crlf = [13u8, 10, 13, 10];
    let lf = [10u8, 10];
    assert(crlf@ =~= seq![13u8,10,13,10]);
    assert(lf@ =~= seq![10u8,10]);
    if let Some(at) = super::roadmap::first_marker(raw, &crlf) {
        return Some((at, 4));
    }
    if let Some(at) = super::roadmap::first_marker(raw, &lf) {
        Some((at, 2))
    } else {
        None
    }
}

pub(crate) enum Request<'a, T> {
    Get,
    Optional,
    Write(&'a str, T),
}

pub(crate) fn request_parts<'a, T>(request: Request<'a, T>) -> (out: (&'a str, Option<T>, bool))
    ensures match request {
        Request::Get => out.0@ == "GET"@ && out.1 == None && !out.2,
        Request::Optional => out.0@ == "GET"@ && out.1 == None && out.2,
        Request::Write(method, value) => out == (method, Some(value), false),
    },
{
    match request {
        Request::Get => ("GET", None, false),
        Request::Optional => ("GET", None, true),
        Request::Write(method, value) => (method, Some(value), false),
    }
}

pub(crate) fn http_args(method: &str, repo: &str, tail: &str, input: Option<String>)
    -> (args: Vec<String>)
    ensures
        args.len() == if input.is_some() { 7usize } else { 5usize },
        args@[0]@ == "api"@ && args@[1]@ == "--method"@ && args@[2]@ == method@,
        args@[3]@ == "repos/"@ + repo@ + "/"@ + tail@ && args@[4]@ == "--include"@,
        input is Some ==> args@[5]@ == "--input"@ && args@[6] == input.unwrap(),
{
    let mut path = "repos/".to_string();
    path.push_str(repo);
    path.push_str("/");
    path.push_str(tail);
    let mut args = Vec::new();
    args.push("api".to_string());
    args.push("--method".to_string());
    args.push(method.to_string());
    args.push(path);
    args.push("--include".to_string());
    if let Some(path) = input {
        args.push("--input".to_string());
        args.push(path);
    }
    args
}

pub(crate) fn release_args(args: &[String], repo: &str) -> (argv: Vec<String>)
    ensures
        argv.len() == args.len() + 3,
        argv@[0]@ == "release"@,
        forall|i:int| 0 <= i < args.len() ==> (#[trigger] argv@[i + 1])@ == args@[i]@,
        argv@[args.len() + 1]@ == "--repo"@ && argv@[args.len() + 2]@ == repo@,
{
    let mut argv = Vec::new();
    argv.push("release".to_string());
    let mut i = 0;
    while i < args.len()
        invariant i <= args.len(), argv.len() == i + 1, argv@[0]@ == "release"@,
            forall|j:int| 0 <= j < i ==> (#[trigger] argv@[j + 1])@ == args@[j]@,
        decreases args.len() - i,
    {
        argv.push(args[i].as_str().to_string());
        i += 1;
    }
    argv.push("--repo".to_string());
    argv.push(repo.to_string());
    argv
}

pub(crate) fn download_args(tag: &str, directory: &str) -> (args: [String; 4])
    ensures args@[0]@ == "download"@ && args@[1]@ == tag@
        && args@[2]@ == "--dir"@ && args@[3]@ == directory@,
{
    ["download".to_string(), tag.to_string(), "--dir".to_string(), directory.to_string()]
}

pub(crate) enum Judge {
    Publication,
    Release,
    Origins,
}

pub(crate) fn select_judge(command: &str) -> (out: Result<Judge, String>)
    ensures
        (out == Ok(Judge::Publication)) == (command@ == "template-publication-v1"@),
        (out == Ok(Judge::Release)) == (command@ == "template-release-v1"@),
        (out == Ok(Judge::Origins)) == (command@ == "template-binary-origins-v1"@),
        (out is Err) == (command@ != "template-publication-v1"@
            && command@ != "template-release-v1"@ && command@ != "template-binary-origins-v1"@),
        out is Err ==> out->Err_0@ == "unknown publication judge "@ + command@,
{
    if super::same_text(command, "template-publication-v1") { return Ok(Judge::Publication); }
    if super::same_text(command, "template-release-v1") { return Ok(Judge::Release); }
    if super::same_text(command, "template-binary-origins-v1") { return Ok(Judge::Origins); }
    let mut message = "unknown publication judge ".to_string();
    message.push_str(command);
    Err(message)
}

/// Only the selected judge sees the original request. The release judge
/// acknowledges success without a payload, represented by JSON null here.
pub(crate) fn dispatch_judge<'a,T,P,R,O>(
    command: &str, input: &'a [u8], null: T, publication: P, release: R, origins: O,
) -> (out: Result<T,String>)
    where P: FnOnce(&'a [u8]) -> Result<T,String>, R: FnOnce(&'a [u8]) -> Result<(),String>,
        O: FnOnce(&'a [u8]) -> Result<T,String>,
    requires
        command@ == "template-publication-v1"@ ==> publication.requires((input,)),
        command@ == "template-release-v1"@ ==> release.requires((input,)),
        command@ == "template-binary-origins-v1"@ ==> origins.requires((input,)),
    ensures
        if command@ == "template-publication-v1"@ { publication.ensures((input,),out) }
        else if command@ == "template-release-v1"@ {
            (out == Ok(null) && release.ensures((input,),Ok(())))
            || (out matches Err(e) && release.ensures((input,),Err(e)))
        } else if command@ == "template-binary-origins-v1"@ { origins.ensures((input,),out) }
        else { out matches Err(e) && e@ == "unknown publication judge "@ + command@ },
{
    match select_judge(command)? {
        Judge::Publication => publication(input),
        Judge::Release => {
            release(input)?;
            Ok(null)
        },
        Judge::Origins => origins(input),
    }
}

pub(crate) fn required_text<'a>(value: Option<&'a str>, key: &str) -> (out: Result<&'a str, String>)
    ensures match value {
        Some(text) => out == Ok(text),
        None => out is Err && out.unwrap_err()@ == "missing "@ + key@,
    },
{
    if let Some(text) = value { return Ok(text); }
    let mut message = "missing ".to_string();
    message.push_str(key);
    Err(message)
}

/// The provider also accepts numeric strings in Rust's unsigned spelling.
pub(crate) open spec fn provider_number(value: Option<u64>, text: Option<&str>) -> Option<u64> {
    match (value, text) {
        (Some(n), _) => Some(n),
        (None, None) => None,
        (None, Some(raw)) => {
            let bytes = raw.spec_bytes();
            numbers::unsigned_value(if bytes.len() > 0 && bytes[0] == 43 {
                bytes.subrange(1, bytes.len() as int)
            } else { bytes })
        },
    }
}

pub(crate) fn required_number(value: Option<u64>, text: Option<&str>, key: &str)
    -> (out: Result<u64, String>)
    ensures match provider_number(value, text) {
        Some(n) => out == Ok(n),
        None => out is Err && out.unwrap_err()@ == "invalid "@ + key@,
    },
{
    if let Some(n) = value { return Ok(n); }
    if let Some(raw) = text {
        let bytes = raw.as_bytes();
        let digits = if bytes.len() > 0 && bytes[0] == 43 {
            vstd::slice::slice_subrange(bytes, 1, bytes.len())
        } else { bytes };
        if let Some(n) = numbers::parse_unsigned(digits) { return Ok(n); }
    }
    let mut message = "invalid ".to_string();
    message.push_str(key);
    Err(message)
}

pub(crate) struct OriginsQuery<'a, T> {
    pub check_id: u64,
    pub check_attempt: u64,
    pub run_id: u64,
    pub workflow: &'a str,
    pub check: T,
    pub current_attempt: u64,
    pub workflow_sha: &'a str,
}

#[verifier::prophetic]
pub(crate) open spec fn origins_numbers<I, N>(event: I, number: N, ids: (u64, u64, u64)) -> bool
    where I: Fn(&'static str) -> Result<u64, Failure>,
        N: Fn(&'static str) -> Result<u64, Failure>,
{
    event.ensures(("id",), Ok(ids.0))
        && event.ensures(("run_attempt",), Ok(ids.1))
        && number.ensures(("GITHUB_RUN_ID",), Ok(ids.2))
}

#[verifier::prophetic]
pub(crate) open spec fn origins_check<'a, T, I, N, W, G>(
    event: I, number: N, workflow: W, get: G, ids: (u64, u64, u64), file: &'a str, check: T,
) -> bool
    where I: Fn(&'static str) -> Result<u64, Failure>,
        N: Fn(&'static str) -> Result<u64, Failure>,
        W: FnOnce(&'static str) -> Result<&'a str, Failure>,
        G: FnOnce(u64, u64) -> Result<T, Failure>,
{
    origins_numbers(event, number, ids)
        && workflow.ensures(("file",), Ok(file))
        && get.ensures((ids.0, ids.1), Ok(check))
}

#[verifier::prophetic]
pub(crate) open spec fn origins_query<'a, T, I, N, W, G, S>(
    event: I, number: N, workflow: W, get: G, source: S, input: OriginsQuery<'a, T>,
) -> bool
    where I: Fn(&'static str) -> Result<u64, Failure>,
        N: Fn(&'static str) -> Result<u64, Failure>,
        W: FnOnce(&'static str) -> Result<&'a str, Failure>,
        G: FnOnce(u64, u64) -> Result<T, Failure>,
        S: FnOnce(&'static str) -> Result<&'a str, Failure>,
{
    origins_check(event, number, workflow, get,
        (input.check_id, input.check_attempt, input.run_id), input.workflow, input.check)
        && number.ensures(("GITHUB_RUN_ATTEMPT",), Ok(input.current_attempt))
        && source.ensures(("GITHUB_SHA",), Ok(input.workflow_sha))
}

/// Read the inputs in the order the publisher uses them. Only these event IDs
/// may select the check request, and its reply becomes part of the same query.
pub(crate) fn read_origins_query<'a, T, Q, I, N, W, G, S, B, V>(
    event: I, number: N, workflow: W, get: G, source: S, build: B, receipts: V,
) -> (out: Result<(u64, Q, T), Failure>)
    where I: Fn(&'static str) -> Result<u64, Failure>,
        N: Fn(&'static str) -> Result<u64, Failure>,
        W: FnOnce(&'static str) -> Result<&'a str, Failure>,
        G: FnOnce(u64, u64) -> Result<T, Failure>,
        S: FnOnce(&'static str) -> Result<&'a str, Failure>,
        B: FnOnce(OriginsQuery<'a, T>) -> Q,
        V: FnOnce(&'static str) -> Result<T, Failure>,
    requires
        event.requires(("id",)),
        forall|id: u64| #[trigger] event.ensures(("id",), Ok(id))
            ==> event.requires(("run_attempt",)),
        forall|id: u64, n: u64| #[trigger] event.ensures(("id",), Ok(id))
            && #[trigger] event.ensures(("run_attempt",), Ok(n))
            ==> number.requires(("GITHUB_RUN_ID",)),
        forall|ids: (u64, u64, u64)| #[trigger] origins_numbers(event, number, ids)
            ==> workflow.requires(("file",)),
        forall|ids: (u64, u64, u64), file: &'a str|
            #[trigger] origins_numbers(event, number, ids)
            && #[trigger] workflow.ensures(("file",), Ok(file))
            ==> get.requires((ids.0, ids.1)),
        forall|ids: (u64, u64, u64), file: &'a str, check: T|
            #[trigger] origins_check(event, number, workflow, get, ids, file, check)
            ==> number.requires(("GITHUB_RUN_ATTEMPT",)),
        forall|ids: (u64, u64, u64), file: &'a str, check: T, current: u64|
            #[trigger] origins_check(event, number, workflow, get, ids, file, check)
            && #[trigger] number.ensures(("GITHUB_RUN_ATTEMPT",), Ok(current))
            ==> source.requires(("GITHUB_SHA",)),
        forall|input: OriginsQuery<'a, T>| #[trigger] origins_query(event, number, workflow, get, source, input)
            ==> build.requires((input,)),
        forall|input: OriginsQuery<'a, T>, query: Q|
            origins_query(event, number, workflow, get, source, input)
            && #[trigger] build.ensures((input,), query)
            ==> receipts.requires(("BUILD_RECEIPTS",)),
    ensures
        (out matches Err(e) && event.ensures(("id",), Err(e)))
        || exists|id: u64| #[trigger] event.ensures(("id",), Ok(id)) && (
            (out matches Err(e) && event.ensures(("run_attempt",), Err(e)))
            || exists|n: u64| #[trigger] event.ensures(("run_attempt",), Ok(n))
                && (out matches Err(e) && number.ensures(("GITHUB_RUN_ID",), Err(e)))
        )
        || exists|ids: (u64, u64, u64)| #[trigger] origins_numbers(event, number, ids) && (
            (out matches Err(e) && workflow.ensures(("file",), Err(e)))
            || exists|file: &'a str| #[trigger] workflow.ensures(("file",), Ok(file))
                && (out matches Err(e) && get.ensures((ids.0, ids.1), Err(e)))
        )
        || exists|ids: (u64, u64, u64), file: &'a str, check: T|
            #[trigger] origins_check(event, number, workflow, get, ids, file, check) && (
                (out matches Err(e) && number.ensures(("GITHUB_RUN_ATTEMPT",), Err(e)))
                || exists|n: u64| #[trigger] number.ensures(("GITHUB_RUN_ATTEMPT",), Ok(n))
                    && (out matches Err(e) && source.ensures(("GITHUB_SHA",), Err(e)))
            )
        || exists|input: OriginsQuery<'a, T>, query: Q|
            origins_query(event, number, workflow, get, source, input)
            && #[trigger] build.ensures((input,), query)
            && match out {
                Err(e) => receipts.ensures(("BUILD_RECEIPTS",), Err(e)),
                Ok((run, original, outputs)) => run == input.run_id && original == query
                    && receipts.ensures(("BUILD_RECEIPTS",), Ok(outputs)),
            },
{
    let result = event("id");
    assert(event.ensures(("id",), result));
    let check_id = result?;
    assert(event.ensures(("id",), Ok(check_id)));
    let result = event("run_attempt");
    assert(event.ensures(("run_attempt",), result));
    let check_attempt = result?;
    assert(event.ensures(("run_attempt",), Ok(check_attempt)));
    let result = number("GITHUB_RUN_ID");
    assert(number.ensures(("GITHUB_RUN_ID",), result));
    let run_id = result?;
    assert(number.ensures(("GITHUB_RUN_ID",), Ok(run_id)));
    let ghost ids = (check_id, check_attempt, run_id);
    assert(origins_numbers(event, number, ids));
    let result = workflow("file");
    assert(workflow.ensures(("file",), result));
    let file = result?;
    assert(workflow.ensures(("file",), Ok(file)));
    let result = get(check_id, check_attempt);
    assert(get.ensures((check_id, check_attempt), result));
    let check = result?;
    assert(get.ensures((check_id, check_attempt), Ok(check)));
    assert(origins_check(event, number, workflow, get, ids, file, check));
    let result = number("GITHUB_RUN_ATTEMPT");
    assert(number.ensures(("GITHUB_RUN_ATTEMPT",), result));
    let current_attempt = result?;
    assert(number.ensures(("GITHUB_RUN_ATTEMPT",), Ok(current_attempt)));
    let result = source("GITHUB_SHA");
    assert(source.ensures(("GITHUB_SHA",), result));
    let workflow_sha = result?;
    assert(source.ensures(("GITHUB_SHA",), Ok(workflow_sha)));
    let input = OriginsQuery {
        check_id, check_attempt, run_id, workflow: file, check, current_attempt, workflow_sha,
    };
    assert(origins_query(event, number, workflow, get, source, input));
    let query = build(input);
    assert(build.ensures((input,), query));
    let result = receipts("BUILD_RECEIPTS");
    assert(receipts.ensures(("BUILD_RECEIPTS",), result));
    Ok((run_id, query, result?))
}

/// Only the previous platform can share an attempt. A cache hit retains
/// both observations, never the artifact or a digest from that platform.
pub(crate) fn attempt_records<C, R, J, E, A, B>(
    session:C, run:u64, attempt:u64, previous:Option<((u64,u64), R, J)>, fetch:A, jobs:B,
) -> (out:Result<((u64,u64),R,J),E>)
    where A:FnOnce(C,u64,u64)->Result<(C,R),E>, B:FnOnce(C,u64,u64)->Result<J,E>,
    requires
        !(previous matches Some((key,_,_)) && key == (run,attempt)) ==> fetch.requires((session,run,attempt)),
        forall|next:C, r:R| !(previous matches Some((key,_,_)) && key == (run,attempt))
            && #[trigger] fetch.ensures((session,run,attempt),Ok((next,r)))
            ==> jobs.requires((next,run,attempt)),
    ensures
        if previous matches Some((prior,_,_)) && prior == (run,attempt) {
            out == Ok::<((u64,u64),R,J),E>(previous.unwrap())
        } else {
            (out matches Err(e) && fetch.ensures((session,run,attempt),Err(e)))
            || exists|next:C, r:R| #[trigger] fetch.ensures((session,run,attempt),Ok((next,r)))
                && match out {
                    Err(e) => jobs.ensures((next,run,attempt),Err(e)),
                    Ok((n,record,rows)) => n == (run,attempt) && record == r && jobs.ensures((next,run,attempt),Ok(rows)),
                }
        },
{
    if let Some((prior,record,rows)) = previous {
        if prior.0 == run && prior.1 == attempt { return Ok((prior,record,rows)); }
    }
    let response = fetch(session,run,attempt);
    assert(fetch.ensures((session,run,attempt),response));
    let (next,record) = response?;
    assert(fetch.ensures((session,run,attempt),Ok((next,record))));
    let listing = jobs(next,run,attempt);
    assert(jobs.ensures((next,run,attempt),listing));
    Ok(((run,attempt),record,listing?))
}
pub fn stable_mode(mode: &str) -> (decision: Option<bool>)
    ensures decision == if mode@ == "stable"@ { Some(true) }
        else if mode@ == "preview"@ { Some(false) } else { None },
{
    if super::same_text(mode, "stable") { Some(true) }
    else if super::same_text(mode, "preview") { Some(false) }
    else { None }
}

pub fn landing_source(binary: bool, source_matches: bool) -> (ok: bool)
    ensures ok == (!binary && source_matches),
{ !binary && source_matches }

/// Prepare the notes only after checking the selected reference. Landing notes
/// require the original receipt and its matching source before serialization.
pub(crate) fn notes_after_ref<'a, R, T, C, B, L, M, N>(
    name: &'a str, sha: &'a str, reference: R, stable: bool, landing: bool, binary: bool,
    check: C, base: B, read: L, matches_source: M, render: N,
) -> (out: Result<String, Failure>)
    where
        C: FnOnce(&'a str, &'a str, R) -> Result<(), Failure>,
        B: FnOnce(bool, &'a str) -> Result<String, Failure>,
        L: FnOnce(&'static str) -> Result<T, Failure>,
        M: FnOnce(&T, &'a str) -> bool,
        N: FnOnce(&'a str, &T, bool) -> Result<String, Failure>,
    requires
        check.requires((name, sha, reference)),
        check.ensures((name, sha, reference), Ok(())) ==> base.requires((stable, sha)),
        forall|notes: String| landing && !binary && check.ensures((name, sha, reference), Ok(()))
            && #[trigger] base.ensures((stable, sha), Ok(notes)) ==> read.requires(("LANDING",)),
        forall|notes: String, receipt: T| landing && !binary
            && check.ensures((name, sha, reference), Ok(()))
            && #[trigger] base.ensures((stable, sha), Ok(notes))
            && #[trigger] read.ensures(("LANDING",), Ok(receipt))
            ==> matches_source.requires((&receipt, sha)),
        forall|notes: String, receipt: T| landing && !binary
            && check.ensures((name, sha, reference), Ok(()))
            && #[trigger] base.ensures((stable, sha), Ok(notes))
            && #[trigger] read.ensures(("LANDING",), Ok(receipt))
            && matches_source.ensures((&receipt, sha), true)
            ==> render.requires((sha, &receipt, false)),
    ensures
        (out matches Err(e) && check.ensures((name, sha, reference), Err(e)))
        || (check.ensures((name, sha, reference), Ok(())) && (
            (out matches Err(e) && base.ensures((stable, sha), Err(e)))
            || exists|notes: String| #[trigger] base.ensures((stable, sha), Ok(notes)) && (
                if !landing { out == Ok(notes) }
                else if binary {
                    out matches Err(e) && e.class == "ValueError"
                        && e.reason@ == "unexpected dependency landing for binary publication"@
                } else {
                    (out matches Err(e) && read.ensures(("LANDING",), Err(e)))
                    || exists|receipt: T| #[trigger] read.ensures(("LANDING",), Ok(receipt)) && (
                        (matches_source.ensures((&receipt, sha), false)
                            && (out matches Err(e) && e.class == "ValueError"
                                && e.reason@ == "landing preview source differs from publication"@))
                        || (matches_source.ensures((&receipt, sha), true)
                            && render.ensures((sha, &receipt, false), out))
                    )
                }
            )
        )),
{
    let checked = check(name, sha, reference);
    assert(check.ensures((name, sha, reference), checked));
    checked?;
    assert(check.ensures((name, sha, reference), Ok(())));
    let initial = base(stable, sha);
    assert(base.ensures((stable, sha), initial));
    let notes = initial?;
    assert(base.ensures((stable, sha), Ok(notes)));
    if !landing { return Ok(notes); }
    if binary {
        return Err(Failure::plain("ValueError",
            "unexpected dependency landing for binary publication".to_string()));
    }
    let loaded = read("LANDING");
    assert(read.ensures(("LANDING",), loaded));
    let receipt = loaded?;
    assert(read.ensures(("LANDING",), Ok(receipt)));
    let same = matches_source(&receipt, sha);
    assert(matches_source.ensures((&receipt, sha), same));
    if !landing_source(binary, same) {
        return Err(Failure::plain("ValueError",
            "landing preview source differs from publication".to_string()));
    }
    render(sha, &receipt, false)
}

#[verifier::prophetic]
pub(crate) open spec fn publication_product<'a, C, T>(
    config: &'a C, text: T, binary: Option<&'a str>,
) -> bool
    where T: Fn(&'a C, &'static str) -> Option<&'a str>,
{
    exists|kind: &'a str| #[trigger] text.ensures((config, "kind"), Some(kind))
        && if kind@ == "copier"@ { binary.is_none() }
        else { kind@ == "binary"@ && binary.is_some() && text.ensures((config, "binary"), binary) }
}

/// Resolve the product from the fetched config before reading the output directory.
pub(crate) fn publication_inputs<'a, C, T, D>(
    config: &'a C, text: T, dist: D,
) -> (out: Result<(Option<&'a str>, &'a str), Failure>)
    where T: Fn(&'a C, &'static str) -> Option<&'a str>,
        D: FnOnce(&'static str) -> Result<&'a str, Failure>,
    requires
        text.requires((config, "kind")),
        forall|kind: &'a str| #[trigger] text.ensures((config, "kind"), Some(kind))
            && kind@ == "binary"@ ==> text.requires((config, "binary")),
        forall|binary: Option<&'a str>| #[trigger] publication_product(config, text, binary)
            ==> dist.requires(("DIST",)),
    ensures
        (text.ensures((config, "kind"), None) && (out matches Err(e)
            && e.class == "ValueError" && e.reason@ == "missing "@ + "kind"@))
        || (exists|kind: &'a str| #[trigger] text.ensures((config, "kind"), Some(kind))
            && (out matches Err(e) && e.class == "ValueError"
                && if kind@ == "binary"@ {
                    text.ensures((config, "binary"), None)
                        && e.reason@ == "missing "@ + "binary"@
                } else {
                    kind@ != "copier"@ && e.reason@ == "unsupported product"@
                }))
        || (exists|binary: Option<&'a str>| #[trigger] publication_product(config, text, binary)
            && ((out matches Ok((actual, directory)) && actual == binary
                && dist.ensures(("DIST",), Ok(directory)))
                || (out matches Err(e) && dist.ensures(("DIST",), Err(e))))),
{
    let raw_kind = text(config, "kind");
    assert(text.ensures((config, "kind"), raw_kind));
    let kind = match required_text(raw_kind, "kind") {
        Ok(kind) => kind,
        Err(error) => return Err(Failure::plain("ValueError", error)),
    };
    assert(text.ensures((config, "kind"), Some(kind)));
    let binary = if super::same_text(kind, "copier") {
        None
    } else if super::same_text(kind, "binary") {
        let raw_binary = text(config, "binary");
        assert(text.ensures((config, "binary"), raw_binary));
        match required_text(raw_binary, "binary") {
            Ok(binary) => Some(binary),
            Err(error) => return Err(Failure::plain("ValueError", error)),
        }
    } else {
        return Err(Failure::plain("ValueError", "unsupported product".to_string()));
    };
    assert(publication_product(config, text, binary));
    let directory = dist("DIST");
    assert(dist.ensures(("DIST",), directory));
    Ok((binary, directory?))
}

#[derive(PartialEq, Eq, Debug)]
pub enum Publication { Create, Resume, Replay, Invalid }

pub fn publication(action: &str) -> (step: Publication)
    ensures step == (if action@ == "replay"@ { Publication::Replay }
        else if action@ == "create"@ { Publication::Create }
        else if action@ == "resume"@ { Publication::Resume } else { Publication::Invalid }),
{
    if super::same_text(action, "replay") { Publication::Replay }
    else if super::same_text(action, "create") { Publication::Create }
    else if super::same_text(action, "resume") { Publication::Resume }
    else { Publication::Invalid }
}

/// A fresh observation must authorize the draft before notes, uploads or publication.
pub fn resume_draft<T, E, F>(action: &str, invalid: E, resume: F) -> (out: Result<T, E>)
    where F: FnOnce() -> Result<T, E>,
    requires action@ == "resume"@ ==> resume.requires(()),
    ensures
        action@ != "resume"@ ==> out == Err(invalid),
        action@ == "resume"@ ==> resume.ensures((), out),
        out.is_ok() ==> action@ == "resume"@,
{
    proof {
        reveal_strlit("resume"); reveal_strlit("replay"); reveal_strlit("create");
        assert("resume"@[2] != "replay"@[2]);
        assert("resume"@[0] != "create"@[0]);
    }
    match publication(action) {
        Publication::Resume => resume(),
        _ => Err(invalid),
    }
}
pub(crate) enum NoteWrite { Utf16, Copy, CopySpace }

pub(crate) open spec fn note_transition(ch: char, pretty: bool, in_string: bool, escaped: bool)
    -> (NoteWrite, bool, bool)
{
    let write = if ch as u32 >= 127 { NoteWrite::Utf16 }
        else if !pretty && !in_string && (ch == ',' || ch == ':') { NoteWrite::CopySpace }
        else { NoteWrite::Copy };
    let inside = if ch == '"' && !escaped { !in_string } else { in_string };
    let pending = if ch as u32 >= 127 { escaped } else { in_string && ch == '\\' && !escaped };
    (write, inside, pending)
}

/// Advance the quote and escape state for one character of the serialized notes.
pub(crate) fn note_step(ch: char, pretty: bool, in_string: bool, escaped: bool)
    -> (out: (NoteWrite, bool, bool))
    ensures out == note_transition(ch, pretty, in_string, escaped),
{
    if ch as u32 > 126 {
        return (NoteWrite::Utf16, in_string, escaped);
    }
    let write = if !in_string && !pretty && matches!(ch, ',' | ':') {
        NoteWrite::CopySpace
    } else {
        NoteWrite::Copy
    };
    let inside = if ch == '"' && !escaped { !in_string } else { in_string };
    (write, inside, inside && ch == '\\' && !escaped)
}

pub(crate) open spec fn note_hex(n: int) -> char {
    super::files::hex_digit(n) as u8 as char
}

fn note_digit(n: u32) -> (digit: char)
    requires n < 16,
    ensures digit == note_hex(n as int),
{
    if n < 10 { (b'0' + n as u8) as char } else { (b'a' + (n - 10) as u8) as char }
}

pub(crate) open spec fn note_word(word: int) -> Seq<char> {
    seq!['\\', 'u', note_hex(word / 4096 % 16), note_hex(word / 256 % 16),
        note_hex(word / 16 % 16), note_hex(word % 16)]
}

fn append_note_word(text: &mut String, word: u32)
    ensures final(text)@ == old(text)@ + note_word(word as int),
{
    let ghost before = text@;
    text.push('\\');
    text.push('u');
    text.push(note_digit(word / 4096 % 16));
    text.push(note_digit(word / 256 % 16));
    text.push(note_digit(word / 16 % 16));
    text.push(note_digit(word % 16));
    assert(text@ =~= before + note_word(word as int));
}

/// The two surrogate words appear high first, with four lowercase digits each.
pub(crate) open spec fn note_part(ch: char, write: NoteWrite) -> Seq<char> {
    let scalar = ch as u32 as int;
    match write {
        NoteWrite::Copy => seq![ch],
        NoteWrite::CopySpace => seq![ch, ' '],
        NoteWrite::Utf16 => if scalar <= 0xffff { note_word(scalar) } else {
            let offset = scalar - 0x10000;
            note_word(0xd800 + offset / 1024) + note_word(0xdc00 + offset % 1024)
        },
    }
}

pub(crate) open spec fn note_prefix(raw: Seq<char>, pretty: bool) -> (Seq<char>, bool, bool)
    decreases raw.len(),
{
    if raw.len() == 0 { (Seq::empty(), false, false) } else {
        let prior = note_prefix(raw.drop_last(), pretty);
        let step = note_transition(raw.last(), pretty, prior.1, prior.2);
        (prior.0 + note_part(raw.last(), step.0), step.1, step.2)
    }
}

/// Consume the serialized characters once, retaining the exact text and both states.
pub(crate) fn note_text(raw: &str, pretty: bool) -> (text: String)
    ensures text@ == note_prefix(raw@, pretty).0,
{
    let mut text = String::new();
    let mut in_string = false;
    let mut escaped = false;
    let mut chars = raw.chars();
    let ghost mut seen = Seq::<char>::empty();
    loop
        invariant
            seen + chars.remaining() == raw@,
            (text@, in_string, escaped) == note_prefix(seen, pretty),
        decreases chars.remaining().len(),
    {
        let ghost before = chars.remaining();
        let Some(ch) = chars.next() else {
            assert(seen =~= raw@);
            return text;
        };
        let (write, inside, pending) = note_step(ch, pretty, in_string, escaped);
        let ghost prior = text@;
        match write {
            NoteWrite::Utf16 => {
                let scalar = ch as u32;
                if scalar <= 0xffff {
                    append_note_word(&mut text, scalar);
                } else {
                    let offset = scalar - 0x10000;
                    append_note_word(&mut text, 0xd800 + offset / 1024);
                    append_note_word(&mut text, 0xdc00 + offset % 1024);
                }
            },
            NoteWrite::Copy => text.push(ch),
            NoteWrite::CopySpace => {
                text.push(ch);
                text.push(' ');
            },
        }
        in_string = inside;
        escaped = pending;
        proof {
            assert(text@ =~= prior + note_part(ch, write));
            let extended = seen.push(ch);
            assert(extended.drop_last() =~= seen);
            assert(extended + chars.remaining() =~= seen + before);
            assert((text@, in_string, escaped) == note_prefix(extended, pretty));
            seen = extended;
        }
    }
}

/// A draft with no provenance obligations needs no body lookup or edit.
pub(crate) fn update_notes<E, R, W>(origins: bool, inspect: R, write: W)
    -> (out: Result<(), E>)
    where R: FnOnce(bool) -> Result<bool, E>, W: FnOnce() -> Result<(), E>,
    requires
        origins ==> inspect.requires((false,)),
        origins && inspect.ensures((false,), Ok(true)) ==> write.requires(()),
    ensures
        !origins ==> out == Ok(()),
        origins ==> (out matches Err(e) && inspect.ensures((false,), Err(e)))
            || (inspect.ensures((false,), Ok(false)) && out == Ok(()))
            || (inspect.ensures((false,), Ok(true)) && write.ensures((), out)),
{
    if !origins { return Ok(()); }
    let changed = inspect(false);
    assert(inspect.ensures((false,), changed));
    if changed? { write() } else { Ok(()) }
}

#[verifier::prophetic]
pub(crate) open spec fn upload_prefix<E, F: Fn(usize) -> Result<String, E>>(
    tag: &str, path: F, args: Seq<String>, n: nat,
) -> bool {
    args.len() == n + 2 && args[0]@ == "upload"@ && args[1]@ == tag@
        && forall|j: int| 2 <= j < n + 2 ==>
            path.ensures(((j - 2) as usize,), Ok(#[trigger] args[j]))
}

/// Send one ordered command only after every path in the missing set decoded.
pub(crate) fn upload_files<E, F, U>(tag: &str, count: usize, path: F, send: U)
    -> (out: Result<(), E>)
    where F: Fn(usize) -> Result<String, E>, U: FnOnce(Vec<String>) -> Result<(), E>,
    requires
        forall|j: usize| j < count ==> path.requires((j,)),
        forall|args: Vec<String>| count > 0 && upload_prefix(tag, path, args@, count as nat)
            ==> #[trigger] send.requires((args,)),
    ensures
        count == 0 ==> out == Ok(()),
        count > 0 ==> (exists|args: Vec<String>| upload_prefix(tag, path, args@, count as nat)
            && #[trigger] send.ensures((args,), out))
            || (out matches Err(e) && exists|i: usize, prefix: Seq<String>| i < count
                && #[trigger] upload_prefix(tag, path, prefix, i as nat) && path.ensures((i,), Err(e))),
{
    if count == 0 { return Ok(()); }
    let mut args = Vec::new();
    args.push("upload".to_string());
    args.push(tag.to_string());
    let mut i = 0usize;
    while i < count
        invariant
            i <= count,
            upload_prefix(tag, path, args@, i as nat),
            forall|j: usize| j < count ==> path.requires((j,)),
        decreases count - i,
    {
        let next = path(i);
        assert(path.ensures((i,), next));
        let value = next?;
        assert(path.ensures((i,), Ok(value)));
        let ghost before = args@;
        args.push(value);
        assert forall|j: int| 2 <= j <= i + 2 implies
            path.ensures(((j - 2) as usize,), Ok(#[trigger] args@[j])) by {
            if j < i + 2 { assert(path.ensures(((j - 2) as usize,), Ok(before[j]))); }
        }
        i += 1;
    }
    send(args)
}

/// Only a stable release can move main. Verify either the observed reference
/// or the response to a non-forced fast-forward before exposing the draft.
pub(crate) fn confirm_main<C, T, E, R, W, V>(
    session: C, stable: bool, read: R, write: W, verify: V,
) -> (out: Result<C, E>)
    where R: FnOnce(C) -> Result<(C, T, bool), E>,
          W: FnOnce(C, bool) -> Result<(C, T), E>,
          V: FnOnce(C, T) -> Result<C, E>,
    requires
        stable ==> read.requires((session,)),
        forall|c: C| stable ==> #[trigger] write.requires((c, false)),
        forall|c: C, value: T| stable ==> #[trigger] verify.requires((c, value)),
    ensures
        !stable ==> out == Ok(session),
        stable ==> (out matches Err(e) && read.ensures((session,), Err(e)))
            || exists|s: C, current: T, advance: bool|
                #[trigger] read.ensures((session,), Ok((s, current, advance))) &&
                if advance {
                    (out matches Err(e) && write.ensures((s, false), Err(e)))
                    || exists|next: C, reply: T| #[trigger] write.ensures((s, false), Ok((next, reply)))
                        && verify.ensures((next, reply), out)
                } else { verify.ensures((s, current), out) },
{
    if !stable { return Ok(session); }
    let seen = read(session);
    assert(read.ensures((session,), seen));
    let (s, current, advance) = seen?;
    assert(read.ensures((session,), Ok((s, current, advance))));
    if !advance { return verify(s, current); }
    let written = write(s, false);
    assert(write.ensures((s, false), written));
    let (next, reply) = written?;
    assert(write.ensures((s, false), Ok((next, reply))));
    verify(next, reply)
}

pub(crate) open spec fn preview_channel(stable: bool) -> bool { !stable }

/// Advance only from a newly read, checked draft. The last validation must
/// inspect the response to the write, even when the request itself succeeded.
pub(crate) fn finish_draft<C,T,E,R,V,A,P>(
    session: C, stable: bool, origins: bool, read: R, verify: V, refs: A, publish: P,
) -> (out: Result<(),E>)
    where
        R: FnOnce(C) -> Result<(C,T),E>,
        V: Fn(C,T,bool,bool,bool) -> Result<C,E>,
        A: FnOnce(C,bool) -> Result<C,E>,
        P: FnOnce(C,bool) -> Result<(C,T),E>,
    requires
        read.requires((session,)),
        forall|s:C, row:T, preview:bool| preview != stable ==> #[trigger] verify.requires((s,row,preview,true,origins)),
        forall|s:C| #[trigger] refs.requires((s,stable)),
        forall|s:C| #[trigger] publish.requires((s,false)),
        forall|s:C, row:T, preview:bool| preview != stable ==> #[trigger] verify.requires((s,row,preview,false,false)),
    ensures
        (out matches Err(e) && read.ensures((session,),Err(e)))
        || exists|s:C, draft:T| #[trigger] read.ensures((session,),Ok((s,draft))) && (
            (out matches Err(e) && verify.ensures((s,draft,preview_channel(stable),true,origins),Err(e)))
            || exists|checked:C| #[trigger] verify.ensures((s,draft,preview_channel(stable),true,origins),Ok(checked)) && (
                (out matches Err(e) && refs.ensures((checked,stable),Err(e)))
                || exists|ready:C| #[trigger] refs.ensures((checked,stable),Ok(ready)) && (
                    (out matches Err(e) && publish.ensures((ready,false),Err(e)))
                    || exists|last:C, reply:T| #[trigger] publish.ensures((ready,false),Ok((last,reply)))
                        && match out {
                            Err(e) => verify.ensures((last,reply,preview_channel(stable),false,false),Err(e)),
                            Ok(()) => exists|end:C| #[trigger] verify.ensures((last,reply,preview_channel(stable),false,false),Ok(end)),
                        }
                )
            )
        ),
{
    let observed = read(session);
    assert(read.ensures((session,),observed));
    let (s,draft) = observed?;
    assert(read.ensures((session,),Ok((s,draft))));
    let inspected = verify(s,draft,!stable,true,origins);
    assert(verify.ensures((s,draft,preview_channel(stable),true,origins),inspected));
    let checked = inspected?;
    assert(verify.ensures((s,draft,preview_channel(stable),true,origins),Ok(checked)));
    let guarded = refs(checked,stable);
    assert(refs.ensures((checked,stable),guarded));
    let ready = guarded?;
    assert(refs.ensures((checked,stable),Ok(ready)));
    let patched = publish(ready,false);
    assert(publish.ensures((ready,false),patched));
    let (last,reply) = patched?;
    assert(publish.ensures((ready,false),Ok((last,reply))));
    let accepted = verify(last,reply,!stable,false,false);
    assert(verify.ensures((last,reply,preview_channel(stable),false,false),accepted));
    let _ = accepted?;
    Ok(())
}


#[derive(PartialEq, Eq, Debug)]
pub enum Existing { Unrelated, Verify, Unfinished }

/// Another numbered preview can satisfy recovery only when it identifies the same landing.
pub fn landing_preview(different_tag: bool, same_series: bool, commit: bool, same_sha: bool,
                       published: bool) -> (choice: Existing)
    ensures
        (choice is Unrelated) == !(different_tag && same_series && commit && same_sha),
        (choice is Verify) == (different_tag && same_series && commit && same_sha && published),
        (choice is Unfinished) == (different_tag && same_series && commit && same_sha && !published),
{
    if !(different_tag && same_series && commit && same_sha) { Existing::Unrelated }
    else if published { Existing::Verify } else { Existing::Unfinished }
}

#[derive(PartialEq, Eq, Debug)]
pub enum HttpReply { Read, Missing, Error }

pub fn response_action(code: u16, successful: bool, optional: bool) -> (action: HttpReply)
    ensures
        (action is Missing) == (code == 404 && optional),
        (action is Read) == (200 <= code < 300 && successful),
        (action is Error) == (!(code == 404 && optional) && !(200 <= code < 300 && successful)),
{
    if code == 404 && optional { HttpReply::Missing }
    else if code >= 200 && code < 300 && successful { HttpReply::Read }
    else { HttpReply::Error }
}

pub fn missing_request_token(copier_cli: bool, token_present: bool) -> (missing: bool)
    ensures missing == (copier_cli && !token_present),
{ copier_cli && !token_present }

/// Which source-level request first consumes the token in the Python publication command.
pub fn token_at_landing(stable: bool, has_landing: bool) -> (first_landing: bool)
    ensures first_landing == (!stable && has_landing),
{ !stable && has_landing }

pub fn next_page(found: usize) -> (more: bool)
    ensures more == (found >= 100),
{ found >= 100 }
/// Order determines the first missing platform both in the plan and on disk.
pub(crate) fn binary_names(binary:&str) -> (names:[String;2])
    ensures names[0]@ == binary@ + "-macos-aarch64"@,
        names[1]@ == binary@ + "-linux-x86_64"@,
{
    let mut mac = binary.to_string();
    mac.push_str("-macos-aarch64");
    let mut linux = binary.to_string();
    linux.push_str("-linux-x86_64");
    [mac,linux]
}

pub(crate) fn sha_pin(raw:&str) -> (pin:String)
    ensures pin@ == "sha256:"@ + raw@,
{
    let mut pin = "sha256:".to_string();
    pin.push_str(raw);
    pin
}

/// Keep the keys and every row, including the hash of the manifest itself.
pub(crate) fn release_assets<'a>(rows:&[(&'a str,&str)]) -> (out:Vec<(&'a str,String)>)
    ensures out.len() == rows.len(),
        forall|i:int| 0 <= i < out.len() ==> #[trigger] out@[i].0 == rows@[i].0
            && out@[i].1@ == "sha256:"@ + rows@[i].1@,
{
    let mut pins:Vec<(&str,String)> = Vec::new();
    while pins.len() < rows.len()
        invariant pins.len() <= rows.len(),
            forall|j:int| 0 <= j < pins.len() ==> #[trigger] pins@[j].0 == rows@[j].0
                && pins@[j].1@ == "sha256:"@ + rows@[j].1@,
        decreases rows.len()-pins.len(),
    {
        let (name,raw) = rows[pins.len()];
        pins.push((name,sha_pin(raw)));
    }
    pins
}

pub(crate) type SourceFile<'a> = (&'a str,&'a [u8]);
pub(crate) type DigestRow<'a> = (&'a str,String);

#[verifier::prophetic]
pub(crate) open spec fn checked_prefix<'a,F:Fn(&'a str)->Result<String,String>,H:Fn(&'a [u8])->String>(
    files:Seq<SourceFile<'a>>, read:F, hash:H, rows:Seq<DigestRow<'a>>, count:int) -> bool {
    &&& 0 <= count <= files.len()
    &&& rows.len() == count + 2
    &&& forall|i:int| 2 <= i < count + 2 ==> (
        #[trigger] rows[i].0 == files[i-2].0
        && hash.ensures((files[i-2].1,),rows[i].1)
        && exists|v:String| #[trigger] read.ensures((files[i-2].0,),Ok(v)) && v@ == rows[i].1@)
}

/// Never substitute a digest from the downloaded manifest for the fixed file.
pub(crate) fn checksum_files<'a,F,H>(names:[&'a str;2], files:&[SourceFile<'a>], read:F, hash:H)
    -> (out:Result<Vec<DigestRow<'a>>,String>)
    where F:Fn(&'a str)->Result<String,String>, H:Fn(&'a [u8])->String,
    requires read.requires((names[0],)),
        (exists|d:String| #[trigger] read.ensures((names[0],),Ok(d))) ==> read.requires((names[1],)),
        forall|i:int| 0 <= i < files.len() ==> #[trigger] read.requires((files@[i].0,)),
        forall|i:int| 0 <= i < files.len() ==> #[trigger] hash.requires((files@[i].1,)),
    ensures
        (out matches Err(e) && read.ensures((names[0],),Err(e))) ||
        (exists|a:String| #[trigger] read.ensures((names[0],),Ok(a)) && (
            (out matches Err(e) && read.ensures((names[1],),Err(e))) ||
            (exists|b:String| #[trigger] read.ensures((names[1],),Ok(b)) && match out {
                Ok(rows) => rows@[0] == (names[0],a) && rows@[1] == (names[1],b)
                    && checked_prefix(files@,read,hash,rows@,files.len() as int),
                Err(e) => exists|i:int,prefix:Seq<DigestRow<'a>>| i < files.len()
                    && #[trigger] checked_prefix(files@,read,hash,prefix,i)
                    && prefix[0] == (names[0],a) && prefix[1] == (names[1],b)
                    && (read.ensures((files@[i].0,),Err(e))
                        || exists|expected:String,seen:String|
                            #[trigger] hash.ensures((files@[i].1,),expected)
                            && #[trigger] read.ensures((files@[i].0,),Ok(seen)) && expected@ != seen@
                            && e@ == "release file differs from fixed source: "@ + files@[i].0@),
            })
        )),
{
    let a = read(names[0])?;
    let b = read(names[1])?;
    let mut rows = vec![(names[0],a),(names[1],b)];
    let mut i = 0usize;
    while i < files.len()
        invariant
            checked_prefix(files@,read,hash,rows@,i as int),
            rows@[0].0 == names[0], rows@[1].0 == names[1],
            read.ensures((names[0],),Ok(rows@[0].1)), read.ensures((names[1],),Ok(rows@[1].1)),
            forall|j:int| 0 <= j < files.len() ==> #[trigger] read.requires((files@[j].0,)),
            forall|j:int| 0 <= j < files.len() ==> #[trigger] hash.requires((files@[j].1,)),
        decreases files.len()-i,
    {
        let (name,bytes) = files[i];
        let expected = hash(bytes);
        let seen = read(name)?;
        if !super::same_text(seen.as_str(),expected.as_str()) {
            let mut error = "release file differs from fixed source: ".to_string();
            error.push_str(name);
            return Err(error);
        }
        rows.push((name,expected));
        i+=1;
    }
    Ok(rows)
}

/// Only a complete inventory may open the manifest. Check its lines with
/// the selected interface, then bind the original bytes, not the sorted lines.
pub(crate) fn checksums<T:Copy,L,M,R,S,V,H>(inventory:Result<T,String>, original:bool,
    read:R, script:S, local:V, hash:H) -> (out:Result<(&'static str,String),String>)
    where R:FnOnce(&'static str)->Result<(L,M),String>,
        S:FnOnce(T,L)->Result<(),String>, V:FnOnce(T,L)->Result<(),String>, H:FnOnce(M)->String,
    requires
        inventory is Ok ==> read.requires(("SHA256SUMS",)),
        forall|l:L,m:M| inventory is Ok && #[trigger] read.ensures(("SHA256SUMS",),Ok((l,m)))
            ==> if original { script.requires((inventory.unwrap(),l)) } else { local.requires((inventory.unwrap(),l)) },
        forall|m:M| #[trigger] hash.requires((m,)),
    ensures match inventory {
        Err(e) => out == Err(e),
        Ok(t) => (out matches Err(e) && read.ensures(("SHA256SUMS",),Err(e))) ||
            exists|l:L,m:M| #[trigger] read.ensures(("SHA256SUMS",),Ok((l,m))) &&
                match out {
                    Err(e) => if original { script.ensures((t,l),Err(e)) } else { local.ensures((t,l),Err(e)) },
                    Ok((name,digest)) => name == "SHA256SUMS" && hash.ensures((m,),digest)
                        && if original { script.ensures((t,l),Ok(())) } else { local.ensures((t,l),Ok(())) },
                },
    },
{
    let rows = inventory?;
    let (lines,bytes) = read("SHA256SUMS")?;
    assert(read.ensures(("SHA256SUMS",),Ok((lines,bytes))));
    if original { script(rows,lines)?; } else { local(rows,lines)?; }
    Ok(("SHA256SUMS",hash(bytes)))
}

}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::super::component_cli::host::{Failure, json_input};
    use super::{Existing, landing_preview, next_page};
    use crate::publication::Commands;
    use crate::{codec, files, template_run};
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        fs,
        path::{Path, PathBuf},
    };

    // verus-boundary 3380acdd8e5c0b28147375f66aa78d408144fc1f49e50856dd15e7f4895707f0 Decode a typed field from the GitHub response.
    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str, String> {
        super::required_text(row[key].as_str(), key)
    }
    // verus-boundary d4bad9638ce3669bdaec2f47970e9e04dcae6963f1cce0a7cb5c97171bb37a50 Decode a typed field from the GitHub response.
    fn number(row: &Value, key: &str) -> Result<u64, String> {
        let value = &row[key];
        super::required_number(value.as_u64(), value.as_str(), key)
    }
    use super::super::require;
    /// The original source command invokes these release judges through the caller's PATH.
    pub trait PublishJudge {
        fn judge(&mut self, command: &str, request: Value) -> Result<Value, String>;
    }

    struct TemplateJudge;

    impl PublishJudge for TemplateJudge {
        // verus-boundary 9a48fa4d0b938f3b7a63b0af3a6abb2854b6b7d7c0ea6b0bf8f97ed3fa3a822e Encode the request and supply the three native judges and JSON null to dispatch_judge.
        fn judge(&mut self, command: &str, request: Value) -> Result<Value, String> {
            let text = request.to_string();
            super::dispatch_judge(
                command,
                text.as_bytes(),
                Value::Null,
                |input| template_run::publication(input),
                |input| template_run::release(input),
                |input| template_run::binary_origins(input),
            )
        }
    }
    // verus-boundary 60c37af6706605a51e9446cbad432a4540dfe510db9b899519a74255c881d7b1 Encode release or ref evidence for the publication judge.
    fn check_release(
        release: &Value,
        tag: &str,
        preview: bool,
        draft: bool,
        assets: &BTreeMap<String, String>,
        judge: &mut impl PublishJudge,
    ) -> Result<(), String> {
        let data =
            json!({"release":release,"tag":tag,"prerelease":preview,"draft":draft,"assets":assets});
        judge.judge("template-release-v1", data).map(|_| ())
    }
    // verus-boundary 7e0419ceba713fb861b6f684de50d8b09a727e359328e70e1e8488a6b5e1c67f Encode release or ref evidence for the publication judge.
    fn check_ref(
        name: &str,
        sha: &str,
        reference: Value,
        judge: &mut impl PublishJudge,
    ) -> Result<(), String> {
        judge.judge(
            "template-publication-v1",
            json!({"kind":"ref","source":sha,"name":format!("refs/{name}"),"reference":reference}),
        )?;
        Ok(())
    }

    // verus-boundary c77a2468a06f055c26ce5ed43cdeb0e1c8fd30cf5832a2cffd90c1ddf7c208c9 Decode HTTP response parts or encode a repository API path.
    pub(crate) fn http_parts<'a>(
        reply: &'a crate::publication::Reply,
        method: &str,
        tail: &str,
    ) -> Result<(u16, &'a str, &'a [u8]), String> {
        let separator = super::http_separator(&reply.stdout).ok_or_else(|| {
            format!(
                "gh api {method} {tail} exited {} without an HTTP response",
                reply.exit
            )
        })?;
        let header =
            std::str::from_utf8(&reply.stdout[..separator.0]).map_err(|e| e.to_string())?;
        let status_line = header.lines().next().ok_or("missing HTTP status")?;
        let mut words = status_line.split_ascii_whitespace();
        require(
            words.next().is_some_and(|v| v.starts_with("HTTP/")),
            "invalid HTTP status line",
        )?;
        let status = words
            .next()
            .ok_or("missing HTTP status")?
            .parse::<u16>()
            .map_err(|e| e.to_string())?;
        let body = &reply.stdout[separator.0 + separator.1..];
        Ok((status, status_line, body))
    }

    pub struct Github<'a, C> {
        pub commands: &'a mut C,
        pub repo: &'a str,
    }
    impl<C: Commands> Github<'_, C> {
        // verus-boundary b578dc8370729a2decbb0974caf39e1dc4904fa43ed48c986edff196d5be54bc Decode HTTP response parts or encode a repository API path.
        fn path(&self, tail: &str) -> String {
            format!("repos/{}/{tail}", self.repo)
        }
        // verus-boundary d594730c404e7be4a127af63fb991c2682fca91ab85adb42f6441e2517fe7056 Execute the GitHub transport and return the original response.
        fn request(
            &mut self,
            tail: &str,
            request: super::Request<'_, Value>,
        ) -> Result<Value, Failure> {
            let (method, data, optional) = super::request_parts(request);
            let input = crate::publication::prepare_request_body(data.as_ref(), |data| {
                self.commands.body(data)
            })?;
            let args = super::http_args(method, self.repo, tail, input);
            let reply = self.commands.execute("gh", &args)?;
            // gh includes the transport status even for an HTTP error without a JSON body.
            let (status, status_line, body) = http_parts(&reply, method, tail)?;
            let action = super::response_action(status, reply.exit == 0, optional);
            if action == super::HttpReply::Missing {
                return Ok(Value::Null);
            }
            if action == super::HttpReply::Error {
                let detail = String::from_utf8_lossy(&body[..body.len().min(4096)]);
                let reason = status_line.splitn(3, ' ').nth(2).unwrap_or("");
                let native = format!("{status_line} ({method} {tail}): {detail:?}");
                return Err(
                    Failure::http(status, reason, method, tail, &detail, native).at("request.open")
                );
            }
            Ok(codec::json(body)?)
        }
        // verus-boundary 7ff66af35ecbf1a8b44013c054939caac830af1268203fb487c23499beb0f884 Execute the GitHub transport and return the original response.
        fn get(&mut self, tail: &str) -> Result<Value, Failure> {
            self.request(tail, super::Request::Get)
        }
        // verus-boundary ae62807dd77ada7a62e5f881b99d712a7e577f91e1f1e2d3c04d7d9d5d3c1060 Execute the GitHub transport and return the original response.
        fn optional(&mut self, tail: &str) -> Result<Value, Failure> {
            self.request(tail, super::Request::Optional)
                .map_err(|e| e.at("optional.request"))
        }
        // verus-boundary 6735feb5af9641a2a31d09d19810ae97f3360a97e8f8aed6bb83459a11a895b4 Execute the GitHub transport and return the original response.
        fn write(&mut self, method: &str, tail: &str, data: Value) -> Result<Value, Failure> {
            self.request(tail, super::Request::Write(method, data))
        }
        // verus-boundary 578d35f1b1c88b70ba614a97c5796cf6d811627a9e0351df85fcf394a2a16dfb Execute the GitHub transport and return the original response.
        fn release_command(&mut self, args: &[String]) -> Result<(), String> {
            use std::io::Write;
            let argv = super::release_args(args, self.repo);
            crate::publication::transfer_asset(
                self.commands.execute("gh", &argv),
                |reply| {
                    std::io::stdout()
                        .lock()
                        .write_all(&reply.stdout)
                        .map_err(|e| e.to_string())?;
                    Ok((reply.exit, reply.exit == 0))
                },
                |code| format!("gh release exited {code}"),
            )
        }
        // verus-boundary c33a36a87c05dacb781d408d5e100e08b1a3b9bd19de7d35921ddf53ef5ff657 Execute the GitHub transport and return the original response.
        fn config(&mut self, sha: &str) -> Result<Value, Failure> {
            super::super::template_plan::host::fixed_config(
                self.commands,
                self.repo,
                sha,
                Some("cannot read release config at fixed source"),
            )
        }

        // verus-boundary f356eb8b9a06ba16278ab45b8afaf683ae1271e33d12d3ca00f2b066576dc5fa Supply the build attempt command and typed JSON decoder to decode_reply and workflow_rows.
        fn jobs(&mut self, run: u64, attempt: u64) -> Result<Vec<Value>, String> {
            let argv = vec![
                "api".into(),
                "--paginate".into(),
                "--slurp".into(),
                self.path(&format!(
                    "actions/runs/{run}/attempts/{attempt}/jobs?per_page=100"
                )),
            ];
            use super::super::template_plan::{
                PageSource, decode_reply, host::take_page, workflow_rows,
            };
            let pages: Vec<Value> = decode_reply(
                self.commands
                    .execute("gh", &argv)
                    .map(|r| (r.exit, r.stdout)),
                |_| "cannot read build attempt jobs".to_owned(),
                |bytes| serde_json::from_slice(&bytes).map_err(|e| e.to_string()),
            )?;
            workflow_rows(Some(pages), PageSource::BuildJobs, take_page).map_err(String::from)
        }
        // verus-boundary 6f86d5f5cc68d72036a975004f34caee54b273dcd5c3fd4ae957eeec39651945 Read paginated release records through next_page and return the requested tag.
        fn tagged(&mut self, tag: &str) -> Result<Value, Failure> {
            let public = self
                .optional(&format!("releases/tags/{tag}"))
                .map_err(|e| e.at("tag.optional"))?;
            if !public.is_null() {
                return Ok(public);
            }
            let mut found = None;
            let mut page = 1;
            loop {
                let list = self
                    .get(&format!("releases?per_page=100&page={page}"))
                    .map_err(|e| e.at("tag.page"))?;
                let rows = list.as_array().ok_or("expected release page")?;
                for row in rows {
                    if row["tag_name"] == tag {
                        require(found.is_none(), "ambiguous existing release")?;
                        found = Some(row.clone());
                    }
                }
                if !next_page(rows.len()) {
                    return Ok(found.unwrap_or(Value::Null));
                }
                page += 1;
            }
        }
        // verus-boundary 836fe553fae6166b2be27827120328c60997e9b7d79675da02b58501caaee522 Supply candidate GitHub tags and commits to landing_preview.
        fn existing_landing(&mut self, tag: &str, sha: &str) -> Result<Option<String>, Failure> {
            let series = format!(
                "{}.",
                tag.rsplit_once('.').map_or(tag, |(prefix, _)| prefix)
            );
            let list = self
                .get(&format!("git/matching-refs/tags/{series}"))
                .map_err(|e| e.at("landing.refs"))?;
            for row in list.as_array().ok_or("invalid tag references")? {
                let reference = field(row, "ref")?;
                let name = reference.strip_prefix("refs/tags/").unwrap_or(reference);
                let same_series = name.strip_prefix(&series).is_some_and(|serial| {
                    crate::verified_recipe::delivery::decimal_text(serial.as_bytes(), false)
                });
                let facts = (
                    name != tag,
                    same_series,
                    row["object"]["type"] == "commit",
                    row["object"]["sha"] == sha,
                );
                if matches!(
                    landing_preview(facts.0, facts.1, facts.2, facts.3, false),
                    Existing::Unrelated
                ) {
                    continue;
                }
                let prior = self
                    .optional(&format!("releases/tags/{name}"))
                    .map_err(|e| e.at("landing.optional"))?;
                if matches!(
                    landing_preview(facts.0, facts.1, facts.2, facts.3, prior["draft"] == false),
                    Existing::Verify
                ) {
                    check_release(
                        &prior,
                        name,
                        true,
                        false,
                        &BTreeMap::new(),
                        &mut TemplateJudge,
                    )?;
                    return Ok(Some(name.to_string()));
                }
                return Err(format!(
                    "unfinished preview {name} already refers to the selected landing"
                )
                .into());
            }
            Ok(None)
        }
        // verus-boundary 944e019edc4f3f0f63376caef22b22b4fe1605b70e037067ee12b09e703bd146 Pass the observed tag, release and digests to the publication judge.
        fn state(
            &mut self,
            tag: &str,
            sha: &str,
            preview: bool,
            digests: &BTreeMap<String, String>,
            release: &Value,
            judge: &mut impl PublishJudge,
        ) -> Result<Value, String> {
            let reference = self.optional(&format!("git/ref/tags/{tag}"))?;
            judge.judge("template-publication-v1",
                json!({"kind":"state","source":sha,"tag":tag,"reference":reference,"prerelease":preview,"release":release,"assets":digests}),
            )
        }
    }

    // verus-boundary dd3b5d1b3f5d338f6e6d7de159858f58a37cfe5b08416bc03a059cf37669d30e Supply file identities, raw manifest and the two line verification interfaces to checksum_files and checksums.
    fn checksums(
        dir: &Path,
        binary: &str,
        source_files: &BTreeMap<String, Vec<u8>>,
        judge: &mut impl PublishJudge,
        original: bool,
    ) -> Result<BTreeMap<String, String>, String> {
        let names = super::binary_names(binary);
        let files: Vec<_> = source_files
            .iter()
            .map(|(n, b)| (n.as_str(), b.as_slice()))
            .collect();
        let observed = super::checksum_files(
            [&names[0], &names[1]],
            &files,
            |name| files::file_identity(&dir.join(name)).map(|(hash, _)| hash),
            files::sha256,
        );
        let lines_for = |rows: &[super::DigestRow<'_>]| -> Vec<String> {
            rows.iter()
                .map(|(name, digest)| format!("{digest}  {name}"))
                .collect()
        };
        let (name, digest) = super::checksums(
            observed.as_deref().map_err(Clone::clone),
            original,
            |name| {
                let text = fs::read_to_string(dir.join(name)).map_err(|e| e.to_string())?;
                let lines = text.lines().map(str::to_owned).collect::<Vec<_>>();
                Ok((lines, text))
            },
            |rows, lines| {
                judge.judge(
                    "template-publication-v1",
                    json!({"kind":"checksums","lines":lines,"expected":lines_for(rows)}),
                )?;
                Ok(())
            },
            |rows, lines| template_run::verify_manifest_lines(lines_for(rows), lines),
            |text| files::sha256(text.as_bytes()),
        )?;
        let mut expected: BTreeMap<_, _> = observed?
            .into_iter()
            .map(|(n, d)| (n.to_owned(), d))
            .collect();
        expected.insert(name.to_owned(), digest);
        Ok(expected)
    }

    // verus-boundary 9b1d51d1ab01161db2feb2d15fe8434ee3de4583e92ffb975ae32ac2a592e210 Project the ordered digest map and collect the verified release_assets rows into the judge request.
    fn release_assets(digests: &BTreeMap<String, String>) -> BTreeMap<String, String> {
        let rows: Vec<_> = digests
            .iter()
            .map(|(n, d)| (n.as_str(), d.as_str()))
            .collect();
        super::release_assets(&rows)
            .into_iter()
            .map(|(name, pin)| (name.to_owned(), pin))
            .collect()
    }
    // verus-boundary a78006340d27790b658adbe9b4dc8bb86de7723d076fddb2b0c5fe730d956fe1 Supply the selected Serde spelling to note_text.
    pub fn notes_json(value: &Value, pretty: bool) -> Result<String, String> {
        let raw = if pretty {
            serde_json::to_string_pretty(value)
        } else {
            serde_json::to_string(value)
        }
        .map_err(|e| e.to_string())?;
        Ok(super::note_text(&raw, pretty))
    }

    pub struct Env(pub BTreeMap<String, String>);
    impl Env {
        // verus-boundary 1e70233b337f850aecfc28be2da8a08f47b8a921e0840f59db2896e4b4d2afe4 Read workflow environment values with the required wire type.
        fn read(&self, key: &str) -> Result<&str, Failure> {
            self.0
                .get(key)
                .map(String::as_str)
                .ok_or_else(|| Failure::key(key))
        }
        // verus-boundary 7063a7dc84f71973250d3d825425a14b6c52552407115aa375a1e8107fea8205 Read workflow environment values with the required wire type.
        fn value(&self, key: &str) -> Result<Value, Failure> {
            json_input(self.read(key)?)
        }
        // verus-boundary ca8dbd2d2c9c93aadece1c280bf9a3762ac1e69889d9d873d28c419039572a2e Read workflow environment values with the required wire type.
        fn integer(&self, key: &str) -> Result<u64, String> {
            super::required_number(None, Some(self.read(key)?), key)
        }
    }
    // verus-boundary 9dea08293120b5dcc8dc25f5f1f2a0a41e6f64ceb64c80a6fa51aaef1a607042 Supply build observations or notes to the external judge and decode the reply.
    pub fn origins<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        config: &Value,
        sha: &str,
        binary: &str,
        digests: &BTreeMap<String, String>,
    ) -> Result<Value, String> {
        origins_component(gh, env, config, sha, binary, digests, &mut TemplateJudge)
            .map_err(Failure::native)
    }

    // verus-boundary f7f3beb684542c7f8063629eff9b9ca7c69bf8f2c2973aad73edf352b585d1d0 Supply the native inputs to the origins query and submit both platform receipts through attempt_records.
    fn origins_component<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        config: &Value,
        sha: &str,
        binary: &str,
        digests: &BTreeMap<String, String>,
        judge: &mut impl PublishJudge,
    ) -> Result<Value, Failure> {
        let data = fs::read(env.read("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?;
        let event = codec::json(&data)?;
        let repository = gh.repo;
        let (run_id, mut query, outputs) = super::read_origins_query(
            |key| number(&event["workflow_run"], key).map_err(Failure::from),
            |key| env.integer(key).map_err(Failure::from),
            |key| field(&config["check"], key).map_err(Failure::from),
            |id, attempt| gh.get(&format!("actions/runs/{id}/attempts/{attempt}")),
            |key| env.read(key),
            |input| {
                let mut query = json!({"repository":repository,"binary":binary,"source":sha,"workflow":input.workflow,
                    "check_id":input.check_id,"check_attempt":input.check_attempt,"check":null,
                    "run_id":input.run_id,"current_attempt":input.current_attempt,"workflow_sha":input.workflow_sha});
                query["check"] = input.check;
                query
            },
            |key| env.value(key),
        )?;
        let mut previous = None;
        for (key, platform) in [("macos", "macos-aarch64"), ("linux", "linux-x86_64")] {
            let selected = codec::json(field(&outputs, key)?.as_bytes())?;
            let attempt = number(&selected, "attempt")?;
            let artifact = number(&selected, "id")?;
            let records = super::attempt_records(
                &mut *gh,
                run_id,
                attempt,
                previous,
                |gh, id, n| {
                    let run = gh.get(&format!("actions/runs/{id}/attempts/{n}"))?;
                    Ok((gh, run))
                },
                |gh, id, n| gh.jobs(id, n).map_err(Failure::from),
            )?;
            let (_, run, jobs) = &records;
            query[key] = json!({"selected_run":number(&selected,"run")?,"attempt":attempt,"artifact_id":artifact,
                "archive":selected["archive"],"file":selected["file"],"downloaded":digests.get(&format!("{binary}-{platform}")).ok_or("missing build digest")?,
                "run":run,"jobs":jobs,"artifact":gh.get(&format!("actions/artifacts/{artifact}"))?});
            previous = Some(records);
        }
        Ok(judge.judge("template-binary-origins-v1", query)?)
    }
    // verus-boundary b74f4ad91709a6db33a01e39fc3ec818342498424ecb10e001c8301db308c738 Supply build observations or notes to the external judge and decode the reply.
    fn draft_notes(
        release: &Value,
        expected: &str,
        verify: bool,
        judge: &mut impl PublishJudge,
    ) -> Result<bool, String> {
        judge.judge("template-publication-v1",json!({"kind":"draft","release":release,"origins":true,"verify":verify,"expected":expected}))?
            .as_bool().ok_or_else(||"invalid draft decision".into())
    }
    // verus-boundary fb629a3766ab4b948cad7733991ccf5ae847b97ee19126fd66e00b5e125b65f4 Invoke the release asset transfer process.
    fn asset_command<C: Commands>(
        gh: &mut Github<C>,
        tag: &str,
        directory: &Path,
    ) -> Result<(), String> {
        let directory = directory.to_str().ok_or("invalid release directory")?;
        gh.release_command(&super::download_args(tag, directory))
    }

    // verus-boundary b1e69749fe89c54bd0acee9cc31b790ab2d713372713811ecff2f473e621bef5 Bind template or component CLI inputs and the selected GitHub transport.
    pub fn publish<C: Commands>(gh: &mut Github<C>, env: &Env) -> Result<Option<String>, String> {
        publish_component(gh, env).map_err(Failure::native)
    }

    // verus-boundary aa83cf55b65482a0ca6851b814cab0ad8370451a69226543bed5573bfafddeb6 Bind template or component CLI inputs and the selected GitHub transport.
    pub fn publish_component<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
    ) -> Result<Option<String>, Failure> {
        publish_script(gh, env, true)
    }

    // verus-boundary 70d1d32f3ea3c71771d86de79178bb5567b62c4c9c77a6da6683fb2f2ac8811a Bind template or component CLI inputs and the selected GitHub transport.
    pub fn publish_script<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        request_token_available: bool,
    ) -> Result<Option<String>, Failure> {
        publish_from(gh, env, request_token_available, &mut TemplateJudge, false)
    }

    // verus-boundary d16a5b03b88a54a094a4b58b3cf30f18b4293451dd7d400545e5eb7626e2460e Supply the actual ref, workflow inputs and notes to the publication decisions and draft checks.
    fn publish_from<C: Commands>(
        gh: &mut Github<C>,
        env: &Env,
        request_token_available: bool,
        judge: &mut impl PublishJudge,
        original: bool,
    ) -> Result<Option<String>, Failure> {
        let mode = env
            .read("MODE")
            .map_err(|e| e.at("main.input_generator").at("main.inputs"))?;
        let tag = env
            .read("TAG")
            .map_err(|e| e.at("main.input_generator").at("main.inputs"))?;
        let sha = env
            .read("SOURCE_SHA")
            .map_err(|e| e.at("main.input_generator").at("main.inputs"))?;
        let config = gh.config(sha).map_err(|e| e.at("main.config"))?;
        let stable = super::stable_mode(mode).ok_or("unsupported publication mode")?;
        let (binary, directory) = super::publication_inputs(
            &config,
            |row, key| row[key].as_str(),
            |key| env.read(key).map_err(|e| e.at("main.dist")),
        )?;
        let dist = PathBuf::from(directory);
        if !dist.is_dir() {
            fs::create_dir(&dist).map_err(|e| Failure::io(e, &dist))?;
        }
        let landing = !original
            && super::token_at_landing(stable, env.0.get("LANDING").is_some_and(|s| !s.is_empty()));
        if !request_token_available {
            let failure = Failure::key("GH_TOKEN").at("request.token");
            return Err(if landing {
                failure.at("landing.refs").at("main.landing")
            } else {
                failure
                    .at("optional.request")
                    .at("tag.optional")
                    .at("main.tag")
            });
        }
        if let Some(existing) = if landing {
            gh.existing_landing(tag, sha)
                .map_err(|e| e.at("main.landing"))?
        } else {
            None
        } {
            return Ok(Some(format!(
                "Dependency landing {sha} already has preview {existing}"
            )));
        }
        let mut release = gh.tagged(tag).map_err(|e| e.at("main.tag"))?;
        let source_files = if original {
            BTreeMap::new()
        } else {
            super::super::template_plan::host::release_files(gh.commands, gh.repo, sha, &config)?
        };
        if let Some(bin) = binary.filter(|_| !stable) {
            let mut lines = String::new();
            for name in super::binary_names(bin) {
                let (digest, _) = files::file_identity(&dist.join(&name))?;
                lines.push_str(&format!("{digest}  {name}\n"));
            }
            for (name, bytes) in &source_files {
                let path = files::prepare_publication(&dist, name)?;
                fs::write(&path, bytes).map_err(|e| Failure::io(e, &path))?;
                lines.push_str(&format!("{}  {name}\n", files::sha256(bytes)));
            }
            fs::write(dist.join("SHA256SUMS"), lines).map_err(|e| e.to_string())?;
        }
        if stable {
            let parent = env.read("PREVIEW").map_err(|e| e.at("main.preview"))?;
            let (version, _) = super::super::template_plan::host::preview_id(parent)?;
            require(
                tag.strip_prefix('v') == Some(version),
                "stable tag differs from public preview version",
            )?;
            let name = format!("tags/{parent}");
            let reference = gh
                .get(&format!("git/ref/{name}"))
                .map_err(|e| e.at("main.preview_ref"))?;
            check_ref(&name, sha, reference, judge)?;
            if binary.is_some() {
                asset_command(gh, parent, &dist)?;
            }
        }
        let digests = binary
            .map(|bin| checksums(&dist, bin, &source_files, judge, original))
            .transpose()?
            .unwrap_or_default();
        let assets = release_assets(&digests);
        let origins = if !stable {
            binary
                .map(|bin| origins_component(gh, env, &config, sha, bin, &digests, judge))
                .transpose()?
        } else {
            None
        };
        if stable {
            let parent = env.read("PREVIEW").map_err(|e| e.at("main.preview"))?;
            check_release(
                &gh.get(&format!("releases/tags/{parent}"))
                    .map_err(|e| e.at("main.preview_release"))?,
                parent,
                true,
                false,
                &assets,
                judge,
            )?;
        }
        let decision = gh.state(tag, sha, !stable, &digests, &release, judge)?;
        use super::{Publication, publication};
        let step = publication(field(&decision, "action")?);
        require(step != Publication::Invalid, "invalid publication decision")?;
        if step == Publication::Replay {
            if let Some(bin) = binary {
                let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
                asset_command(gh, tag, tmp.path())?;
                check_release(
                    &release,
                    tag,
                    !stable,
                    false,
                    &release_assets(&checksums(tmp.path(), bin, &source_files, judge, original)?),
                    judge,
                )?;
            }
            if stable {
                check_ref(
                    "heads/main",
                    sha,
                    gh.get("git/ref/heads/main")
                        .map_err(|e| e.at("main.replayed_head"))?,
                    judge,
                )?;
            }
            return Ok(None);
        }
        let name = format!("tags/{tag}");
        let reference = if decision["create_tag"] == true {
            gh.write(
                "POST",
                "git/refs",
                json!({"ref":format!("refs/{name}"),"sha":sha}),
            )?
        } else {
            gh.get(&format!("git/ref/{name}"))?
        };
        let mut notes = super::notes_after_ref(
            &name,
            sha,
            reference,
            stable,
            landing,
            binary.is_some(),
            |name, sha, reference| check_ref(name, sha, reference, judge).map_err(Failure::from),
            |stable, sha| {
                Ok(if stable {
                    format!("Verified preview {} at {sha}", env.read("PREVIEW")?)
                } else {
                    format!("Preview of {sha}")
                })
            },
            |key| env.value(key),
            |receipt, sha| receipt["sha"] == sha,
            |sha, receipt, pretty| {
                Ok(format!(
                    "Preview of {sha}\n\nDependency landing\n{}",
                    notes_json(receipt, pretty)?
                ))
            },
        )?;
        if let Some(ref evidence) = origins {
            notes.push_str(&format!(
                "\n\nBuild origins\n\n```json\n{}\n```",
                notes_json(evidence, true)?
            ));
        }
        if step == Publication::Create {
            release=gh.write("POST","releases",json!({"tag_name":tag,"target_commitish":sha,"name":tag,"body":notes,"draft":true,"prerelease":!stable}))?;
        }
        let address = format!("releases/{}", number(&release, "id")?);
        let current = gh.get(&address).map_err(|e| e.at("main.current"))?;
        let decision = gh.state(tag, sha, !stable, &digests, &current, judge)?;
        super::resume_draft(
            field(&decision, "action")?,
            Failure::from("expected a verified draft".to_string()),
            || {
                let has_origins = origins.is_some() || landing;
                super::update_notes(
                    has_origins,
                    |verify| draft_notes(&current, &notes, verify, judge).map_err(Failure::from),
                    || {
                        gh.write("PATCH", &address, json!({"body":notes}))
                            .map(|_| ())
                    },
                )?;
                let missing = decision["missing"].as_array().ok_or("invalid upload set")?;
                super::upload_files(
                    tag,
                    missing.len(),
                    |i| {
                        let path = dist.join(missing[i].as_str().ok_or("invalid asset name")?);
                        Ok(path.to_str().ok_or("invalid release directory")?.to_owned())
                    },
                    |args| gh.release_command(&args),
                )?;
                super::finish_draft(
                    (gh, judge),
                    stable,
                    has_origins,
                    |(gh, judge)| {
                        let draft = gh.get(&address).map_err(|e| e.at("main.draft"))?;
                        Ok::<_, Failure>(((gh, judge), draft))
                    },
                    |(gh, judge), row, preview, draft, verify_notes| {
                        check_release(&row, tag, preview, draft, &assets, judge)?;
                        if verify_notes {
                            draft_notes(&row, &notes, true, judge)?;
                        }
                        Ok((gh, judge))
                    },
                    |(gh, judge), stable| {
                        check_ref(&name, sha, gh.get(&format!("git/ref/{name}"))?, judge)?;
                        super::confirm_main(
                            (gh, judge),
                            stable,
                            |(gh, judge)| {
                                let main = gh
                                    .get("git/ref/heads/main")
                                    .map_err(|e| e.at("main.head"))?;
                                let advance = judge.judge(
                                    "template-publication-v1",
                                    json!({"kind":"main","source":sha,"reference":main}),
                                )? == true;
                                Ok(((gh, judge), main, advance))
                            },
                            |(gh, judge), force| {
                                let reply = gh.write(
                                    "PATCH",
                                    "git/refs/heads/main",
                                    json!({"sha":sha,"force":force}),
                                )?;
                                Ok(((gh, judge), reply))
                            },
                            |(gh, judge), main| {
                                check_ref("heads/main", sha, main, judge)?;
                                Ok((gh, judge))
                            },
                        )
                    },
                    |(gh, judge), draft| {
                        let reply = gh
                            .write("PATCH", &address, json!({"draft":draft}))
                            .map_err(|e| e.at("main.publish"))?;
                        Ok(((gh, judge), reply))
                    },
                )?;
                Ok(None)
            },
        )
    }
    // verus-boundary 99445cadac1bd3858e7d225dd1063de4d716aaf2c99206410700d126d7289a5a Bind template or component CLI inputs and the selected GitHub transport.
    pub fn run() -> Result<(), Failure> {
        let mut commands = crate::publication::content::template_commands()?;
        run_from(&mut commands, &mut TemplateJudge, false, false)
    }

    // verus-boundary 2a0dd1fe4248d1775b1e1b372c19e9b0f47351d349ddccb615ad0ba22d275ada Bind template or component CLI inputs and the selected GitHub transport.
    pub fn run_mode(copier_cli: bool) -> Result<(), Failure> {
        let mut commands = crate::publication::content::template_commands_for(copier_cli)?;
        run_from(&mut commands, &mut TemplateJudge, copier_cli, false)
    }

    /// Use the original host's command and network implementations for each publication operation.
    // verus-boundary 298cdf6fef98c2703e2dfe947eba91ca7521ac92d615d78737a56e6253c04c53 Bind template or component CLI inputs and the selected GitHub transport.
    pub fn run_original(
        commands: &mut impl Commands,
        judge: &mut impl PublishJudge,
    ) -> Result<(), Failure> {
        run_from(commands, judge, true, true)
    }

    // verus-boundary 3f3cddfffbc52d3486bd87bd49c4c08fa55ccac3428002702612856741e6104d Bind template or component CLI inputs and the selected GitHub transport.
    fn run_from(
        commands: &mut impl Commands,
        judge: &mut impl PublishJudge,
        copier_cli: bool,
        original: bool,
    ) -> Result<(), Failure> {
        let keys = [
            "MODE",
            "TAG",
            "SOURCE_SHA",
            "DIST",
            "PREVIEW",
            "LANDING",
            "GITHUB_EVENT_PATH",
            "BUILD_RECEIPTS",
            "GITHUB_RUN_ID",
            "GITHUB_RUN_ATTEMPT",
            "GITHUB_SHA",
        ];
        let env = Env(keys
            .into_iter()
            .filter_map(|k| std::env::var(k).ok().map(|v| (k.to_owned(), v)))
            .collect());
        let repo = super::super::component_cli::host::env("GITHUB_REPOSITORY")
            .map_err(|e| e.at("publish.repository"))?;
        if let Some(line) = publish_from(
            &mut Github {
                commands,
                repo: &repo,
            },
            &env,
            !super::missing_request_token(copier_cli, std::env::var_os("GH_TOKEN").is_some()),
            judge,
            original,
        )
        .map_err(|e| (if original { e.source_request() } else { e }).at("publish.call"))?
        {
            println!("{line}");
        }
        Ok(())
    }
}
