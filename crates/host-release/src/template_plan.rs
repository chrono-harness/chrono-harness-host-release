//! Select a producer release from its public preview and original source checks.
#[cfg(verus_keep_ghost)]
use super::native_delivery::command_output;
#[cfg(verus_keep_ghost)]
use super::workflow_identity::matches_at;
#[cfg(not(verus_keep_ghost))]
use crate::delivery::command_output;
#[cfg(not(verus_keep_ghost))]
use crate::identity::matches_at;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

use super::delivery::text_fields;
#[cfg(verus_keep_ghost)]
use super::delivery::text_pair;

verus! {
/// Compare base...head once. Only this response can reach the containment judge.
pub(crate) fn require_branch<T, E, R, J>(
    repo: &str, base: &str, head: &str, compare: R, judge: J,
) -> (out: Result<(), E>)
    where R: FnOnce(&str, &str, &str) -> Result<T, E>,
          J: FnOnce(&str, T) -> Result<(), E>,
    requires
        compare.requires((repo, base, head)),
        forall|v: T| compare.ensures((repo, base, head), Ok(v))
            ==> #[trigger] judge.requires(("contains", v)),
    ensures
        (out matches Err(e) && compare.ensures((repo, base, head), Err(e)))
        || exists|v: T| #[trigger] compare.ensures((repo, base, head), Ok(v))
            && judge.ensures(("contains", v), out),
{
    let reply = compare(repo, base, head);
    assert(compare.ensures((repo, base, head), reply));
    let comparison = reply?;
    assert(compare.ensures((repo, base, head), Ok(comparison)));
    judge("contains", comparison)
}

/// The selected stable tag must point to a commit already on main.
/// Explicit releases and rolling releases use the same comparison direction.
pub(crate) fn stable_revision<C, E, R, A>(session:C, tag:&str, read:R, contains:A)
    -> (out:Result<String,E>)
    where R:FnOnce(C,&str)->Result<(C,String),E>, A:FnOnce(C,&String,&str)->Result<(),E>,
    requires
        read.requires((session,tag)),
        forall|next:C, sha:String| #[trigger] read.ensures((session,tag),Ok((next,sha)))
            ==> contains.requires((next,&sha,"main")),
    ensures
        (out matches Err(e) && read.ensures((session,tag),Err(e)))
        || exists|next:C, sha:String| #[trigger] read.ensures((session,tag),Ok((next,sha)))
            && match out {
                Ok(commit) => commit == sha && contains.ensures((next,&sha,"main"),Ok(())),
                Err(e) => contains.ensures((next,&sha,"main"),Err(e)),
            },
{
    let observation = read(session,tag);
    assert(read.ensures((session,tag),observation));
    let (next,sha) = observation?;
    assert(read.ensures((session,tag),Ok((next,sha))));
    contains(next,&sha,"main")?;
    Ok(sha)
}

pub(crate) enum ReleaseOutput {
    Ignore,
    Complete(String,String),
    Preview(String,String,Option<String>),
    Stable(String,String,String),
}

/// Workflow outputs are ordered. Only a preview can carry a landing receipt,
/// and only promotion to stable can carry the preview tag.
pub(crate) fn plan_fields(action:ReleaseOutput) -> (out:Vec<(&'static str,String)>)
    ensures out.len() > 0, out@[0].0@ == "mode"@,
        match action {
            ReleaseOutput::Ignore => out.len()==1 && out@[0].1@=="complete"@,
            ReleaseOutput::Complete(sha,tag) => out.len()==3 && out@[0].1@=="complete"@
                && out@[1] == ("sha",sha) && out@[2] == ("tag",tag),
            ReleaseOutput::Preview(sha,tag,receipt) => out.len()>=3 && out@[0].1@=="preview"@
                && out@[1] == ("sha",sha) && out@[2] == ("tag",tag)
                && match receipt {
                    None => out.len()==3,
                    Some(body) => out.len()==4 && out@[3] == ("landing",body),
                },
            ReleaseOutput::Stable(sha,tag,preview) => out.len()==4 && out@[0].1@=="stable"@
                && out@[1] == ("sha",sha) && out@[2] == ("tag",tag) && out@[3]==("preview",preview),
        },
{
    let mut out = Vec::new();
    let (mode,sha,tag,extra) = match action {
        ReleaseOutput::Ignore => {
            out.push(("mode","complete".to_string()));
            return out;
        },
        ReleaseOutput::Complete(s,t) => ("complete",s,t,None),
        ReleaseOutput::Preview(s,t,receipt) => ("preview",s,t,
            match receipt { Some(body) => Some(("landing",body)), None => None }),
        ReleaseOutput::Stable(s,t,p) => ("stable",s,t,Some(("preview",p))),
    };
    out.push(("mode",mode.to_string()));
    out.push(("sha",sha));
    out.push(("tag",tag));
    if let Some(pair) = extra { out.push(pair); }
    out
}

/// Both destinations consume the same ordered fields. Resolve the path only
/// after stdout succeeds, and stop at the first error, including a flush error.
pub(crate) fn emit_plan<'a, P, W, E, S, L, O, A, F>(
    fields: &'a [(&'static str, String)], stdout: S, locate: L, open: O, append: A, flush: F,
) -> (out: Result<(), E>)
    where S: FnOnce(&'a [(&'static str, String)]) -> Result<(), E>,
        L: FnOnce() -> Result<P, E>, O: FnOnce(&P) -> Result<W, E>,
        A: FnOnce(W, &'a [(&'static str, String)]) -> Result<W, E>,
        F: FnOnce(W, &P) -> Result<(), E>,
    requires
        stdout.requires((fields,)),
        stdout.ensures((fields,), Ok(())) ==> locate.requires(()),
        forall|path: P| stdout.ensures((fields,), Ok(())) && #[trigger] locate.ensures((), Ok(path))
            ==> open.requires((&path,)),
        forall|path: P, file: W| stdout.ensures((fields,), Ok(())) && locate.ensures((), Ok(path))
            && #[trigger] open.ensures((&path,), Ok(file)) ==> append.requires((file, fields)),
        forall|path: P, file: W, written: W| stdout.ensures((fields,), Ok(()))
            && locate.ensures((), Ok(path)) && #[trigger] open.ensures((&path,), Ok(file))
            && #[trigger] append.ensures((file, fields), Ok(written))
            ==> flush.requires((written, &path)),
    ensures
        (out matches Err(e) && stdout.ensures((fields,), Err(e)))
        || (stdout.ensures((fields,), Ok(())) && (
            (out matches Err(e) && locate.ensures((), Err(e)))
            || exists|path: P| #[trigger] locate.ensures((), Ok(path)) && (
                (out matches Err(e) && open.ensures((&path,), Err(e)))
                || exists|file: W| #[trigger] open.ensures((&path,), Ok(file)) && (
                    (out matches Err(e) && append.ensures((file, fields), Err(e)))
                    || exists|written: W| #[trigger] append.ensures((file, fields), Ok(written))
                        && flush.ensures((written, &path), out)
                )
            )
        )),
{
    let printed = stdout(fields);
    assert(stdout.ensures((fields,), printed));
    printed?;
    let location = locate();
    assert(locate.ensures((), location));
    let path = location?;
    assert(locate.ensures((), Ok(path)));
    let opened = open(&path);
    assert(open.ensures((&path,), opened));
    let file = opened?;
    assert(open.ensures((&path,), Ok(file)));
    let appended = append(file, fields);
    assert(append.ensures((file, fields), appended));
    let written = appended?;
    assert(append.ensures((file, fields), Ok(written)));
    flush(written, &path)
}

/// The release plan accepts only a direct commit with a 40-digit hexadecimal ID.
pub(crate) fn direct_commit(kind:Option<&str>, revision:&str) -> (ok:bool)
    ensures ok == (text_pair((kind,"commit")) && revision.spec_bytes().len() == 40
        && super::delivery::lower_hex(revision.spec_bytes())),
{
    text_fields(&[(kind,"commit")]) && super::component_pin::source_commit(revision.as_bytes())
}

/// Both release history and the two PR lookups need every page.
pub(crate) fn following_page(page:u64, rows:usize) -> (next:Result<Option<u64>,&'static str>)
    ensures next == if rows < 100 { Ok(None) } else if page == u64::MAX {
        Err("release page limit")
    } else { Ok(Some((page+1) as u64)) },
{
    if !super::template_publish::next_page(rows) { return Ok(None); }
    if page == u64::MAX { return Err("release page limit"); }
    Ok(Some(page+1))
}

/// A missing field is not a JSON null. Preserve row order, duplicates and
/// the last page when passing all four observations to the version judge.
pub(crate) fn release_history<T:Copy, F:Fn(usize)->[Option<T>;4]>(count:usize, read:F)
    -> (out:Result<Vec<[T;4]>,&'static str>)
    requires forall|i:usize| i < count ==> read.requires((i,)),
    ensures match out {
        Err(e) => e@ == "invalid release listing"@ && exists|i:usize, row:[Option<T>;4]|
            i < count && #[trigger] read.ensures((i,),row)
            && (row@[0] is None || row@[1] is None || row@[2] is None || row@[3] is None),
        Ok(rows) => rows.len() == count && forall|i:usize| i < count ==> {
            let r = #[trigger] rows@[i as int];
            read.ensures((i,), [Some(r@[0]), Some(r@[1]), Some(r@[2]), Some(r@[3])])
        },
    },
{
    let mut rows:Vec<[T;4]> = Vec::new();
    while rows.len() < count
        invariant rows.len() <= count,
            forall|i:usize| i < count ==> read.requires((i,)),
            forall|i:usize| i < rows.len() ==> {
                let r = #[trigger] rows@[i as int];
                read.ensures((i,), [Some(r@[0]), Some(r@[1]), Some(r@[2]), Some(r@[3])])
            },
        decreases count - rows.len(),
    {
        let i = rows.len();
        let row = read(i);
        assert(read.ensures((i,),row));
        let [Some(tag),Some(draft),Some(pre),Some(time)] = row else {
            return Err("invalid release listing");
        };
        assert(row == [Some(tag), Some(draft), Some(pre), Some(time)]);
        rows.push([tag,draft,pre,time]);
    }
    Ok(rows)
}

/// Skip unrelated serials without checking them. Within one serial the
/// earliest successful run in provider order supplies the preview.
pub(crate) fn first_preview<N:Fn(usize)->Option<u64>, C:Fn(usize)->bool>(
    count:usize, serial:u64, number:N, checked:C,
) -> (chosen:Option<usize>)
    requires
        forall|i:usize| i < count ==> number.requires((i,)),
        forall|i:usize| i < count ==> checked.requires((i,)),
    ensures
        chosen matches Some(i) ==> i < count && number.ensures((i,),Some(serial)) && checked.ensures((i,),true),
        forall|j:usize| j < count && (chosen is None || j < chosen.unwrap()) ==>
            (exists|n:Option<u64>| #[trigger] number.ensures((j,),n) && n != Some(serial)) || checked.ensures((j,),false),
{
    let mut i = 0usize;
    while i < count
        invariant i <= count,
            forall|j:usize| j < count ==> number.requires((j,)),
            forall|j:usize| j < count ==> checked.requires((j,)),
            forall|j:usize| j < i ==>
                (exists|n:Option<u64>| #[trigger] number.ensures((j,),n) && n != Some(serial)) || checked.ensures((j,),false),
        decreases count - i,
    {
        let n = number(i);
        assert(number.ensures((i,),n));
        if n == Some(serial) && checked(i) { return Some(i); }
        i += 1;
    }
    None
}

pub(crate) fn preview_attempt(id:Option<u64>, attempt:Option<u64>)
    -> (out:Result<(u64,u64),&'static str>)
    ensures out == match (id,attempt) {
        (None,_) => Err("invalid id"),
        (Some(_),None) => Err("invalid attempt"),
        (Some(i),Some(a)) => if i==0 || a==0 { Err("invalid preview attempt") } else { Ok((i,a)) },
    },
{
    let Some(i) = id else { return Err("invalid id"); };
    let Some(a) = attempt else { return Err("invalid attempt"); };
    if i == 0 || a == 0 { return Err("invalid preview attempt"); }
    Ok((i,a))
}

/// A covered candidate completes at the stable revision, including on a
/// dispatch replay. Compare stable...candidate, never the reverse.
pub(crate) fn completed_release<'a, E, F:FnOnce(&str,&str)->Result<bool,E>>(
    latest:Option<(&'a str,&'a str)>, candidate:&str, compare:F,
) -> (out:Result<Option<(&'a str,&'a str)>,E>)
    requires latest matches Some((_,commit)) ==> compare.requires((commit,candidate)),
    ensures match latest {
        None => out == Ok(None),
        Some((tag,commit)) => match out {
            Err(e) => compare.ensures((commit,candidate),Err(e)),
            Ok(None) => compare.ensures((commit,candidate),Ok(false)),
            Ok(Some(pair)) => pair == (tag,commit) && compare.ensures((commit,candidate),Ok(true)),
        }
    },
{
    let Some((tag,commit)) = latest else { return Ok(None); };
    if compare(commit,candidate)? { Ok(Some((tag,commit))) } else { Ok(None) }
}

pub enum LandingInvocation { Codeql, PullCheck, Invalid }

/// Original workflow ValueError locations. Other errors remain native diagnostics.
pub fn landing_rejection(message: &str) -> (line: usize)
    ensures
        line == (
            if message@ == "unexpected CodeQL run or attempt"@ { 29usize } else
            if message@ == "expected a successful CodeQL run on this repository's dev branch"@ { 43usize } else
            if message@ == "ambiguous landed dependency pull request"@ { 59usize } else
            if message@ == "pull request does not identify this merge"@ { 84usize } else
            if message@ == "Git merge parents do not bind the dependency pull request head"@ { 99usize } else
            if message@ == "expected the successful dependency PR check for this repository"@ { 123usize } else
            if message@ == "expected one Dependabot PR at the checked head"@ { 132usize } else
            if message@ == "dependency PR identity changed after its check"@ { 136usize } else
            if message@ == "the checked PR has not merged"@ { 142usize } else
            if message@ == "checked PR has no authorized native auto-merge; inspect and rerun this check"@ { 147usize } else
            if message@ == "protected merge returned no merge commit"@ { 151usize } else
            if message@ == "protected merge did not land the checked head; inspect and rerun this check"@ { 160usize } else
            if message@ == "protected merge and PR record disagree"@ { 163usize } else
            if message@ == "expected a CodeQL run ID and attempt"@ { 176usize } else
            if message@ == "unsupported landing event"@ { 180usize } else
            if message@ == "recovery requires a landed dependency merge by GitHub Actions"@ { 183usize } else
            { 0usize }),
{
    if message == "unexpected CodeQL run or attempt" { return 29; }
    if message == "expected a successful CodeQL run on this repository's dev branch" { return 43; }
    if message == "ambiguous landed dependency pull request" { return 59; }
    if message == "pull request does not identify this merge" { return 84; }
    if message == "Git merge parents do not bind the dependency pull request head" { return 99; }
    if message == "expected the successful dependency PR check for this repository" { return 123; }
    if message == "expected one Dependabot PR at the checked head" { return 132; }
    if message == "dependency PR identity changed after its check" { return 136; }
    if message == "the checked PR has not merged" { return 142; }
    if message == "checked PR has no authorized native auto-merge; inspect and rerun this check" { return 147; }
    if message == "protected merge returned no merge commit" { return 151; }
    if message == "protected merge did not land the checked head; inspect and rerun this check" { return 160; }
    if message == "protected merge and PR record disagree" { return 163; }
    if message == "expected a CodeQL run ID and attempt" { return 176; }
    if message == "unsupported landing event" { return 180; }
    if message == "recovery requires a landed dependency merge by GitHub Actions" { return 183; }
    0
}

/// The installed Python command only accepts an empty argument list or
/// --pr-check followed by the path on a workflow_run event.
pub fn landing_invocation(count: usize, first: &str, event: &str) -> (mode: LandingInvocation)
    ensures
        (mode == LandingInvocation::Codeql) == (count == 0),
        (mode == LandingInvocation::PullCheck) == (count == 2 && first@ == "--pr-check"@
            && event@ == "workflow_run"@),
        (mode == LandingInvocation::Invalid) == (count != 0 && !(count == 2
            && first@ == "--pr-check"@ && event@ == "workflow_run"@)),
{
    if count == 0 { LandingInvocation::Codeql }
    else if count == 2 && first == "--pr-check" && event == "workflow_run" {
        LandingInvocation::PullCheck
    } else { LandingInvocation::Invalid }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LandingEvent<'a> { Pull(&'a str), Codeql, Recovery }

/// A PR workflow is exclusive. Only a manual CodeQL event may read a locator.
pub(crate) fn landing_event<'a>(workflow: Option<&'a str>, name: &str)
    -> (out: Result<LandingEvent<'a>, &'static str>)
    ensures out == match workflow {
        Some(path) => if name@ == "workflow_run"@ { Ok(LandingEvent::Pull(path)) }
            else { Err("expected a workflow_run for --pr-check WORKFLOW_PATH") },
        None => if name@ == "workflow_run"@ { Ok(LandingEvent::Codeql) }
            else if name@ == "workflow_dispatch"@ { Ok(LandingEvent::Recovery) }
            else { Err("unsupported landing event") },
    },
{
    if let Some(path) = workflow {
        if name != "workflow_run" { return Err("expected a workflow_run for --pr-check WORKFLOW_PATH"); }
        return Ok(LandingEvent::Pull(path));
    }
    if name == "workflow_run" { return Ok(LandingEvent::Codeql); }
    if name == "workflow_dispatch" { return Ok(LandingEvent::Recovery); }
    Err("unsupported landing event")
}

pub(crate) type LandingReceipt = [(&'static str, u64); 2];

pub(crate) open spec fn receipt_fields(pull: bool, id: u64, attempt: u64) -> LandingReceipt {
    if pull { [("pr_check_run", id), ("pr_check_attempt", attempt)] }
    else { [("codeql_run", id), ("codeql_attempt", attempt)] }
}

/// A miss has no receipt. When selected, validate the run before the attempt.
pub(crate) fn event_result<T>(source: LandingEvent, selected: Option<T>,
    id: Option<u64>, attempt: Option<u64>) -> (out: Result<Option<(T, LandingReceipt)>, &'static str>)
    ensures out == match selected {
        None => if source is Recovery { Err("recovery requires a landed dependency merge by GitHub Actions") }
            else { Ok(None) },
        Some(value) => match (id, attempt) {
            (None, _) => Err("invalid id"),
            (Some(_), None) => Err("invalid run_attempt"),
            (Some(run), Some(number)) => Ok(Some((value, receipt_fields(source is Pull, run, number)))),
        },
    },
{
    let Some(value) = selected else {
        if matches!(source, LandingEvent::Recovery) {
            return Err("recovery requires a landed dependency merge by GitHub Actions");
        }
        return Ok(None);
    };
    let (run, number) = run_locator(id, attempt)?;
    Ok(Some((value, landing_receipt(matches!(source, LandingEvent::Pull(_)), run, number))))
}

/// Check the ID before the attempt, both for a listed run and for its readback.
pub(crate) fn run_locator(id: Option<u64>, attempt: Option<u64>)
    -> (out: Result<(u64, u64), &'static str>)
    ensures out == match (id, attempt) {
        (None, _) => Err("invalid id"),
        (Some(_), None) => Err("invalid run_attempt"),
        (Some(run), Some(number)) => Ok((run, number)),
    },
{
    let Some(run) = id else { return Err("invalid id"); };
    let Some(number) = attempt else { return Err("invalid run_attempt"); };
    Ok((run, number))
}

/// Both the event selector and the release planner record the upstream run, not the wrapper.
pub(crate) fn landing_receipt(pull: bool, id: u64, attempt: u64)
    -> (fields: LandingReceipt)
    ensures fields == receipt_fields(pull, id, attempt),
{
    if pull { [("pr_check_run", id), ("pr_check_attempt", attempt)] }
    else { [("codeql_run", id), ("codeql_attempt", attempt)] }
}

pub enum Recovery { Identify, Existing, Dispatch }

pub(crate) open spec fn query_digit(n:u8) -> char {
    (if n < 10 { (48 + n) as u8 } else { (55 + n) as u8 }) as char
}

fn upper_digit(n:u8) -> (digit:char)
    requires n < 16,
    ensures digit == query_digit(n),
{
    if n < 10 { (b'0' + n) as char } else { (b'A' + (n - 10)) as char }
}

pub(crate) open spec fn query_part(b:u8) -> Seq<char> {
    if super::delivery::name_byte(b) || b == 126 { seq![b as char] }
    else if b == 32 { seq!['+'] }
    else { seq!['%',query_digit(b / 16),query_digit(b % 16)] }
}

pub(crate) open spec fn query_text(input:Seq<u8>) -> Seq<char>
    decreases input.len(),
{
    if input.len() == 0 { Seq::empty() }
    else { query_text(input.drop_last()) + query_part(input.last()) }
}

/// Encode each UTF-8 byte of the history filter. Only spaces become '+'.
pub(crate) fn query_value(bytes:&[u8]) -> (out:String)
    ensures out@ == query_text(bytes@),
{
    let mut output = String::new();
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), output@ == query_text(bytes@.take(i as int)),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if (b'0' <= b && b <= b'9') || (b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z')
            || b == b'-' || b == b'_' || b == b'.' || b == b'~' {
            output.push(b as char);
        } else if b == b' ' {
            output.push('+');
        } else {
            output.push('%');
            output.push(upper_digit(b / 16));
            output.push(upper_digit(b % 16));
        }
        assert(bytes@.take(i+1).drop_last() =~= bytes@.take(i as int));
        assert(output@ =~= query_text(bytes@.take(i+1)));
        i += 1;
    }
    assert(bytes@.take(i as int) =~= bytes@);
    output
}

pub fn recovery_mode(workflow: bool, previous: usize) -> (mode: Recovery)
    ensures
        (mode == Recovery::Identify) == !workflow,
        (mode == Recovery::Existing) == (workflow && previous > 0),
        (mode == Recovery::Dispatch) == (workflow && previous == 0),
{
    if !workflow { Recovery::Identify }
    else if previous > 0 { Recovery::Existing }
    else { Recovery::Dispatch }
}

pub fn recovery_source(codeql: bool, same_sha: bool, success: bool) -> (accept: bool)
    ensures accept == (codeql && same_sha && success),
{ codeql && same_sha && success }

pub(crate) fn recovery_row(path: Option<&str>, commit: Option<&str>, conclusion: Option<&str>,
    revision: &str) -> (ok: bool)
    ensures ok == (text_pair((path, "dynamic/github-code-scanning/codeql"))
        && text_pair((commit, revision)) && text_pair((conclusion, "success"))),
{
    recovery_source(text_fields(&[(path, "dynamic/github-code-scanning/codeql")]),
        text_fields(&[(commit, revision)]), text_fields(&[(conclusion, "success")]))
}

pub(crate) open spec fn recovery_count(matches: Seq<bool>) -> nat
    decreases matches.len(),
{
    if matches.len() == 0 { 0 }
    else { recovery_count(matches.drop_last()) + if matches.last() { 1nat } else { 0nat } }
}

/// The diagnostic needs the exact count even after the second match.
/// Keep the observations only in the proof, not in a second runtime vector.
pub(crate) fn unique_recovery<F: Fn(usize) -> bool>(len: usize, eligible: F)
    -> (out: Result<usize, usize>)
    requires forall|i:usize| i < len ==> eligible.requires((i,)),
    ensures match out {
        Ok(k) => k < len && eligible.ensures((k,), true)
            && forall|i:usize| i < len && i != k ==> eligible.ensures((i,), false),
        Err(n) => n != 1 && exists|flags:Seq<bool>| flags.len() == len
            && #[trigger] recovery_count(flags) == n
            && forall|j:usize| j < len ==> eligible.ensures((j,), #[trigger] flags[j as int]),
    },
{
    let mut count = 0usize;
    let mut selected = 0usize;
    let mut i = 0usize;
    let ghost mut flags = Seq::<bool>::empty();
    while i < len
        invariant
            count <= i <= len,
            flags.len() == i, recovery_count(flags) == count,
            forall|j:usize| j < len ==> eligible.requires((j,)),
            forall|j:usize| j < i ==> eligible.ensures((j,), #[trigger] flags[j as int]),
            count == 1 ==> selected < i && eligible.ensures((selected,), true),
            forall|j:usize| j < i && (count == 0 || (count == 1 && j != selected))
                ==> #[trigger] eligible.ensures((j,), false),
        decreases len - i,
    {
        let hit = eligible(i);
        assert(eligible.ensures((i,), hit));
        if hit {
            selected = i;
            count += 1;
        }
        proof {
            let next = flags.push(hit);
            assert(next.drop_last() =~= flags);
            assert(recovery_count(next) == count);
            flags = next;
        }
        i += 1;
    }
    if count == 1 { Ok(selected) } else { Err(count) }
}

pub(crate) fn recovery_merge(merged: Option<bool>, revision: &[u8]) -> (valid: bool)
    ensures valid == (merged == Some(true) && revision.len() == 40
        && super::delivery::lower_hex(revision@)),
{
    merged == Some(true) && super::component_pin::source_commit(revision)
}

/// Bind the independently selected landing to both parts of the original request.
pub(crate) fn recovery_target(number: Option<u64>, commit: Option<&str>, pr: u64, revision: &str)
    -> (out: Result<(), &'static str>)
    ensures out == (if number == Some(pr) && text_pair((commit, revision)) { Ok(()) }
        else { Err("selected landing differs from the requested PR") }),
{
    if number == Some(pr) && text_fields(&[(commit, revision)]) { Ok(()) }
    else { Err("selected landing differs from the requested PR") }
}

pub fn recovery_run(title: bool, dispatch: bool, automatic: bool) -> (reuse: bool)
    ensures reuse == (title && (dispatch || automatic)),
{ title && (dispatch || automatic) }

pub(crate) open spec fn history_match(row: (Option<&str>, Option<&str>), title: &str) -> bool {
    text_pair((row.0, title)) && (text_pair((row.1, "workflow_dispatch"))
        || text_pair((row.1, "workflow_run")))
}

pub(crate) open spec fn history_prefix(rows: Seq<(Option<&str>, Option<&str>)>, title: &str)
    -> Seq<usize>
    decreases rows.len(),
{
    if rows.len() == 0 { Seq::empty() }
    else {
        let earlier = history_prefix(rows.drop_last(), title);
        if history_match(rows.last(), title) { earlier.push((rows.len() - 1) as usize) }
        else { earlier }
    }
}

/// Read just the two JSON fields needed for selection. Keep the complete
/// observation sequence only in the proof, including repeated rows.
pub(crate) fn recovery_history<'a, F>(len: usize, title: &str, read: F) -> (out: Vec<usize>)
    where F: Fn(usize) -> (Option<&'a str>, Option<&'a str>),
    requires forall|i:usize| i < len ==> read.requires((i,)),
    ensures
        forall|j:int| 0 <= j < out.len() ==> #[trigger] out@[j] < len,
        exists|rows:Seq<(Option<&'a str>, Option<&'a str>)>| rows.len() == len
            && out@ == #[trigger] history_prefix(rows, title)
            && forall|i:usize| i < len ==> read.ensures((i,), #[trigger] rows[i as int]),
{
    let mut out = Vec::new();
    let ghost mut rows = Seq::empty();
    let mut i = 0usize;
    while i < len
        invariant
            i <= len, rows.len() == i, out@ == history_prefix(rows, title),
            forall|j:int| 0 <= j < out.len() ==> #[trigger] out@[j] < i,
            forall|j:usize| j < len ==> read.requires((j,)),
            forall|j:usize| j < i ==> read.ensures((j,), #[trigger] rows[j as int]),
        decreases len - i,
    {
        let row = read(i);
        assert(read.ensures((i,), row));
        if recovery_run(
            text_fields(&[(row.0, title)]),
            text_fields(&[(row.1, "workflow_dispatch")]),
            text_fields(&[(row.1, "workflow_run")]),
        ) { out.push(i); }
        proof {
            let next = rows.push(row);
            assert(next.drop_last() =~= rows);
            assert(out@ == history_prefix(next, title));
            rows = next;
        }
        i += 1;
    }
    out
}

/// A dispatch consumes a successful, flushed notice. Each callback is
/// single-use, and only the first failing step supplies the error.
pub(crate) fn dispatch_recovery<C, T, E, W, F, D>(writer: C, write: W, flush: F, send: D)
    -> (out: Result<T, E>)
    where W: FnOnce(C) -> Result<C, E>, F: FnOnce(C) -> Result<(), E>,
        D: FnOnce() -> Result<T, E>,
    requires
        write.requires((writer,)),
        forall|next:C| write.ensures((writer,), Ok(next)) ==> #[trigger] flush.requires((next,)),
        forall|next:C| write.ensures((writer,), Ok(next)) && #[trigger] flush.ensures((next,), Ok(()))
            ==> send.requires(()),
    ensures
        (out matches Err(e) && write.ensures((writer,), Err(e)))
        || exists|next:C| #[trigger] write.ensures((writer,), Ok(next)) && (
            (out matches Err(e) && flush.ensures((next,), Err(e)))
            || (flush.ensures((next,), Ok(())) && send.ensures((), out))),
{
    let written = write(writer);
    assert(write.ensures((writer,), written));
    let next = written?;
    assert(write.ensures((writer,), Ok(next)));
    let flushed = flush(next);
    assert(flush.ensures((next,), flushed));
    flushed?;
    send()
}

pub fn recovery_complete(observed: usize, total: u64) -> (complete: bool)
    ensures complete == (observed as int >= total as int),
{ (observed as u128) >= (total as u128) }

/// The command may return a JSON error body. Only successful bytes can
/// reach the endpoint's decoder, which owns its original diagnostic.
pub(crate) fn decode_reply<T,V,E,F,D>(reply:Result<(i32,T),E>, failed:F, decode:D)
    -> (out:Result<V,E>)
    where F:FnOnce(i32)->E, D:FnOnce(T)->Result<V,E>,
    requires match reply {
        Err(_) => true,
        Ok((code,body)) => if code == 0 { decode.requires((body,)) } else { failed.requires((code,)) },
    },
    ensures match reply {
        Err(e) => out == Err(e),
        Ok((code,body)) => if code == 0 { decode.ensures((body,),out) }
            else { out matches Err(e) && failed.ensures((code,),e) },
    },
{
    let body = command_output(reply, failed)?;
    decode(body)
}

#[derive(Clone, Copy)]
pub(crate) enum PageSource { LandingJobs, BuildJobs, PreviewRuns, Recovery(Option<u64>) }

/// Only recovery asks for a lower bound. Its missing count takes
/// precedence even when the top-level response is not an array.
pub(crate) fn page_rules(source: PageSource)
    -> (rules: Result<(&'static str, &'static str, u64), &'static str>)
    ensures rules == match source {
        PageSource::LandingJobs => Ok(("jobs","invalid response page",0u64)),
        PageSource::BuildJobs => Ok(("jobs","missing jobs",0u64)),
        PageSource::PreviewRuns => Ok(("workflow_runs","invalid response page",0u64)),
        PageSource::Recovery(Some(n)) => Ok(("workflow_runs","invalid response page",n)),
        PageSource::Recovery(None) => Err("invalid total_count"),
    },
{
    let invalid = "invalid response page";
    match source {
        PageSource::LandingJobs => Ok(("jobs",invalid,0)),
        PageSource::BuildJobs => Ok(("jobs","missing jobs",0)),
        PageSource::PreviewRuns => Ok(("workflow_runs",invalid,0)),
        PageSource::Recovery(count) => Ok(("workflow_runs",invalid,count.ok_or("invalid total_count")?)),
    }
}

pub(crate) open spec fn page_key(source:PageSource) -> &'static str {
    if source is LandingJobs || source is BuildJobs { "jobs" } else { "workflow_runs" }
}

#[verifier::prophetic]
pub(crate) open spec fn projected_pages<P,T,F>(input:Seq<P>, key:&'static str,
    read:F, groups:Seq<Vec<T>>) -> bool
    where F:Fn(P,&'static str)->Option<Vec<T>>,
{
    groups.len() <= input.len() && forall|i:int| 0 <= i < groups.len() ==>
        read.ensures((input[i],key),Some(#[trigger] groups[i]))
}

#[verifier::prophetic]
pub(crate) open spec fn readable_pages<P,T,F>(input:Seq<P>, key:&'static str, read:F) -> bool
    where F:Fn(P,&'static str)->Option<Vec<T>>,
{
    forall|prefix:Seq<Vec<T>>| #[trigger] projected_pages(input,key,read,prefix)
        && prefix.len() < input.len() ==> read.requires((input[prefix.len() as int],key))
}

/// Slurped pages are complete only after every page has supplied its
/// array. An empty page is valid and cannot hide later rows or failures.
pub(crate) fn workflow_rows<P,T,F>(pages:Option<Vec<P>>, source:PageSource, read:F)
    -> (out:Result<Vec<T>, &'static str>)
    where F:Fn(P,&'static str)->Option<Vec<T>>,
    requires match (source, pages) {
        (PageSource::Recovery(None), _) | (_, None) => true,
        (_, Some(input)) => readable_pages(input@,
            page_key(source), read),
    },
    ensures match (source, pages) {
        (PageSource::Recovery(None), _) => out == Err("invalid total_count"),
        (_, None) => out == Err("invalid paginated response"),
        (_, Some(input)) => {
            let key = page_key(source);
            let bad = if source is BuildJobs { "missing jobs" } else { "invalid response page" };
            exists|groups:Seq<Vec<T>>| #[trigger] projected_pages(input@,key,read,groups)
                && if groups.len() < input.len() {
                    out == Err(bad) && read.ensures((input@[groups.len() as int],key),None)
                } else {
                    let rows = super::roadmap::client::page_rows(groups);
                    if source matches PageSource::Recovery(Some(n)) && rows.len() < n {
                        out == Err("GitHub returned an incomplete run list")
                    } else { out matches Ok(v) && v@ == rows }
                }
        },
    },
{
    let (key, bad, minimum) = page_rules(source)?;
    let input = pages.ok_or("invalid paginated response")?;
    let count = input.len();
    let mut iter = input.into_iter();
    let mut groups = Vec::new();
    loop
        invariant_except_break
            groups.len() + iter.remaining().len() == input.len(),
            projected_pages(input@,key,read,groups@),
            iter.remaining() == input@.skip(groups.len() as int),
            readable_pages(input@,key,read),
        ensures
            projected_pages(input@,key,read,groups@),
            groups.len() < input.len() ==> read.ensures((input@[groups.len() as int],key),None),
        decreases iter.remaining().len(),
    {
        let ghost before = iter.remaining();
        let Some(page) = iter.next() else { break; };
        let ghost prior = groups@;
        assert(page == input@[prior.len() as int]);
        let item = read(page,key);
        assert(read.ensures((page,key),item));
        let Some(rows) = item else { break; };
        groups.push(rows);
        assert forall|j:int| 0 <= j < groups.len() implies
            read.ensures((input@[j],key),Some(#[trigger] groups@[j])) by {
            if j < prior.len() { assert(read.ensures((input@[j],key),Some(prior[j]))); }
        }
        assert(before.drop_first() =~= input@.skip(groups.len() as int));
    }
    if groups.len() != count { return Err(bad); }
    let rows = super::roadmap::client::flatten_pages(groups);
    if !recovery_complete(rows.len(), minimum) {
        return Err("GitHub returned an incomplete run list");
    }
    Ok(rows)
}

pub fn checkout_allowed(valid: bool, ancestor: bool, first_parent: bool) -> (allowed: bool)
    ensures allowed == (valid && ancestor && first_parent),
{ valid && ancestor && first_parent }

/// The caller supplies one whitespace-trimmed workflow line and the exact
/// "uses: owner/repository@" marker. Never match a list item or inline comment.
pub fn action_pin_line(line:&[u8], marker:&[u8]) -> (valid:bool)
    ensures valid == (
        line.len() == marker.len() + 40 &&
        (forall|i:int| 0 <= i < marker.len() ==> line@[i] == marker@[i]) &&
        super::delivery::lower_hex(line@.subrange(marker.len() as int,line.len() as int))),
{
    if line.len() < marker.len() || line.len()-marker.len()!=40 {return false;}
    let mut i=0;
    while i < marker.len()
        invariant i<=marker.len(), marker.len()+40==line.len(),
            forall|j:int| 0<=j<i ==> line@[j]==marker@[j],
        decreases marker.len()-i,
    {
        if line[i]!=marker[i] {return false;}
        i+=1;
    }
    let suffix=vstd::slice::slice_subrange(line,marker.len(),line.len());
    super::component_pin::source_commit(suffix)
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum PinDecision { Skip, Reject, Emit }

pub fn changed_action(same:bool,count:usize) -> (choice:PinDecision)
    ensures
        (choice is Skip)==(same || count==0),
        (choice is Reject)==(!same && count>1),
        (choice is Emit)==(!same && count==1),
{
    if same || count==0 {PinDecision::Skip}
    else if count==1 {PinDecision::Emit}
    else {PinDecision::Reject}
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum LandingStep { Tip, Ancestor, Parent, Export, Detach, Head, FirstParent, Update, Redirect, Old, New }

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum LandingMode { Prepare, Bind, Pin, Head }

pub open spec fn landing_order(mode: LandingMode, export: bool) -> Seq<LandingStep> {
    use self::LandingStep::*;
    match mode {
        LandingMode::Prepare => if export { seq![Tip, Ancestor, Parent, Export, Detach] }
            else { seq![Tip, Ancestor, Parent, Detach] },
        LandingMode::Bind => seq![Head, FirstParent, Update, Redirect],
        LandingMode::Pin => seq![Head, FirstParent, Old, New],
        LandingMode::Head => seq![Head],
    }
}

pub fn landing_steps(mode:LandingMode, export:bool)->(steps:Vec<LandingStep>)
    ensures
        steps@ == landing_order(mode, export), steps.len() > 0,
        mode is Prepare ==> (
            steps.len()==(if export {5int} else {4int}) &&
            steps[0] is Tip && steps[1] is Ancestor && steps[2] is Parent &&
            (export ==> steps[3] is Export) &&
            steps@.last() is Detach),
        !(mode is Prepare) ==> steps[0] is Head,
        mode is Bind ==> (steps.len()==4 && steps[1] is FirstParent &&
            steps[2] is Update && steps[3] is Redirect),
        mode is Pin ==> (steps.len()==4 && steps[1] is FirstParent &&
            steps[2] is Old && steps[3] is New),
        mode is Head ==> steps.len()==1,
{
    use self::LandingStep::*;
    let mut steps=Vec::new();
    match mode {
        LandingMode::Prepare=>{
            steps.push(Tip);
            steps.push(Ancestor);
            steps.push(Parent);
            if export {steps.push(Export);}
            steps.push(Detach);
        }
        LandingMode::Bind=>{steps.push(Head);steps.push(FirstParent);steps.push(Update);steps.push(Redirect);}
        LandingMode::Pin=>{steps.push(Head);steps.push(FirstParent);steps.push(Old);steps.push(New);}
        LandingMode::Head=>{steps.push(Head);}
    }
    assert(steps@ =~= landing_order(mode, export));
    steps
}

/// The reader returns the captured stdout for comparisons. An execution
/// error is distinct from a command that returned a nonzero exit code.
pub trait LandingReader<E> {
    spec fn history(&self) -> Seq<(LandingStep, Result<(i32, Vec<u8>), E>)>;
    fn read(&mut self, step: LandingStep) -> (response: Result<(i32, Vec<u8>), E>)
        ensures final(self).history() == old(self).history().push((step, response));
}

pub open spec fn landing_status(step: LandingStep, exit: i32, value: Seq<u8>,
    candidate: Seq<u8>, base: Seq<u8>) -> i32 {
    match step {
        LandingStep::Head => if value == candidate { 0i32 } else { 1i32 },
        LandingStep::Parent | LandingStep::FirstParent => if value == base { 0i32 } else { 1i32 },
        _ => exit,
    }
}

/// As in test "$(git rev-parse ...)", the comparison supplies the status.
pub fn landing_exit(step: LandingStep, exit: i32, value: &[u8], candidate: &[u8], base: &[u8])
    -> (code: i32)
    ensures code == landing_status(step, exit, value@, candidate@, base@),
{
    let expected = match step {
        LandingStep::Head => candidate,
        LandingStep::Parent | LandingStep::FirstParent => base,
        _ => return exit,
    };
    if value.len() == expected.len() && matches_at(value, 0, expected) {
        assert(value@ =~= expected@);
        0
    } else {
        1
    }
}

pub open spec fn landing_result<E>(entry: (LandingStep, Result<(i32, Vec<u8>), E>),
    candidate: Seq<u8>, base: Seq<u8>) -> Result<i32, E> {
    match entry.1 {
        Err(e) => Err(e),
        Ok((exit, value)) => Ok(landing_status(entry.0, exit, value@, candidate, base)),
    }
}

pub open spec fn can_start(mode: LandingMode, candidate: Seq<u8>, base: Seq<u8>) -> bool {
    !(mode is Prepare) || (candidate.len() == 40 && super::delivery::lower_hex(candidate)
        && base.len() == 40 && super::delivery::lower_hex(base))
}

/// Each successful observation authorizes only the next command. On failure
/// the history ends at the command that supplied the returned status or error.
pub fn run_landing<E, R: LandingReader<E>>(mode: LandingMode, export: bool,
    candidate: &[u8], base: &[u8], reader: &mut R) -> (result: Result<i32, E>)
    ensures ({
        let start = old(reader).history().len() as int;
        let h = final(reader).history();
        let order = landing_order(mode, export);
        if !can_start(mode, candidate@, base@) {
            h == old(reader).history() && result == Ok::<i32,E>(1)
        } else {
            &&& start < h.len() <= start + order.len()
            &&& h.take(start) == old(reader).history()
            &&& forall|j:int| start <= j < h.len() ==> (#[trigger] h[j]).0 == order[j-start]
            &&& forall|j:int| start <= j < h.len()-1 ==>
                landing_result(#[trigger] h[j], candidate@, base@) == Ok::<i32,E>(0)
            &&& result == landing_result(h.last(), candidate@, base@)
            &&& result == Ok::<i32,E>(0) ==> h.len() == start + order.len()
        }
    }),
{
    if matches!(mode, LandingMode::Prepare) &&
        (!super::component_pin::source_commit(candidate) || !super::component_pin::source_commit(base)) {
        return Ok(1);
    }
    let steps = landing_steps(mode, export);
    let ghost start = reader.history().len() as int;
    let mut i = 0usize;
    loop
        invariant
            start == old(reader).history().len(),
            can_start(mode, candidate@, base@),
            steps@ == landing_order(mode, export),
            i < steps.len(),
            reader.history().len() == start + i,
            reader.history().take(start) == old(reader).history(),
            forall|j:int| start <= j < reader.history().len() ==>
                (#[trigger] reader.history()[j]).0 == steps@[j-start],
            forall|j:int| start <= j < reader.history().len() ==>
                landing_result(#[trigger] reader.history()[j], candidate@, base@) == Ok::<i32,E>(0),
        decreases steps.len()-i,
    {
        let ghost before = reader.history();
        let step = steps[i];
        let reply = reader.read(step);
        assert(reader.history().take(start) =~= before.take(start));
        let status = match reply {
            Err(error) => return Err(error),
            Ok((exit, value)) => landing_exit(step, exit, &value, candidate, base),
        };
        i += 1;
        if status != 0 || i == steps.len() {
            return Ok(status);
        }
    }
}


pub fn empty_landing_message(codeql_only: bool) -> (message: &'static str)
    ensures message@ == if codeql_only {
        "No Actions-merged dependency pull request at this CodeQL commit"@
    } else {
        "No Actions-merged dependency pull request for this event"@
    },
{
    if codeql_only { "No Actions-merged dependency pull request at this CodeQL commit" }
    else { "No Actions-merged dependency pull request for this event" }
}

fn component(text: &str) -> (ok: bool)
    ensures ok == (text.spec_bytes().len() > 0 && text.spec_bytes()[0] != 45
        && text.spec_bytes()[0] != 46 && text.spec_bytes()[0] != 95
        && forall|i:int| 0 <= i < text.spec_bytes().len() ==>
            super::delivery::name_byte(#[trigger] text.spec_bytes()[i])),
{
    let b = text.as_bytes();
    super::delivery::job_id(b) && b[0] != 45 && b[0] != 46 && b[0] != 95
}

pub fn captured(bytes: &[u8]) -> (out: &[u8])
    ensures
        out.len() <= bytes.len(), out@ == bytes@.take(out.len() as int),
        out.len() > 0 ==> out@[out.len() - 1] != 10,
        forall|i:int| out.len() <= i < bytes.len() ==> #[trigger] bytes@[i] == 10,
{
    let mut n = bytes.len();
    while n > 0 && bytes[n - 1] == 10
        invariant n <= bytes.len(), forall|i:int| n <= i < bytes.len() ==> #[trigger] bytes@[i] == 10,
        decreases n,
    { n -= 1; }
    &bytes[..n]
}

#[derive(PartialEq, Eq)]
pub enum Trigger { Main, Dev, Dispatch, Invalid }

pub fn trigger(value: Option<&str>) -> (t: Trigger)
    ensures
        (t is Main) == (value.is_some() && value.unwrap()@ == "main"@),
        (t is Dev) == (value.is_some() && value.unwrap()@ == "dev"@),
        (t is Dispatch) == (value.is_some() && value.unwrap()@ == "dispatch"@),
{
    let Some(route) = value else { return Trigger::Invalid; };
    if super::same_text(route, "main") { Trigger::Main }
    else if super::same_text(route, "dev") { Trigger::Dev }
    else if super::same_text(route, "dispatch") { Trigger::Dispatch }
    else { Trigger::Invalid }
}

pub fn needs_landing(template: bool, dev: bool, dispatch: bool, workflow: bool) -> (needed: bool)
    ensures needed == (template && dev && (dispatch || workflow)),
{ template && dev && (dispatch || workflow) }

pub fn recognized_workflow(configured: bool, pr_landings: bool, dependency: bool) -> (ok: bool)
    ensures ok == (configured || (pr_landings && dependency)),
{ configured || pr_landings && dependency }

pub fn landing_workflow(copier: bool, enabled: bool, selected_workflow: bool, repositories: bool,
                        completed: bool, success: bool) -> (valid: bool)
    ensures valid == (copier && enabled && selected_workflow && repositories && completed && success),
{ copier && enabled && selected_workflow && repositories && completed && success }

pub fn merge_allowed(open: bool, draft: bool, fork: bool, actions_enabled: bool, merge_method: bool) -> (allowed: bool)
    ensures allowed == (open && !draft && !fork && actions_enabled && merge_method),
{ open && !draft && !fork && actions_enabled && merge_method }

/// A conflicting protected merge may have been performed concurrently.
pub fn competing_merge(status: u16) -> (reread: bool)
    ensures reread == (status == 405 || status == 409),
{ status == 405 || status == 409 }

pub fn actions_merged(merger: bool, automatic: bool) -> (accepted: bool)
    ensures accepted == (merger && automatic),
{ merger && automatic }

/// The ordinary PR check is a separate source from the dynamic CodeQL run.
pub(crate) fn checked_pr_source(repositories: bool, fields: &[Option<&str>; 5],
    workflow: &str, branch: &[u8], revision: &[u8]) -> (ok: bool)
    ensures ok == (repositories && text_pair((fields@[0], "pull_request"))
        && text_pair((fields@[1], workflow)) && text_pair((fields@[2], "completed"))
        && text_pair((fields@[3], "success")) && text_pair((fields@[4], "dependabot[bot]"))
        && super::workflow_identity::segment(branch@, 0, "dependabot/".spec_bytes())
        && revision.len() == 40 && super::delivery::lower_hex(revision@)),
{
    let pairs = [(fields[0], "pull_request"), (fields[1], workflow), (fields[2], "completed"),
        (fields[3], "success"), (fields[4], "dependabot[bot]")];
    let valid = text_fields(&pairs);
    proof {
        if !valid {
            let i = choose|i:int| 0 <= i < pairs.len() && !text_pair(pairs@[i]);
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
    }
    repositories && valid && matches_at(branch, 0, "dependabot/".as_bytes())
        && super::component_pin::source_commit(revision)
}

/// Apply the same identity to association rows, details and post-merge readback.
pub(crate) fn checked_pr_identity(fields: &[Option<&str>; 6],
    repo: &str, branch: &str, revision: &str) -> (ok: bool)
    ensures ok == (text_pair((fields@[0], "dependabot[bot]")) && text_pair((fields@[1], "dev"))
        && text_pair((fields@[2], repo)) && text_pair((fields@[3], repo))
        && text_pair((fields@[4], branch)) && text_pair((fields@[5], revision))),
{
    let pairs = [(fields[0], "dependabot[bot]"), (fields[1], "dev"), (fields[2], repo),
        (fields[3], repo), (fields[4], branch), (fields[5], revision)];
    let valid = text_fields(&pairs);
    proof {
        if !valid {
            let i = choose|i:int| 0 <= i < pairs.len() && !text_pair(pairs@[i]);
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
        }
    }
    valid
}

/// Check uniqueness only after decoding all matching numbers in response order.
pub(crate) fn checked_pr_number(numbers: &[u64]) -> (out: Result<u64, &'static str>)
    ensures out == (if numbers.len() == 1 { Ok(numbers@[0]) }
        else { Err("expected one Dependabot PR at the checked head") }),
{
    if numbers.len() != 1 { return Err("expected one Dependabot PR at the checked head"); }
    Ok(numbers[0])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckedPr { Ignore, Read, Merge }

pub(crate) open spec fn merge_word(bytes: Seq<u8>) -> bool {
    bytes.len() == 5 && (bytes[0] == b'm' || bytes[0] == b'M')
        && (bytes[1] == b'e' || bytes[1] == b'E') && (bytes[2] == b'r' || bytes[2] == b'R')
        && (bytes[3] == b'g' || bytes[3] == b'G') && (bytes[4] == b'e' || bytes[4] == b'E')
}

/// Preserve the selector's ASCII case-insensitive comparison with "merge".
pub(crate) fn merge_method(method: Option<&str>) -> (ok: bool)
    ensures ok == (method is Some && merge_word(method.unwrap().spec_bytes())),
{
    let Some(method) = method else { return false; };
    let bytes = method.as_bytes();
    bytes.len() == 5 && matches!(bytes[0], b'm' | b'M') && matches!(bytes[1], b'e' | b'E')
        && matches!(bytes[2], b'r' | b'R') && matches!(bytes[3], b'g' | b'G')
        && matches!(bytes[4], b'e' | b'E')
}

/// The planner may lack permission to write, and the default API has no writer.
pub(crate) fn merge_permission<T>(grant: Option<T>) -> (out: Result<T, &'static str>)
    ensures out == match grant {
        Some(value) => Ok(value),
        None => Err("the checked PR has not merged"),
    },
{
    match grant {
        Some(value) => Ok(value),
        None => Err("the checked PR has not merged"),
    }
}

/// Closed PRs are ignored even for the read-only planner. A merged PR never needs a write.
pub(crate) fn checked_pr_action(number: Option<u64>, expected: u64, identity: bool,
    merged: Option<bool>, state: Option<&str>, may_merge: bool, draft: Option<bool>,
    fork: Option<bool>, enabled: Option<&str>, method: Option<&str>) -> (out: Result<CheckedPr, &'static str>)
    ensures out == (if number != Some(expected) || !identity {
        Err("dependency PR identity changed after its check")
    } else if merged == Some(true) { Ok(CheckedPr::Read) }
    else if text_pair((state, "closed")) { Ok(CheckedPr::Ignore) }
    else if !may_merge { Err("the checked PR has not merged") }
    else if text_pair((state, "open")) && draft != Some(true) && fork != Some(true)
        && text_pair((enabled, "github-actions[bot]")) && method is Some
        && merge_word(method.unwrap().spec_bytes()) { Ok(CheckedPr::Merge) }
    else { Err("checked PR has no authorized native auto-merge; inspect and rerun this check") }),
{
    if number != Some(expected) || !identity {
        return Err("dependency PR identity changed after its check");
    }
    if merged == Some(true) { return Ok(CheckedPr::Read); }
    if text_fields(&[(state, "closed")]) { return Ok(CheckedPr::Ignore); }
    let action = merge_permission(if may_merge { Some(CheckedPr::Merge) } else { None })?;
    if merge_allowed(text_fields(&[(state, "open")]), draft == Some(true), fork == Some(true),
        text_fields(&[(enabled, "github-actions[bot]")]), merge_method(method)) {
        Ok(action)
    } else {
        Err("checked PR has no authorized native auto-merge; inspect and rerun this check")
    }
}

/// A conflict may provide no SHA, but it never excuses a stale head or unmerged PR.
pub(crate) fn checked_pr_readback(number: Option<u64>, expected: u64, merged: Option<bool>,
    identity: bool, response: Option<&str>, observed: Option<&str>) -> (out: Result<(), &'static str>)
    ensures out == (if number != Some(expected) || merged != Some(true) || !identity {
        Err("protected merge did not land the checked head; inspect and rerun this check")
    } else if response is Some && !text_pair((observed, response.unwrap())) {
        Err("protected merge and PR record disagree")
    } else { Ok(()) }),
{
    if number != Some(expected) || merged != Some(true) || !identity {
        return Err("protected merge did not land the checked head; inspect and rerun this check");
    }
    if let Some(sha) = response {
        if !text_fields(&[(observed, sha)]) { return Err("protected merge and PR record disagree"); }
    }
    Ok(())
}

/// CodeQL is a dynamic run. The normal release workflow accepts different events.
pub(crate) fn codeql_source(repositories: bool, fields: &[Option<&str>; 5], revision: &[u8]) -> (ok: bool)
    ensures ok == (repositories
        && text_pair((fields@[0], "dynamic/github-code-scanning/codeql"))
        && text_pair((fields@[1], "dynamic")) && text_pair((fields@[2], "dev"))
        && text_pair((fields@[3], "completed")) && text_pair((fields@[4], "success"))
        && revision.len() == 40 && super::delivery::lower_hex(revision@)),
{
    let pairs = [(fields[0], "dynamic/github-code-scanning/codeql"),
        (fields[1], "dynamic"), (fields[2], "dev"), (fields[3], "completed"),
        (fields[4], "success")];
    let valid = text_fields(&pairs);
    proof {
        if !valid {
            let i = choose|i:int| 0 <= i < pairs.len() && !text_pair(pairs@[i]);
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
    }
    repositories && valid && super::component_pin::source_commit(revision)
}

/// The associated row and the subsequently fetched PR must describe the same landing.
pub(crate) fn dependency_landing(fields: &[Option<&str>; 5], repo: &str, revision: &str) -> (ok: bool)
    ensures ok == (text_pair((fields@[0], revision)) && text_pair((fields@[1], repo))
        && text_pair((fields@[2], "dev")) && text_pair((fields@[3], "dependabot[bot]"))
        && fields@[4] is Some && fields@[4].unwrap()@ != ""@),
{
    let pairs = [(fields[0], revision), (fields[1], repo),
        (fields[2], "dev"), (fields[3], "dependabot[bot]")];
    let valid = text_fields(&pairs);
    proof {
        if !valid {
            let i = choose|i:int| 0 <= i < pairs.len() && !text_pair(pairs@[i]);
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
    }
    valid && match fields[4] { Some(time) => !super::same_text(time, ""), None => false }
}

/// Stop at the second match, before decoding a PR number or requesting its details.
pub(crate) fn unique_landing<F: Fn(usize) -> bool>(len: usize, eligible: F)
    -> (out: Result<Option<usize>, &'static str>)
    requires forall|i: usize| i < len ==> eligible.requires((i,)),
    ensures match out {
        Ok(None) => forall|i:usize| i < len ==> eligible.ensures((i,), false),
        Ok(Some(k)) => k < len && eligible.ensures((k,), true)
            && forall|i:usize| i < len && i != k ==> eligible.ensures((i,), false),
        Err(e) => e@ == "ambiguous landed dependency pull request"@
            && exists|a:usize,b:usize| a < b < len && eligible.ensures((a,), true) && eligible.ensures((b,), true),
    },
{
    let mut found = None;
    let mut i = 0usize;
    while i < len
        invariant
            i <= len,
            found is Some ==> found.unwrap() < i && eligible.ensures((found.unwrap(),), true),
            forall|j: usize| j < len ==> eligible.requires((j,)),
            forall|j: usize| j < i && found != Some(j) ==> #[trigger] eligible.ensures((j,), false),
        decreases len - i,
    {
        let selected = eligible(i);
        assert(eligible.ensures((i,), selected));
        if selected {
            if let Some(first) = found {
                assert(eligible.ensures((first,), true));
                assert(eligible.ensures((i,), true));
                return Err("ambiguous landed dependency pull request");
            }
            found = Some(i);
        }
        i += 1;
    }
    assert(i == len);
    Ok(found)
}

/// A stale detail is an error, while a merge without both Actions identities is ignored.
pub(crate) fn merge_detail(number: Option<u64>, expected: u64, merged: Option<bool>,
    landing: bool, merger: Option<&str>, enabled: Option<&str>) -> (out: Result<bool, &'static str>)
    ensures out == (if number == Some(expected) && merged == Some(true) && landing {
        Ok(text_pair((merger, "github-actions[bot]")) && text_pair((enabled, "github-actions[bot]")))
    } else { Err("pull request does not identify this merge") }),
{
    if number != Some(expected) || merged != Some(true) || !landing {
        return Err("pull request does not identify this merge");
    }
    Ok(actions_merged(text_fields(&[(merger, "github-actions[bot]")]),
        text_fields(&[(enabled, "github-actions[bot]")])))
}

pub(crate) fn requested_attempt<'a>(id: Option<u64>, attempt: Option<u64>, run: u64,
    requested: u64, mismatch: &'a str) -> (out: Result<(), &'a str>)
    ensures out == (if id == Some(run) && attempt == Some(requested) { Ok(()) } else { Err(mismatch) }),
{
    let fields = [(id, run), (attempt, requested)];
    if super::delivery::number_fields(&fields) {
        Ok(())
    } else {
        proof {
            let i = choose|i:int| 0 <= i < fields.len() && fields@[i].0 != Some(fields@[i].1);
            assert(i == 0 || i == 1);
        }
        Err(mismatch)
    }
}

/// Read one attempt and return the same response only when both observed keys match.
pub(crate) fn read_checked_attempt<'a, T, F>(
    repo: &'a str, run: u64, attempt: u64, mismatch: &str, read: F,
) -> (out: Result<T, String>)
    where F: FnOnce(&'a str, u64, u64) -> Result<(T, Option<u64>, Option<u64>), String>,
    requires read.requires((repo, run, attempt)),
    ensures
        (out matches Err(e) && read.ensures((repo, run, attempt), Err(e)))
        || exists|row: (T, Option<u64>, Option<u64>)|
            #[trigger] read.ensures((repo, run, attempt), Ok(row)) &&
            if row.1 == Some(run) && row.2 == Some(attempt) { out == Ok(row.0) }
            else { out matches Err(e) && e@ == mismatch@ },
{
    let response = read(repo, run, attempt);
    assert(read.ensures((repo, run, attempt), response));
    let (value, id, number) = response?;
    match requested_attempt(id, number, run, attempt, mismatch) {
        Ok(()) => Ok(value),
        Err(error) => Err(error.to_string()),
    }
}

pub fn merge_parent_matches(same_commit: bool, two_parents: bool, valid_ids: bool, same_repo: bool, head: bool) -> (valid: bool)
    ensures valid == (same_commit && two_parents && valid_ids && same_repo && head),
{ same_commit && two_parents && valid_ids && same_repo && head }

/// Return the two parents in Git order only after binding the PR head to parent two.
pub(crate) fn bound_parents<'a>(ids: &[&'a str], commit: Option<&str>, revision: &str,
    head_repo: Option<&str>, repo: &str, head: Option<&str>) -> (out: Result<(&'a str, &'a str), &'static str>)
    ensures
        out.is_ok() == (ids.len() == 2 && text_pair((commit,revision)) && text_pair((head_repo,repo))
            && text_pair((head,ids@[1])) && ids@[0].spec_bytes().len() == 40 && ids@[1].spec_bytes().len() == 40
            && super::delivery::lower_hex(ids@[0].spec_bytes()) && super::delivery::lower_hex(ids@[1].spec_bytes())),
        out.is_ok() ==> out.unwrap() == (ids@[0],ids@[1]),
        out.is_err() ==> out.unwrap_err()@ == "Git merge parents do not bind the dependency pull request head"@,
{
    let error = "Git merge parents do not bind the dependency pull request head";
    let two = ids.len() == 2;
    if !two { return Err(error); }
    let valid = super::component_pin::source_commit(ids[0].as_bytes())
        && super::component_pin::source_commit(ids[1].as_bytes());
    if !merge_parent_matches(text_fields(&[(commit,revision)]), two, valid,
        text_fields(&[(head_repo,repo)]), text_fields(&[(head,ids[1])])) {
        return Err(error);
    }
    Ok((ids[0],ids[1]))
}

/// The publisher supplies a fixed failure. Only the planner renders the
/// command, and only after a nonzero child status.
pub(crate) fn config_message<F>(fixed: Option<&str>, command: F) -> (out: String)
    where F: FnOnce() -> String,
    requires fixed is None ==> command.requires(()),
    ensures match fixed {
        Some(text) => out@ == text@,
        None => command.ensures((), out),
    },
{
    match fixed { Some(text) => text.to_string(), None => command() }
}

/// Each input is the observed non-object type. A missing workflow_run
/// is allowed; JSON null is a present value of type NoneType.
pub(crate) fn event_mappings<F>(event: Option<&'static str>, run: F)
    -> (out: Result<(), (&'static str, &'static str)>)
    where F: FnOnce() -> Option<&'static str>,
    requires event is None ==> run.requires(()),
    ensures match event {
        Some(kind) => out == Err((kind, "route.repository_get")),
        None => match out {
            Ok(()) => out == Ok(()) && run.ensures((), None),
            Err((kind, frame)) => frame == "route.branch_get" && run.ensures((), Some(kind)),
        },
    },
{
    if let Some(kind) = event { return Err((kind, "route.repository_get")); }
    if let Some(kind) = run() { return Err((kind, "route.branch_get")); }
    Ok(())
}

/// Plan and publication both require a fixed commit. Preserve transport
/// failures and decode only a successful response, never its error body.
pub(crate) fn read_fixed_config<'a,T,V,E,I,R,F,D>(
    revision:&'a str, invalid:I, read:R, failed:F, decode:D,
) -> (out:Result<V,E>)
    where I:FnOnce(&'static str)->E, R:FnOnce(&'a str)->Result<(i32,T),E>,
        F:FnOnce(i32,T)->E, D:FnOnce(T)->Result<V,E>,
    requires
        if revision.spec_bytes().len() == 40 && super::delivery::lower_hex(revision.spec_bytes()) {
            read.requires((revision,)) &&
            forall|r:(i32,T)| #[trigger] read.ensures((revision,),Ok(r)) ==>
                if r.0 == 0 { decode.requires((r.1,)) } else { failed.requires((r.0,r.1)) }
        } else { invalid.requires(("release config requires a commit SHA",)) },
    ensures
        if revision.spec_bytes().len() == 40 && super::delivery::lower_hex(revision.spec_bytes()) {
            (out matches Err(e) && read.ensures((revision,),Err(e)))
            || exists|r:(i32,T)| #[trigger] read.ensures((revision,),Ok(r)) && (
                if r.0 == 0 { decode.ensures((r.1,),out) }
                else { out matches Err(e) && failed.ensures((r.0,r.1),e) })
        } else { out matches Err(e) && invalid.ensures(("release config requires a commit SHA",),e) },
{
    if !super::component_pin::source_commit(revision.as_bytes()) {
        return Err(invalid("release config requires a commit SHA"));
    }
    let response = read(revision)?;
    if response.0 != 0 { return Err(failed(response.0,response.1)); }
    decode(response.1)
}

/// Absence is distinct from a present but malformed list. Preserve the
/// original order of source, product, binary and list errors.
pub(crate) fn release_entries<'a,T>(
    revision:&str, kind:Option<&str>, binary:Option<&'a str>, declared:Option<Option<&'a [T]>>
) -> (out:Result<Option<(&'a str,&'a [T])>,&'static str>)
    ensures out == match declared {
        None => Ok(None),
        Some(rows) => if revision.spec_bytes().len() != 40 || !super::delivery::lower_hex(revision.spec_bytes()) {
            Err("release files require a commit SHA")
        } else if !super::delivery::text_pair((kind,"binary")) {
            Err("release_files requires a binary plan")
        } else {
            match (binary,rows) {
                (None,_) => Err("missing binary"),
                (Some(_),None) => Err("release_files must be a list of repository paths"),
                (Some(b),Some(r)) => Ok(Some((b,r))),
            }
        },
    },
{
    let Some(rows) = declared else { return Ok(None); };
    if !super::component_pin::source_commit(revision.as_bytes()) {
        return Err("release files require a commit SHA");
    }
    if !text_fields(&[(kind,"binary")]) { return Err("release_files requires a binary plan"); }
    let Some(bin) = binary else { return Err("missing binary"); };
    let Some(items) = rows else { return Err("release_files must be a list of repository paths"); };
    Ok(Some((bin,items)))
}

/// The shared relative-path check has already rejected traversal. A
/// repository path additionally needs nonempty, non-dot ASCII segments.
pub(crate) open spec fn release_byte(p:Seq<u8>, i:int) -> bool {
    if p[i] == 47 {
        i > 0 && i+1 < p.len() && p[i-1] != 47
    } else {
        super::delivery::name_byte(p[i])
        && !(p[i] == 46 && (i == 0 || p[i-1] == 47) && (i+1 == p.len() || p[i+1] == 47))
    }
}

pub(crate) open spec fn asset_path(p:Seq<u8>) -> bool {
    p.len() > 0 && forall|i:int| 0 <= i < p.len() ==> release_byte(p,i)
}

pub(crate) fn release_path(p:&[u8]) -> (ok:bool)
    ensures ok == asset_path(p@),
{
    if p.is_empty() { return false; }
    for i in 0..p.len()
        invariant p.len() > 0, forall|j:int| 0 <= j < i ==> release_byte(p@,j),
    {
        let b = p[i];
        if b == 47 {
            if i == 0 || i+1 == p.len() || p[i-1] == 47 {
                assert(!release_byte(p@,i as int));
                return false;
            }
        } else {
            if !(65 <= b && b <= 90 || 97 <= b && b <= 122 || 48 <= b && b <= 57
                || b == 45 || b == 46 || b == 95) {
                assert(!release_byte(p@,i as int));
                return false;
            }
            if b == 46 && (i == 0 || p[i-1] == 47) && (i+1 == p.len() || p[i+1] == 47) {
                assert(!release_byte(p@,i as int));
                return false;
            }
        }
    }
    true
}

pub(crate) open spec fn available_name(name:&str, reserved:[&str;2], used:bool) -> bool {
    name.spec_bytes().len() > 0 && name.spec_bytes()[0] != 46
    && name@ != "SHA256SUMS"@ && name@ != reserved[0]@ && name@ != reserved[1]@ && !used
}

/// Only admitted rows may read bytes. The API reads the whole repository
/// path while the local file and the expected asset use its basename.
pub(crate) fn read_release_file<'a,T,G,F>(
    revision:&'a str, path:&'a str, name:&'a str, reserved:[&str;2], used:bool, read:G, failed:F,
) -> (out:Result<(&'a str,T),String>)
    where G:FnOnce(&'a str,&'a str)->Result<(i32,T),String>, F:FnOnce(&'a str,&'a str)->String,
    requires asset_path(path.spec_bytes()) && available_name(name,reserved,used) ==> (
        read.requires((path,revision)) && forall|r:(i32,T)| #[trigger] read.ensures((path,revision),Ok(r))
            && r.0 != 0 ==> failed.requires((path,revision))
    ),
    ensures if !asset_path(path.spec_bytes()) {
        out matches Err(e) && e@ == "invalid release file path"@
    } else if !available_name(name,reserved,used) {
        out matches Err(e) && e@ == "invalid or duplicate release asset name"@
    } else {
        (out matches Err(e) && read.ensures((path,revision),Err(e))) ||
        exists|r:(i32,T)| #[trigger] read.ensures((path,revision),Ok(r)) &&
            if r.0 == 0 { out == Ok((name,r.1)) }
            else { out matches Err(e) && failed.ensures((path,revision),e) }
    },
{
    if !release_path(path.as_bytes()) {
        return Err("invalid release file path".to_string());
    }
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes[0] == 46 || name == "SHA256SUMS"
        || name == reserved[0] || name == reserved[1] || used {
        return Err("invalid or duplicate release asset name".to_string());
    }
    let reply = read(path,revision)?;
    if reply.0 != 0 { return Err(failed(path,revision)); }
    Ok((name,reply.1))
}

pub(crate) enum PlanStart<T> { Ignore, Continue(Option<T>) }

/// Preserve lazy input checks. A main event cannot fall through to
/// configuration loading, and only a dispatch consumes preview inputs.
pub(crate) fn start_plan<T, E, P>(route: &Trigger, preview: P)
    -> (out: Result<PlanStart<T>, E>)
    where P: FnOnce() -> Result<T, E>,
    requires *route is Dispatch ==> preview.requires(()),
    ensures match *route {
        Trigger::Main => out == Ok(PlanStart::Ignore),
        Trigger::Dispatch => match out {
            Err(e) => preview.ensures((), Err(e)),
            Ok(PlanStart::Continue(Some(tag))) => preview.ensures((), Ok(tag)),
            _ => false,
        },
        _ => out == Ok(PlanStart::Continue(None)),
    },
{
    match route {
        Trigger::Main => Ok(PlanStart::Ignore),
        Trigger::Dispatch => Ok(PlanStart::Continue(Some(preview()?))),
        _ => Ok(PlanStart::Continue(None)),
    }
}

/// Prefer the landing receipt over the wrapper revision. When there is
/// no receipt, a dispatch uses the workflow revision, not a run field.
pub(crate) fn fixed_source<'a, E, R>(
    landing: Option<&'a str>, route: &Trigger, workflow: &'a str, read: R,
) -> (out: Result<&'a str, E>)
    where R: FnOnce() -> Result<&'a str, E>,
    requires landing is None && !(*route is Dispatch) ==> read.requires(()),
    ensures match landing {
        Some(selected) => out == Ok(selected),
        None => if *route is Dispatch { out == Ok(workflow) } else { read.ensures((), out) },
    },
{
    if let Some(selected) = landing { return Ok(selected); }
    if matches!(route, Trigger::Dispatch) { return Ok(workflow); }
    read()
}

/// A covered development commit still needs an accepted run. On a
/// miss, only configured landing sources may continue to the tag check.
pub(crate) fn dev_replay<C, T, J, F>(
    session: C, landing: bool, copier: bool, enabled: bool, run: J, complete: F,
) -> (out: Result<Option<T>, String>)
    where J: FnOnce(C) -> Result<C, String>, F: FnOnce(C) -> Result<Option<T>, String>,
    requires
        (!landing || copier) ==> run.requires((session,)),
        forall|next:C| (!landing || copier) && run.ensures((session,), Ok(next))
            ==> #[trigger] complete.requires((next,)),
    ensures
        landing && !copier ==> (out matches Err(e) && e@ == "unconfigured landing release"@),
        (!landing || copier) ==> (out matches Err(e) && run.ensures((session,), Err(e)))
            || exists|next:C| #[trigger] run.ensures((session,), Ok(next)) && (
                (out matches Err(e) && complete.ensures((next,), Err(e)))
                || (out matches Ok(Some(done)) && complete.ensures((next,), Ok(Some(done))))
                || (complete.ensures((next,), Ok(None)) &&
                    if landing && !enabled { (out matches Err(e) && e@ == "source did not configure landing releases"@) } else { out == Ok(None) })),
{
    if landing && !copier { return Err("unconfigured landing release".to_string()); }
    let checked = run(session);
    assert(run.ensures((session,), checked));
    let next = checked?;
    assert(run.ensures((session,), Ok(next)));
    let prior = complete(next);
    assert(complete.ensures((next,), prior));
    if let Some(done) = prior? { return Ok(Some(done)); }
    if landing && !enabled { return Err("source did not configure landing releases".to_string()); }
    Ok(None)
}

/// On replay the selected preview must already be in main. A new
/// promotion instead has to fast-forward main to the selected commit.
pub(crate) fn validate_promotion<'a, P, T, E, R, V>(
    complete: Option<P>, selected: &'a str, series: &'a str, version: &'a str,
    compare: R, verify: V,
) -> (out: Result<Option<P>, E>)
    where
        R: FnOnce(&'a str, &'a str) -> Result<T, E>,
        V: FnOnce(T, &'a str) -> Result<(), E>,
    requires
        complete is Some ==> compare.requires((selected, "main")),
        complete is None ==> compare.requires(("main", selected)),
        forall|v:T| complete is Some && compare.ensures((selected, "main"), Ok(v))
            ==> #[trigger] verify.requires((v, series)),
        forall|v:T| complete is None && compare.ensures(("main", selected), Ok(v))
            ==> #[trigger] verify.requires((v, version)),
    ensures
        out is Ok ==> out == Ok(complete),
        complete is Some ==> (out matches Err(e) && compare.ensures((selected, "main"), Err(e)))
            || exists|v:T| #[trigger] compare.ensures((selected, "main"), Ok(v))
                && match out {
                    Err(e) => verify.ensures((v, series), Err(e)),
                    Ok(_) => verify.ensures((v, series), Ok(())),
                },
        complete is None ==> (out matches Err(e) && compare.ensures(("main", selected), Err(e)))
            || exists|v:T| #[trigger] compare.ensures(("main", selected), Ok(v))
                && match out {
                    Err(e) => verify.ensures((v, version), Err(e)),
                    Ok(_) => verify.ensures((v, version), Ok(())),
                },
{
    let (base, head, expected) = if complete.is_some() {
        (selected, "main", series)
    } else {
        ("main", selected, version)
    };
    let observation = compare(base, head);
    assert(compare.ensures((base, head), observation));
    let main = observation?;
    assert(compare.ensures((base, head), Ok(main)));
    let checked = verify(main, expected);
    assert(verify.ensures((main, expected), checked));
    checked?;
    Ok(complete)
}
/// The PR workflow must opt in before its locator is read. CodeQL
/// locators are parsed before the event check to keep the first error.
pub(crate) fn landing_locator<L>(
    pull: bool, enabled: bool, automatic: bool, manual: bool, parse: L,
) -> (out: Result<(u64, u64), String>)
    where L: FnOnce(&'static str) -> Result<(u64, u64), String>,
    requires
        pull && enabled && automatic ==> parse.requires(("PR check ",)),
        !pull ==> parse.requires(("CodeQL ",)),
    ensures
        pull && !(enabled && automatic) ==> (out matches Err(e)
            && e@ == "PR check landing is not enabled for this workflow"@),
        pull && enabled && automatic ==> parse.ensures(("PR check ",), out),
        !pull && (automatic || manual) ==> parse.ensures(("CodeQL ",), out),
        !pull && !automatic && !manual ==> (out matches Err(e) && (
            parse.ensures(("CodeQL ",), Err(e)) || (e@ == "invalid landing event or CodeQL locator"@
                && exists|p:(u64,u64)| #[trigger] parse.ensures(("CodeQL ",), Ok(p))))),
{
    if pull {
        super::require(enabled && automatic, "PR check landing is not enabled for this workflow")?;
        return parse("PR check ");
    }
    let pair = parse("CodeQL ");
    assert(parse.ensures(("CodeQL ",), pair));
    let ids = pair?;
    assert(parse.ensures(("CodeQL ",), Ok(ids)));
    super::require(automatic || manual, "invalid landing event or CodeQL locator")?;
    Ok(ids)
}


/// The wrapper is never allowed to merge a PR while reconstructing its origin.
/// Absence is only an error for an explicit recovery request.
pub(crate) fn landing_origin<C, R, S, P, A, B>(
    session: C, run: R, pull: bool, automatic: bool, checked: A, codeql: B,
) -> (out: Result<Option<(S, Option<(R, P)>)>, String>)
    where
        A: FnOnce(C, &R, bool) -> Result<Option<(S, P)>, String>,
        B: FnOnce(C, &R) -> Result<Option<S>, String>,
    requires
        pull ==> checked.requires((session, &run, false)),
        !pull ==> codeql.requires((session, &run)),
    ensures
        pull ==> match out {
            Ok(Some((s, Some((r, p))))) => r == run && checked.ensures((session, &run, false), Ok(Some((s, p)))),
            Ok(Some((_, None))) => false,
            Ok(None) => checked.ensures((session, &run, false), Ok(None)),
            Err(e) => checked.ensures((session, &run, false), Err(e)),
        },
        !pull ==> match out {
            Ok(Some((s, None))) => codeql.ensures((session, &run), Ok(Some(s))),
            Ok(Some((_, Some(_)))) => false,
            Ok(None) => automatic && codeql.ensures((session, &run), Ok(None)),
            Err(e) => codeql.ensures((session, &run), Err(e))
                || (!automatic && codeql.ensures((session, &run), Ok(None))
                    && e@ == "recovery requires an eligible dependency merge"@),
        },
{
    if pull {
        let result = checked(session, &run, false);
        assert(checked.ensures((session, &run, false), result));
        let Some((selected, pr)) = result? else { return Ok(None); };
        return Ok(Some((selected, Some((run, pr)))));
    }
    let result = codeql(session, &run);
    assert(codeql.ensures((session, &run), result));
    let Some(selected) = result? else {
        super::require(automatic, "recovery requires an eligible dependency merge")?;
        return Ok(None);
    };
    Ok(Some((selected, None)))
}

/// Always request jobs for the wrapper attempt. For PR sources, re-read
/// the selected merge after the jobs, before sending evidence to the judge.
pub(crate) fn landing_records<C, S, X, J, M, E, A, B>(
    session: C, wrapper: (u64, u64), selected: &S, extra: Option<X>, jobs: A, commit: B,
) -> (out: Result<(J, Option<(X, M)>), E>)
    where
        A: FnOnce(C, u64, u64) -> Result<(C, J), E>,
        B: FnOnce(C, &S) -> Result<M, E>,
    requires
        jobs.requires((session, wrapper.0, wrapper.1)),
        forall|next:C, j:J| extra is Some && #[trigger] jobs.ensures((session, wrapper.0, wrapper.1), Ok((next, j)))
            ==> commit.requires((next, selected)),
    ensures
        (out matches Err(e) && jobs.ensures((session, wrapper.0, wrapper.1), Err(e)))
        || exists|next:C, j:J| #[trigger] jobs.ensures((session, wrapper.0, wrapper.1), Ok((next, j)))
            && match extra {
                None => out == Ok((j, None)),
                Some(x) => match out {
                    Err(e) => commit.ensures((next, selected), Err(e)),
                    Ok((rows, Some((detail, m)))) => rows == j && detail == x && commit.ensures((next, selected), Ok(m)),
                    _ => false,
                },
            },
{
    let read = jobs(session, wrapper.0, wrapper.1);
    assert(jobs.ensures((session, wrapper.0, wrapper.1), read));
    let (next, rows) = read?;
    assert(jobs.ensures((session, wrapper.0, wrapper.1), Ok((next, rows))));
    let Some(detail) = extra else { return Ok((rows, None)); };
    let found = commit(next, selected);
    assert(commit.ensures((next, selected), found));
    Ok((rows, Some((detail, found?))))
}
/// GitHub order matters here. The final release judge receives the entire
/// inventory (including duplicates), but the first matching row supplies a pin.
pub(crate) type PreviewRow<'a> = (Option<&'a str>, Option<&'a str>);

pub(crate) open spec fn selected_pin<'a>(rows:Seq<PreviewRow<'a>>, name:Seq<char>,
    result:Result<&'a str,String>) -> bool {
    (exists|i:int| 0 <= i < rows.len() && (#[trigger] rows[i].0 matches Some(n) && n@ == name)
        && (forall|j:int| 0 <= j < i ==> !(#[trigger] rows[j].0 matches Some(s) && s@ == name))
        && match rows[i].1 {
            None => result matches Err(e) && e@ == "missing digest"@,
            Some(pin) => result == Ok(pin),
        })
    || ((forall|i:int| 0 <= i < rows.len() ==> !(#[trigger] rows[i].0 matches Some(n) && n@ == name))
        && (result matches Err(e) && e@ == "missing preview asset "@ + name))
}

pub(crate) fn preview_pin<'a>(rows:&[PreviewRow<'a>], name:&str) -> (out:Result<&'a str,String>)
    ensures selected_pin(rows@,name@,out),
{
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j:int| 0 <= j < i ==> !(#[trigger] rows@[j].0 matches Some(s) && s@ == name@),
        decreases rows.len()-i,
    {
        if text_fields(&[(rows[i].0,name)]) {
            let result = match rows[i].1 {
                Some(pin) => Ok(pin),
                None => Err("missing digest".to_string()),
            };
            assert(selected_pin(rows@,name@,result));
            return result;
        }
        i+=1;
    }
    let mut message="missing preview asset ".to_string();
    message.push_str(name);
    Err(message)
}

pub(crate) type PreviewPins<'a,T> = ([(String,&'a str);2],T,(&'static str,Option<&'static str>));

/// The two observed pins precede any fixed-file reads. Only the plan
/// leaves the manifest unpinned. Publication checks its downloaded bytes.
pub(crate) fn public_preview<'a,T,F>(published:Option<&str>, binary:bool,
    assets:Option<&[PreviewRow<'a>]>, tool:Option<&str>, files:F)
    -> (out:Result<Option<PreviewPins<'a,T>>,String>)
    where F:FnOnce()->Result<T,String>,
    requires
        forall|a:&str,b:&str| published is Some && published.unwrap()@ != ""@ && binary
            && assets is Some && tool is Some
            && #[trigger] selected_pin(assets.unwrap()@,tool.unwrap()@ + "-macos-aarch64"@,Ok(a))
            && #[trigger] selected_pin(assets.unwrap()@,tool.unwrap()@ + "-linux-x86_64"@,Ok(b))
            ==> files.requires(()),
    ensures
        if published is None || published.unwrap()@ == ""@ {
            out matches Err(e) && e@ == "preview has not been published"@
        } else if !binary { out == Ok(None) }
        else if assets is None { out matches Err(e) && e@ == "missing preview assets"@ }
        else if tool is None { out matches Err(e) && e@ == "missing binary"@ }
        else {
            let rows = assets.unwrap()@;
            let mac = tool.unwrap()@ + "-macos-aarch64"@;
            let linux = tool.unwrap()@ + "-linux-x86_64"@;
            (out matches Err(e) && selected_pin(rows,mac,Err(e))) ||
            (exists|a:&str| #[trigger] selected_pin(rows,mac,Ok(a)) && (
                (out matches Err(e) && selected_pin(rows,linux,Err(e))) ||
                (exists|b:&str| #[trigger] selected_pin(rows,linux,Ok(b)) && (
                    (out matches Err(e) && files.ensures((),Err(e))) ||
                    (out matches Ok(Some((pins,extra,sum))) && files.ensures((),Ok(extra))
                        && pins[0].0@ == mac && pins[0].1 == a
                        && pins[1].0@ == linux && pins[1].1 == b
                        && sum == ("SHA256SUMS",None))
                ))
            ))
        },
{
    if published.is_none() || super::same_text(published.unwrap(),"") {
        return Err("preview has not been published".to_string());
    }
    if !binary { return Ok(None); }
    let Some(rows) = assets else { return Err("missing preview assets".to_string()); };
    let Some(bin) = tool else { return Err("missing binary".to_string()); };
    let [mac,linux] = super::template_publish::binary_names(bin);
    let a = preview_pin(rows,mac.as_str())?;
    let b = preview_pin(rows,linux.as_str())?;
    let extra = files()?;
    Ok(Some(([(mac,a),(linux,b)],extra,("SHA256SUMS",None))))
}

}

#[cfg(not(verus_keep_ghost))]
impl<E, F: FnMut(LandingStep) -> Result<(i32, Vec<u8>), E>> LandingReader<E> for F {
    // verus-boundary 0e3d5aace40f096a2599442009dd83b37ca1fbf8fea0ab329ecea1d9d1fcf3ad Forward one Git step to the command adapter and return its observation.
    fn read(&mut self, step: LandingStep) -> Result<(i32, Vec<u8>), E> {
        self(step)
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod host {
    use super::super::component_cli::host::{Failure, env, read_json};
    use crate::publication::Commands;
    use crate::verified_recipe::{component_pin, delivery};
    use crate::{codec, template_run};
    use serde_json::{Value, json};
    use std::fs::{self, OpenOptions};
    use std::io::{BufWriter, Write};
    use std::path::Path;

    // verus-boundary 1a72af948cb0c0483b07f4972552e5fc59aff83f5c68ca48d4dccccd64a59a85 Decode the typed event fields and preserve the source error location.
    fn field<'a>(doc: &'a Value, key: &str) -> Result<&'a str, String> {
        doc[key].as_str().ok_or_else(|| format!("missing {key}"))
    }
    // verus-boundary 238c6c9f0fd71f80b298467b5087233f51083256487f9c8f8e52202051c9a928 Decode the typed event fields and preserve the source error location.
    fn integer(doc: &Value, key: &str) -> Result<u64, String> {
        doc[key].as_u64().ok_or_else(|| format!("invalid {key}"))
    }
    use super::super::require as check;
    // verus-boundary 06839885f133234985ecdec33032c30d73be7de3837981195ed17e662c54179a Serialize the judge request and decode its promotion or workflow response.
    fn promotion(data: Value) -> Result<Value, String> {
        template_run::promotion(data.to_string().as_bytes())
    }
    // verus-boundary 135f53367be7e5d54f161dcc4a1212ad877c7db6e4c9003efc14d75b3b3a4531 Serialize the judge request and decode its promotion or workflow response.
    fn run_request(
        run: &Value,
        repo: &str,
        branch: &str,
        workflow: &str,
        sha: &str,
        evidence: Option<&Value>,
    ) -> Value {
        let mut doc =
            json!({"run":run, "repository":repo, "branch":branch, "workflow":workflow, "sha":sha});
        if let Some(evidence) = evidence {
            doc["landing"] = evidence.clone();
        }
        doc
    }

    // verus-boundary 7ee3c5949594f389239945533abb707fcf3970f66b73cb85b200579cba1dd566 Serialize the judge request and decode its promotion or workflow response.
    fn checked_run(
        run: &Value,
        repo: &str,
        branch: &str,
        workflow: &str,
        sha: &str,
        evidence: Option<&Value>,
    ) -> Result<(), String> {
        let doc = run_request(run, repo, branch, workflow, sha, evidence);
        template_run::check(doc.to_string().as_bytes())
    }

    /// The same release-judge calls serve the workflow and a host-supplied mock.
    pub trait PlanJudge {
        fn promotion(&mut self, request: Value) -> Result<Value, String>;
        fn run(&mut self, request: Value) -> Result<(), String>;
        // verus-boundary b030b40993adb6c11d78842c631182717460fa9f36b43c088ce7299ca9de2283 Serialize the judge request and decode its promotion or workflow response.
        fn other(&mut self, command: &str, request: Value) -> Result<Value, String> {
            let text = request.to_string();
            let bytes = text.as_bytes();
            match command {
                "template-acceptance-v1" => template_run::acceptance(bytes).map(|()| Value::Null),
                "template-release-v1" => template_run::release(bytes).map(|()| Value::Null),
                "template-consumer-pin-v1" => template_run::consumer_pin(bytes),
                "template-next-version-v1" => template_run::next_version(bytes).map(Value::String),
                "template-latest-stable-v1" => template_run::latest_stable(bytes).map(|v| json!(v)),
                _ => Err(format!("unknown release plan judge {command}")),
            }
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PlanSource {
        Template,
        OriginalScript,
    }

    struct NativeJudge;

    impl PlanJudge for NativeJudge {
        // verus-boundary af02a939dd1bdfc7015df2f9fb469132c244f797fba801f526c8a87bbc50b631 Serialize the judge request and decode its promotion or workflow response.
        fn promotion(&mut self, request: Value) -> Result<Value, String> {
            promotion(request)
        }
        // verus-boundary e357ce792d15a02bcb0b2c471dea1ba471a3cecbbda7a8fc1fce820dc9b459cb Serialize the judge request and decode its promotion or workflow response.
        fn run(&mut self, request: Value) -> Result<(), String> {
            template_run::check(request.to_string().as_bytes())
        }
    }
    // verus-boundary 74bbcd5e334207512d77e6afb0c21c03718fd088d451e783afc40cfbb57a3761 Extract the preview, repository and revision fields from GitHub data.
    pub(crate) fn preview_id(tag: &str) -> Result<(&str, u64), String> {
        let (core, serial) = tag
            .strip_prefix('v')
            .and_then(|value| value.split_once("-alpha."))
            .ok_or("invalid preview tag")?;
        check(
            delivery::version_numbers(&core.split('.').collect::<Vec<_>>())
                && delivery::decimal_text(serial.as_bytes(), false),
            "invalid preview input",
        )?;
        Ok((
            core,
            serial.parse().map_err(|_| "invalid preview run number")?,
        ))
    }

    // verus-boundary c7bfa106c74b300a7fea0359c4a503d0920e90e204eea139631ec5da2ba2e531 Borrow the two repository names from the GitHub response for text_fields.
    fn same_repo(run: &Value, repo: &str) -> bool {
        delivery::text_fields(&[
            (run["repository"]["full_name"].as_str(), repo),
            (run["head_repository"]["full_name"].as_str(), repo),
        ])
    }
    // verus-boundary 59395a1bc6b3e426dcc429b4c4feec79fcb018d8712375f97fb92a493bd8ee5c Borrow the merge, base, actor and timestamp fields of either GitHub PR representation.
    fn landing_fields(pr: &Value) -> [Option<&str>; 5] {
        [
            pr["merge_commit_sha"].as_str(),
            pr["base"]["repo"]["full_name"].as_str(),
            pr["base"]["ref"].as_str(),
            pr["user"]["login"].as_str(),
            pr["merged_at"].as_str(),
        ]
    }
    // verus-boundary 68f5ecb48bde5d6b492bfb6149d746a1444dc4ac97b7bbd619c727ea3ad11842 Extract the preview, repository and revision fields from GitHub data.
    fn sha(s: &str) -> bool {
        component_pin::source_commit(s.as_bytes())
    }
    // verus-boundary 116c1409b0e85e6a8964541ad2a7d0128fe13ccf85913391ec540fb11103add0 Extract the preview, repository and revision fields from GitHub data.
    fn locator(title: &str, prefix: &str) -> Result<(u64, u64), String> {
        let (r, a) = title
            .strip_prefix(prefix)
            .and_then(|s| s.split_once('/'))
            .ok_or("invalid landing run locator")?;
        check(
            [r, a]
                .into_iter()
                .all(|v| delivery::decimal_text(v.as_bytes(), false)),
            "invalid landing run locator",
        )?;
        Ok((
            r.parse().map_err(|_| "invalid landing run")?,
            a.parse().map_err(|_| "invalid landing attempt")?,
        ))
    }

    /// Read the pinned configuration for both planning and publication.
    // verus-boundary 5ab62e176fce1b50eab3a0a4941a9c404ae011b7e24c7d5d81f9410d34f168b6 Supply the GitHub process, error frames and JSON decoding to read_fixed_config.
    pub(crate) fn fixed_config(
        commands: &mut impl Commands,
        repo: &str,
        revision: &str,
        native_failure: Option<&str>,
    ) -> Result<Value, Failure> {
        super::read_fixed_config(
            revision,
            |reason| {
                Failure::from(reason)
                    .at("require.raise")
                    .at("config.require")
            },
            |sha| {
                let path = format!("repos/{repo}/contents/.chrono-harness/release.json?ref={sha}");
                let args = ["api".to_owned(), path];
                let reply = commands.execute("gh", &args)?;
                Ok((reply.exit, (args, reply.stdout)))
            },
            |exit, (args, _)| {
                let native = super::config_message(native_failure, || {
                    format!("gh {} exited {}", args.join(" "), exit)
                });
                Failure::gh_exit(args.into(), exit, Some(native))
                    .at("api.check_output")
                    .at("config.api")
            },
            |(_, bytes)| {
                let response = super::super::component_cli::host::json_input(
                    super::super::component_cli::host::utf8(&bytes)?,
                )?;
                super::super::component_cli::host::json_input(&component_pin::host::decode(
                    &response,
                )?)
            },
        )
    }

    /// Release files are read at the same immutable revision as the plan.
    // verus-boundary 8c327662b3f432ddcbdf787498bbf757b0842fed92495b4eddb2e10200bcb870 Project JSON, relative paths, platform and existing names, command bytes and ordered map entries for release_entries and read_release_file.
    pub(crate) fn release_files(
        commands: &mut impl Commands,
        repo: &str,
        revision: &str,
        config: &Value,
    ) -> Result<std::collections::BTreeMap<String, Vec<u8>>, String> {
        let mut files = std::collections::BTreeMap::new();
        let Some((binary, entries)) = super::release_entries(
            revision,
            config["kind"].as_str(),
            config["binary"].as_str(),
            config
                .get("release_files")
                .map(|v| v.as_array().map(Vec::as_slice)),
        )?
        else {
            return Ok(files);
        };
        let names = super::super::template_publish::binary_names(binary);
        for entry in entries {
            let path = entry.as_str().ok_or("expected a release file path")?;
            crate::files::relative_path(path)?;
            let basename = path.rsplit('/').next().unwrap_or_default();
            let (name, bytes) = super::read_release_file(
                revision,
                path,
                basename,
                [&names[0], &names[1]],
                files.contains_key(basename),
                |path, sha| {
                    let reply = commands.execute(
                        "gh",
                        &[
                            "api".into(),
                            "-H".into(),
                            "Accept: application/vnd.github.raw+json".into(),
                            format!("repos/{repo}/contents/{path}?ref={sha}"),
                        ],
                    )?;
                    Ok((reply.exit, reply.stdout))
                },
                |path, sha| format!("cannot read release file {path} at {sha}"),
            )?;
            files.insert(name.to_owned(), bytes);
        }
        Ok(files)
    }

    // verus-boundary 91140b13ccf9b9af04d4fdf734db7d6a6f69f2aad171fa8058e3faf4bb023980 Move the selected serde_json array out of a GitHub page for workflow_rows.
    pub(crate) fn take_page(mut page: Value, key: &str) -> Option<Vec<Value>> {
        page.get_mut(key)?.as_array_mut().map(std::mem::take)
    }

    pub struct Github<'a, C> {
        pub commands: &'a mut C,
    }
    impl<C: Commands> Github<'_, C> {
        // verus-boundary 30aa6ce1d34a434d55f1b601b2399fa8d51befd37d94af7cb7065e23262076a6 Supply gh output, its diagnostic and the plan JSON decoder to decode_reply.
        fn call(&mut self, args: &[String]) -> Result<Value, String> {
            super::decode_reply(
                self.commands
                    .execute("gh", args)
                    .map(|r| (r.exit, r.stdout)),
                |code| format!("gh {} exited {code}", args.join(" ")),
                |bytes| codec::json(&bytes),
            )
        }
        // verus-boundary d7788aaa653202937f73ec6f5cf646cf9e2ed41ce2e961b94897ecacbdba1905 Request and decode GitHub data or pagination for the plan.
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String> {
            self.call(&["api".into(), format!("repos/{repo}/{path}")])
        }
        // verus-boundary 2f6685cef8c34984e26cd50c083e0b33b631d264c1db87874dccef0edbed4372 Project the slurped GitHub array for workflow_rows.
        fn rows(
            &mut self,
            repo: &str,
            path: &str,
            source: super::PageSource,
        ) -> Result<Vec<Value>, String> {
            let mut pages = self.call(&[
                "api".into(),
                "--paginate".into(),
                "--slurp".into(),
                format!("repos/{repo}/{path}"),
            ])?;
            super::workflow_rows(pages.as_array_mut().map(std::mem::take), source, take_page)
                .map_err(String::from)
        }
        // verus-boundary 51397d38b0c5658cdbb807fa421c2b6963389f6d2402eead65cb8b9828a10f0a Request and decode GitHub data or pagination for the plan.
        fn config(&mut self, repo: &str, revision: &str) -> Result<Value, Failure> {
            fixed_config(self.commands, repo, revision, None)
        }
        // verus-boundary de7deff39dfe36dff8ca747e063828f1ccb7eb369cf03206c0d38f96aec5da43 Request and decode GitHub data or pagination for the plan.
        fn reference(&mut self, repo: &str, name: &str) -> Result<String, String> {
            let data = self.get(repo, &format!("git/ref/{name}"))?;
            let object = &data["object"];
            let revision = field(object, "sha")?;
            check(
                super::direct_commit(object["type"].as_str(), revision),
                &format!("{name} must point directly to a commit"),
            )?;
            Ok(revision.to_owned())
        }
        // verus-boundary 5d8b67d32ed26b2a5e98fa9753c11e8e0e4b1d119494518f0cc976934af29249 Request and decode GitHub data or pagination for the plan.
        fn compare(&mut self, repo: &str, base: &str, head: &str) -> Result<Value, String> {
            self.get(repo, &format!("compare/{base}...{head}"))
        }
        // verus-boundary 18495dae83c7f5c5a716e3aeaf0413c9af271e1c24a37555b8ced36d614886e0 Bind the GitHub comparison and JSON promotion judge to require_branch.
        fn contains(
            &mut self,
            repo: &str,
            base: &str,
            head: &str,
            judge: &mut impl PlanJudge,
        ) -> Result<(), String> {
            super::require_branch(
                repo,
                base,
                head,
                |repo, base, head| self.compare(repo, base, head),
                |kind, comparison| {
                    judge
                        .promotion(json!({"kind":kind,"comparison":comparison}))
                        .map(|_| ())
                },
            )
        }
        // verus-boundary bd3ab09c299e506e06cbcb17e07cc8232d4fbf86bc8ae3d2d170d769fac693f3 Request and decode GitHub data or pagination for the plan.
        fn jobs(&mut self, repo: &str, run: u64, attempt: u64) -> Result<Vec<Value>, String> {
            self.rows(
                repo,
                &format!("actions/runs/{run}/attempts/{attempt}/jobs?per_page=100"),
                super::PageSource::LandingJobs,
            )
        }
        // verus-boundary 5c468aaf38158318bde3338d6d339762d2239bed155239c922e3f5027b4d2aff Collect GitHub comparisons and release responses for the configured promotion judge.
        fn preview_push(
            &mut self,
            repo: &str,
            workflow: &str,
            revision: &str,
            number: u64,
        ) -> Result<Value, String> {
            let mut runs = self.rows(repo,
                &format!("actions/workflows/{workflow}/runs?event=push&branch=dev&head_sha={revision}&per_page=100"),
                super::PageSource::PreviewRuns)?;
            let index = super::first_preview(
                runs.len(),
                number,
                |i| runs[i]["run_number"].as_u64(),
                |i| checked_run(&runs[i], repo, "dev", workflow, revision, None).is_ok(),
            );
            index.map(|i| std::mem::take(&mut runs[i])).ok_or_else(|| {
                format!("no successful {workflow} dev push {number} for {repo}@{revision}")
            })
        }
        // verus-boundary 05ea83ae417e3053b3798b6f39d7bd62c7403d65ac102b3b1f3e2e66f7fbca8f Collect GitHub comparisons and release responses for the configured promotion judge.
        fn latest(
            &mut self,
            repo: &str,
            judge: &mut impl PlanJudge,
        ) -> Result<Option<(String, String)>, String> {
            let rows = self.all_pages(repo, "releases")?;
            let fields = super::release_history(rows.len(), |i| {
                let r = &rows[i];
                [
                    r.get("tag_name"),
                    r.get("draft"),
                    r.get("prerelease"),
                    r.get("published_at"),
                ]
            })?;
            let reduced = fields
                .into_iter()
                .map(|[tag, draft, preview, time]| {
                    json!({
                        "tag_name": tag, "draft": draft,
                        "prerelease": preview, "published_at": time
                    })
                })
                .collect();
            let latest = judge.other("template-latest-stable-v1", Value::Array(reduced))?;
            let Some(tag) = latest.as_str() else {
                return Ok(None);
            };
            let commit = self.stable_revision(repo, tag, judge)?;
            Ok(Some((tag.to_owned(), commit)))
        }
        // verus-boundary 471266a9efdfee2b2f44a3aec04edc41668ef0962f25f24cd14f63992299bdd7 Supply the GitHub tag lookup and ancestry judge for stable_revision.
        fn stable_revision(
            &mut self,
            repo: &str,
            tag: &str,
            judge: &mut impl PlanJudge,
        ) -> Result<String, String> {
            super::stable_revision(
                self,
                tag,
                |api, name| {
                    let commit = api.reference(repo, &format!("tags/{name}"))?;
                    Ok((api, commit))
                },
                |api, base, head| api.contains(repo, base, head, judge),
            )
        }
        // verus-boundary 1f59ba41c831924e5c57ca022570b72c98b38d837e20f8558835244842e40977 Collect GitHub comparisons and release responses for the configured promotion judge.
        fn complete(
            &mut self,
            repo: &str,
            latest: &Option<(String, String)>,
            candidate: &str,
            judge: &mut impl PlanJudge,
        ) -> Result<Option<Plan>, String> {
            let prior = latest.as_ref().map(|(t, c)| (t.as_str(), c.as_str()));
            super::completed_release(prior, candidate, |base, head| {
                let comparison = self.compare(repo, base, head)?;
                judge
                    .promotion(json!({"kind":"candidate","comparison":comparison}))
                    .map(|covered| covered == true)
            })
            .map(|done| {
                done.map(|(tag, commit)| {
                    Plan(super::plan_fields(super::ReleaseOutput::Complete(
                        commit.into(),
                        tag.into(),
                    )))
                })
            })
        }
        // verus-boundary d32e904cbec27258c85bcfae7f77997f9202f9e817700fb217db7eea8844a955 Project GitHub JSON and fixed file bytes for public_preview and forward all assets to the release judge.
        fn public_preview(
            &mut self,
            repo: &str,
            tag: &str,
            revision: &str,
            config: &Value,
            judge: &mut impl PlanJudge,
        ) -> Result<Value, String> {
            let release = self.get(repo, &format!("releases/tags/{tag}"))?;
            let rows = release["assets"].as_array().map(|rows| {
                rows.iter()
                    .map(|row| (row["name"].as_str(), row["digest"].as_str()))
                    .collect::<Vec<_>>()
            });
            let mut assets = json!({});
            if let Some((pins, extra, (manifest, pin))) = super::public_preview(
                release["published_at"].as_str(),
                config["kind"] == "binary",
                rows.as_deref(),
                config["binary"].as_str(),
                || release_files(self.commands, repo, revision, config),
            )? {
                for (name, digest) in pins {
                    assets[&name] = json!(digest);
                }
                for (name, bytes) in extra {
                    assets[&name] = json!(super::super::template_publish::sha_pin(
                        &crate::files::sha256(&bytes)
                    ));
                }
                assets[manifest] = json!(pin);
            }
            judge.other("template-release-v1", json!({"release":release,"tag":tag,"prerelease":true,"draft":false,"assets":assets}))?;
            Ok(release)
        }
    }

    pub trait LandingApi {
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String>;
        // verus-boundary e978fd2a1ea78ad892712c2867f9a1241b9fb5e814fb5b61bb143144ead7dc76 Bridge the verified read-only refusal to the public GitHub merge reply type.
        fn merge(
            &mut self,
            _repo: &str,
            _number: u64,
            _head: &str,
        ) -> Result<Option<String>, String> {
            super::merge_permission(None).map_err(str::to_owned)
        }
        // verus-boundary d2c45ad7bca8dcbd99f692f2c7f1fc9d46ec2502f4005638a78cd455bedde8b4 Request and decode GitHub data or pagination for the plan.
        fn all_pages(&mut self, repo: &str, endpoint: &str) -> Result<Vec<Value>, String> {
            let mut result = Vec::new();
            let mut page = 1u64;
            loop {
                let data = self.get(repo, &format!("{endpoint}?per_page=100&page={page}"))?;
                let rows = data.as_array().ok_or("invalid response page")?;
                result.extend_from_slice(rows);
                let Some(next) = super::following_page(page, rows.len())? else {
                    return Ok(result);
                };
                page = next;
            }
        }
        // verus-boundary a599eba11de20bdfbc1d37ca5f166be3362533815963c7a53038f81d7eef3154 Request and decode GitHub data or pagination for the plan.
        fn attempts(&mut self, repo: &str, run: u64, attempt: u64) -> Result<Value, String> {
            self.checked_attempt(repo, run, attempt, "different run or attempt")
        }
        // verus-boundary 34baf5ac7dda7b783b9be3d605db47b4d14d6ce3cf2c63b02e10f7fb01ac4340 Supply one GitHub reply and project its two identifiers for read_checked_attempt.
        fn checked_attempt(
            &mut self,
            repo: &str,
            run: u64,
            attempt: u64,
            mismatch: &str,
        ) -> Result<Value, String> {
            super::read_checked_attempt(repo, run, attempt, mismatch, |repo, run, attempt| {
                let result = self.get(repo, &format!("actions/runs/{run}/attempts/{attempt}"))?;
                let id = result["id"].as_u64();
                let number = result["run_attempt"].as_u64();
                Ok((result, id, number))
            })
        }
        // verus-boundary dbf16bf052cd0a978a03c479ecbd44f3929e399e704dfc3ea6ec5db96b08a49e Supply PR and commit fields to merge_detail and bound_parents and serialize the selected parents.
        fn verified_merge(
            &mut self,
            repo: &str,
            n: u64,
            revision: &str,
            pr: &Value,
        ) -> Result<Option<Value>, String> {
            if !super::merge_detail(
                pr["number"].as_u64(),
                n,
                pr["merged"].as_bool(),
                super::dependency_landing(&landing_fields(pr), repo, revision),
                pr["merged_by"]["login"].as_str(),
                pr["auto_merge"]["enabled_by"]["login"].as_str(),
            )? {
                return Ok(None);
            }
            let commit = self.get(repo, &format!("git/commits/{revision}"))?;
            let parents = commit["parents"]
                .as_array()
                .ok_or("missing merge parents")?;
            let ids: Vec<&str> = parents
                .iter()
                .map(|p| field(p, "sha"))
                .collect::<Result<_, _>>()?;
            let (base, head) = super::bound_parents(
                &ids,
                commit["sha"].as_str(),
                revision,
                pr["head"]["repo"]["full_name"].as_str(),
                repo,
                pr["head"]["sha"].as_str(),
            )?;
            Ok(Some(json!({"pr":n,"base":base,"head":head,"sha":revision})))
        }
        // verus-boundary cee162a1a1c37b97e4b4a42d3e48c4643e9f6f62522c95773ca0acb2339591b7 Decode the run, read associated PR pages for unique_landing and fetch the selected detail.
        fn codeql_select(&mut self, repo: &str, run: &Value) -> Result<Option<Value>, String> {
            let revision = field(run, "head_sha")?;
            check(
                super::codeql_source(
                    same_repo(run, repo),
                    &[
                        run["path"].as_str(),
                        run["event"].as_str(),
                        run["head_branch"].as_str(),
                        run["status"].as_str(),
                        run["conclusion"].as_str(),
                    ],
                    revision.as_bytes(),
                ),
                "expected a successful CodeQL run on this repository's dev branch",
            )?;
            let rows = self.all_pages(repo, &format!("commits/{revision}/pulls"))?;
            let Some(index) = super::unique_landing(rows.len(), |i| {
                super::dependency_landing(&landing_fields(&rows[i]), repo, revision)
            })?
            else {
                return Ok(None);
            };
            let n = integer(&rows[index], "number")?;
            let pr = self.get(repo, &format!("pulls/{n}"))?;
            self.verified_merge(repo, n, revision, &pr)
        }
        // verus-boundary dda12ed82d59074ad3b3b7492c921ba758ae22ac1ebd601d5fa936facb9309f3 Project GitHub JSON, decode matching numbers in page order and execute the selected read or merge request.
        fn pull_check(
            &mut self,
            repo: &str,
            workflow: &str,
            run: &Value,
            may_merge: bool,
        ) -> Result<Option<(Value, Value)>, String> {
            let revision = field(run, "head_sha")?;
            let branch = field(run, "head_branch")?;
            check(
                super::checked_pr_source(
                    same_repo(run, repo),
                    &[
                        run["event"].as_str(),
                        run["path"].as_str(),
                        run["status"].as_str(),
                        run["conclusion"].as_str(),
                        run["actor"]["login"].as_str(),
                    ],
                    workflow,
                    branch.as_bytes(),
                    revision.as_bytes(),
                ),
                "expected the successful dependency PR check for this repository",
            )?;
            let rows = self.all_pages(repo, &format!("commits/{revision}/pulls"))?;
            let matches = |pr: &Value| {
                super::checked_pr_identity(
                    &[
                        pr["user"]["login"].as_str(),
                        pr["base"]["ref"].as_str(),
                        pr["base"]["repo"]["full_name"].as_str(),
                        pr["head"]["repo"]["full_name"].as_str(),
                        pr["head"]["ref"].as_str(),
                        pr["head"]["sha"].as_str(),
                    ],
                    repo,
                    branch,
                    revision,
                )
            };
            let numbers = rows
                .iter()
                .filter(|p| matches(p))
                .map(|p| integer(p, "number"))
                .collect::<Result<Vec<_>, _>>()?;
            let n = super::checked_pr_number(&numbers)?;
            let mut pr = self.get(repo, &format!("pulls/{n}"))?;
            let auto = &pr["auto_merge"];
            match super::checked_pr_action(
                pr["number"].as_u64(),
                n,
                matches(&pr),
                pr["merged"].as_bool(),
                pr["state"].as_str(),
                may_merge,
                pr["draft"].as_bool(),
                pr["head"]["repo"]["fork"].as_bool(),
                auto["enabled_by"]["login"].as_str(),
                auto["merge_method"].as_str(),
            )? {
                super::CheckedPr::Ignore => return Ok(None),
                super::CheckedPr::Read => {}
                super::CheckedPr::Merge => {
                    let response = self.merge(repo, n, revision)?;
                    pr = self.get(repo, &format!("pulls/{n}"))?;
                    super::checked_pr_readback(
                        pr["number"].as_u64(),
                        n,
                        pr["merged"].as_bool(),
                        matches(&pr),
                        response.as_deref(),
                        pr["merge_commit_sha"].as_str(),
                    )?;
                }
            }
            let revision = field(&pr, "merge_commit_sha")?;
            let selected = self.verified_merge(repo, n, revision, &pr)?;
            Ok(selected.map(|v| (v, pr)))
        }
    }

    impl<C: Commands> LandingApi for Github<'_, C> {
        // verus-boundary c7123058fd540fbef5e3d6d57aa9f31ac29a4a0226a373aa9dca5ae5d0194cfc Bridge the workflow check to GitHub GET or merge requests.
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String> {
            Github::get(self, repo, path)
        }
    }

    struct Landing {
        receipt: Value,
        evidence: Value,
    }

    impl<C: Commands> Github<'_, C> {
        // verus-boundary 37177f4a80cc21e9d3db30db543a415fffafaf2836c097efe612843bb23d2662 Bind GitHub merge, attempt, job and origin data to the workflow judges.
        fn landing(&mut self, repo: &str, run: &Value) -> Result<Option<Landing>, String> {
            let fixed = field(run, "head_sha")?;
            check(sha(fixed), "invalid landing workflow revision")?;
            self.contains(repo, fixed, "dev", &mut NativeJudge)?;
            let id = integer(run, "id")?;
            let attempt = integer(run, "run_attempt")?;
            let mut source = json!({"id":id,"attempt":attempt,"event":run["event"]});
            let title = field(run, "display_title")?;
            let pull = run["path"] == ".github/workflows/dependency-landing.yml";
            let config = if pull {
                self.config(repo, fixed)?
            } else {
                Value::Null
            };
            let automatic = run["event"] == "workflow_run";
            let (up_id, up_attempt) = super::landing_locator(
                pull,
                config["check"]["pr_check_landings"] == true,
                automatic,
                run["event"] == "workflow_dispatch",
                |prefix| locator(title, prefix),
            )?;
            let upstream = self.attempts(repo, up_id, up_attempt)?;
            let Some((selected, extras)) = super::landing_origin(
                &mut *self,
                upstream,
                pull,
                automatic,
                |api, check_run, may_merge| {
                    api.pull_check(
                        repo,
                        &format!(".github/workflows/{}", field(&config["check"], "file")?),
                        check_run,
                        may_merge,
                    )
                },
                |api, codeql| api.codeql_select(repo, codeql),
            )?
            else {
                return Ok(None);
            };
            let (jobs, details) = super::landing_records(
                self,
                (id, attempt),
                &selected,
                extras,
                |api, run, number| {
                    let jobs = api.jobs(repo, run, number)?;
                    Ok((api, jobs))
                },
                |api, merge| api.get(repo, &format!("commits/{}", field(merge, "sha")?)),
            )?;
            for (key, value) in super::landing_receipt(pull, up_id, up_attempt) {
                source[key] = json!(value);
            }
            let mut evidence = source.clone();
            evidence["jobs"] = json!(jobs);
            if let Some(((check_run, pr), commit)) = details {
                evidence["pr_check"] = check_run;
                evidence["pull_request"] = pr;
                evidence["commit"] = commit;
            }
            let mut receipt = source;
            receipt
                .as_object_mut()
                .ok_or("invalid source")?
                .extend(selected.as_object().ok_or("invalid landing")?.clone());
            Ok(Some(Landing { receipt, evidence }))
        }

        // verus-boundary 14fcf79142a8a71216563a9373641b2786165644f7e47fedf256b1d3104620c7 Bind GitHub merge, attempt, job and origin data to the workflow judges.
        fn preview_origin(
            &mut self,
            repo: &str,
            workflow: &str,
            selected: &str,
            number: u64,
            release: &Value,
        ) -> Result<(Value, Option<Value>), String> {
            let body = release["body"].as_str().unwrap_or_default();
            if !body.contains("Dependency landing") {
                return Ok((self.preview_push(repo, workflow, selected, number)?, None));
            }
            let prefix = format!("Preview of {selected}\n\nDependency landing\n");
            let stored = codec::json(
                body.strip_prefix(&prefix)
                    .ok_or("invalid landing preview notes")?
                    .as_bytes(),
            )?;
            let (id, attempt) =
                super::preview_attempt(stored["id"].as_u64(), stored["attempt"].as_u64())?;
            let run = self.attempts(repo, id, attempt)?;
            let landing = self
                .landing(repo, &run)?
                .ok_or("preview notes disagree with dependency landing")?;
            check(
                landing.receipt["sha"] == selected
                    && format!("{prefix}{}", sorted_json(&landing.receipt)?) == body,
                "preview notes disagree with dependency landing",
            )?;
            Ok((run, Some(landing.evidence)))
        }
    }

    // The shell job consumes these entries in the order also emitted on stdout.
    #[derive(Debug, PartialEq, Eq)]
    pub struct Plan(Vec<(&'static str, String)>);
    impl Plan {
        /// The source selector returns its fields before a workflow writes any output.
        // verus-boundary 954ef341243dbd8a37e78b877b8ec32e8e700b210995736d59699c1150412a4c Expose the serialized workflow output fields.
        pub fn fields(&self) -> &[(&'static str, String)] {
            &self.0
        }

        // verus-boundary 8fbdd223b4b85f3b48c413e0b7f50626d75a066d97de98bf890eb5fc4c0908b5 Render sorted plan JSON and workflow outputs.
        pub fn write(&self, stdout: impl Write, output: &Path) -> Result<(), String> {
            self.write_to(stdout, || Ok(output.to_owned()))
                .map_err(Failure::native)
        }

        /// Write the selected plan to the workflow's supplied writer.
        // verus-boundary cdb882bf502ef35b5dbf694faaf056ec65d807a22b401be8b5887be9c283e277 Supply the caller's path and writer to the same plan output path.
        pub fn write_with_output<W: Write>(
            &self,
            stdout: impl Write,
            output: &Path,
            open: impl FnOnce(&Path) -> std::io::Result<W>,
        ) -> Result<(), String> {
            self.write_to_with(stdout, || Ok(output.to_owned()), open)
                .map_err(Failure::native)
        }

        // verus-boundary 5024ed3fe7e0cac5a59168f852e27cf903148046ef9558c6a439d011e5a0d1cc Open the original output in append mode and buffer its writes.
        fn write_to(
            &self,
            stdout: impl Write,
            output: impl FnOnce() -> Result<std::path::PathBuf, Failure>,
        ) -> Result<(), Failure> {
            self.write_to_with(stdout, output, |path| {
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)
                    .map(BufWriter::new)
            })
        }

        // verus-boundary b3ec34cb602a758becd8e8f87d2dad33bdd0356fe3ef7ccb2bb8275eba08ec40 Supply the ordered writes and the original formatter and flush observations to emit_plan.
        fn write_to_with<W: Write>(
            &self,
            mut stdout: impl Write,
            output: impl FnOnce() -> Result<std::path::PathBuf, Failure>,
            open: impl FnOnce(&Path) -> std::io::Result<W>,
        ) -> Result<(), Failure> {
            super::emit_plan(
                &self.0,
                |fields| {
                    let pairs = fields
                        .iter()
                        .map(|(k, v)| {
                            Ok(format!(
                                "{}: {}",
                                sorted_json(&json!(k))?,
                                sorted_json(&json!(v))?
                            ))
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    writeln!(stdout, "{{{}}}", pairs.join(", ")).map_err(|e| e.to_string())?;
                    Ok(())
                },
                output,
                |path| open(path).map_err(|e| Failure::io(e, path).at("plan.open_output")),
                |writer, fields| {
                    crate::verified_recipe::roadmap::visit(
                        writer,
                        fields,
                        |mut writer, (key, value)| {
                            writeln!(writer, "{key}={value}").map_err(|e| e.to_string())?;
                            Ok(writer)
                        },
                    )
                    .map_err(Failure::from)
                },
                |mut writer, path| writer.flush().map_err(|e| Failure::io(e, path)),
            )
        }
    }
    // verus-boundary 5f2ef4d7a8d14aeb3e2bfba3b8c42db0126c6594235c4ed773ba06a24cf84b31 Render sorted plan JSON and workflow outputs.
    fn sorted_json(value: &Value) -> Result<String, String> {
        crate::verified_recipe::template_publish::host::notes_json(value, false)
    }
    impl<C: Commands> Github<'_, C> {
        // verus-boundary fc0bb87c7306e9e309d32d2301c0fe19616995a456e43962e4a3b562dca333bc Supply the event representation, plan source and judge implementation.
        pub fn plan(
            &mut self,
            repo: &str,
            event: &Value,
            event_name: &str,
            workflow_sha: &str,
        ) -> Result<Plan, String> {
            self.plan_script(repo, event, event_name, workflow_sha)
                .map_err(Failure::native)
        }
        // verus-boundary c08bbca7c904ec365d1cf0f3a6b2543669d7ad3337da26487cb1b421409de309 Supply the event representation, plan source and judge implementation.
        pub fn plan_script(
            &mut self,
            repo: &str,
            event: &Value,
            event_name: &str,
            workflow_sha: &str,
        ) -> Result<Plan, Failure> {
            self.plan_with_judge(
                repo,
                event,
                event_name,
                workflow_sha,
                None,
                &mut NativeJudge,
            )
        }

        /// A caller that already read the source config can provide that value
        /// exactly as the original plan(config, repository, event, name) did.
        // verus-boundary 997cc8f7643f3d8c4c4d1518f02e6bb48b467c58c621ea15641adb53439ca935 Supply the event representation, plan source and judge implementation.
        pub fn plan_with_judge(
            &mut self,
            repo: &str,
            event: &Value,
            event_name: &str,
            workflow_sha: &str,
            config: Option<&Value>,
            judge: &mut impl PlanJudge,
        ) -> Result<Plan, Failure> {
            self.select(
                repo,
                event,
                event_name,
                workflow_sha,
                config,
                judge,
                PlanSource::Template,
            )
        }

        /// The source command uses the same producer-only dispatch contract.
        // verus-boundary f8b084d482e33ebd566b342f6f34b7f604b8b1c812d610bec1847cf97a3ad542 Supply the event representation, plan source and judge implementation.
        pub fn original_plan(
            &mut self,
            repo: &str,
            event: &Value,
            event_name: &str,
            workflow_sha: &str,
            config: Option<&Value>,
            judge: &mut impl PlanJudge,
        ) -> Result<Plan, Failure> {
            self.select(
                repo,
                event,
                event_name,
                workflow_sha,
                config,
                judge,
                PlanSource::OriginalScript,
            )
        }

        // verus-boundary dcf6376278d69c042d21bcca1754c769a6406b568f678db3f401867810aefa67 Fetch the workflow, promotion responses and Git objects selected by trigger and landing_workflow and serialize the resulting plan.
        fn select(
            &mut self,
            repo: &str,
            event: &Value,
            event_name: &str,
            workflow_sha: &str,
            config: Option<&Value>,
            judge: &mut impl PlanJudge,
            source: PlanSource,
        ) -> Result<Plan, Failure> {
            // The original event_route reads both mappings before invoking the judge.
            // verus-boundary 897a635920b9d85e036a44e315e255bf03235b9d5b2feb9dedbd6af36837464d Decode the typed event fields and preserve the source error location.
            fn non_mapping(value: &Value) -> Option<&'static str> {
                Some(match value {
                    Value::Object(_) => return None,
                    Value::Array(_) => "list",
                    Value::Bool(_) => "bool",
                    Value::Null => "NoneType",
                    Value::String(_) => "str",
                    Value::Number(n) if n.is_f64() => "float",
                    Value::Number(_) => "int",
                })
            }
            if let Err((kind, frame)) = super::event_mappings(non_mapping(event), || {
                event.get("workflow_run").and_then(non_mapping)
            }) {
                return Err(Failure::typed(
                    "AttributeError",
                    format!("'{kind}' object has no attribute 'get'"),
                )
                .at(frame)
                .at("event.route"));
            }
            let run = &event["workflow_run"];
            let route = judge.promotion(
                json!({"kind":"event","repository":repo,"event_name":event_name,
                "event":{"repository":event["repository"],"ref":event["ref"],"workflow_run":{"head_branch":run["head_branch"]}}}),
            ).map_err(|e| Failure::from(e).at("judge.raise").at("route.judge").at("event.route"))?;
            use super::Trigger;
            let route = super::trigger(route.as_str());
            let super::PlanStart::Continue(preview) = super::start_plan(&route, || {
                let tag = field(&event["inputs"], "preview")?;
                Ok::<_, String>((tag, preview_id(tag)?))
            })?
            else {
                return Ok(Plan(super::plan_fields(super::ReleaseOutput::Ignore)));
            };
            let landing = if super::needs_landing(
                source == PlanSource::Template,
                route == Trigger::Dev,
                run["event"] == "workflow_dispatch",
                run["event"] == "workflow_run",
            ) {
                let pub_config = self
                    .config(repo, workflow_sha)
                    .map_err(|e| e.at("event.workflow_config"))?;
                let check_config = &pub_config["check"];
                let selected = super::recognized_workflow(
                    run["path"] == format!(".github/workflows/{}", field(check_config, "file")?),
                    check_config["pr_check_landings"] == true,
                    run["path"] == ".github/workflows/dependency-landing.yml",
                );
                check(
                    super::landing_workflow(
                        pub_config["kind"] == "copier",
                        check_config["dependency_landings"] == true,
                        selected,
                        same_repo(run, repo),
                        run["status"] == "completed",
                        run["conclusion"] == "success",
                    ),
                    "unexpected landing workflow",
                )?;
                let Some(receipt) = self.landing(repo, run)? else {
                    return Ok(Plan(super::plan_fields(super::ReleaseOutput::Ignore)));
                };
                Some(receipt)
            } else {
                None
            };
            let fixed = super::fixed_source(
                landing
                    .as_ref()
                    .map(|binding| field(&binding.receipt, "sha"))
                    .transpose()?,
                &route,
                workflow_sha,
                || field(run, "head_sha"),
            )?;
            let source_config = match config {
                Some(config) => config.clone(),
                None => self.config(repo, fixed).map_err(|e| {
                    e.at(if landing.is_some() {
                        "event.receipt_config"
                    } else {
                        "event.source_config"
                    })
                })?,
            };
            let mut config = source_config.clone();
            check(
                matches!(config["kind"].as_str(), Some("binary" | "copier")),
                "unsupported release product",
            )?;
            let floor = field(&config, "version")?.to_owned();
            check(
                delivery::version_numbers(&floor.split('.').collect::<Vec<_>>()),
                "invalid release version",
            )?;
            let rolling =
                judge.promotion(json!({"kind":"version-policy","config":config}))? == true;
            let latest = if rolling {
                self.latest(repo, judge)?
            } else {
                None
            };
            if rolling {
                config["version"] = judge.other(
                    "template-next-version-v1",
                    json!({"floor": floor, "latest": latest.as_ref().map(|(tag, _)| &tag[1..])}),
                )?;
            }
            let version = field(&config, "version")?;
            let workflow = field(&config["check"], "file")?;
            if route == Trigger::Dev {
                let evidence = landing.as_ref().map(|v| &v.evidence);
                if let Some(done) = super::dev_replay(
                    &mut *judge,
                    evidence.is_some(),
                    config["kind"] == "copier",
                    config["check"]["dependency_landings"] == true,
                    |judge| {
                        judge.run(run_request(
                            run,
                            repo,
                            field(run, "head_branch")?,
                            workflow,
                            fixed,
                            evidence,
                        ))?;
                        Ok(judge)
                    },
                    |judge| self.complete(repo, &latest, fixed, judge),
                )? {
                    return Ok(done);
                }
                check(sha(fixed), "invalid source commit")?;
                self.contains(repo, fixed, "dev", judge)?;
                let tag = format!("v{version}");
                let refs = self.get(repo, &format!("git/matching-refs/tags/{tag}"))?;
                if judge.promotion(json!({"kind":"tag","tag":tag,"refs":refs}))? == true {
                    let release = self.get(repo, &format!("releases/tags/{tag}"))?;
                    if judge.promotion(json!({"kind":"explicit","release":release,"tag":tag}))?
                        == true
                    {
                        let revision = self.stable_revision(repo, &tag, judge)?;
                        return Ok(Plan(super::plan_fields(super::ReleaseOutput::Complete(
                            revision, tag,
                        ))));
                    }
                }
                let check_run = evidence
                    .and_then(|item| item.get("pr_check"))
                    .unwrap_or(run);
                let number = integer(check_run, "run_number")?;
                let receipt = landing
                    .as_ref()
                    .map(|b| sorted_json(&b.receipt))
                    .transpose()?;
                return Ok(Plan(super::plan_fields(super::ReleaseOutput::Preview(
                    fixed.into(),
                    format!("{tag}-alpha.{number}"),
                    receipt,
                ))));
            }
            let (tag, (series, number)) =
                preview.ok_or("expected a dev workflow or preview dispatch")?;
            let selected = self.reference(repo, &format!("tags/{tag}"))?;
            check(
                self.config(repo, &selected)? == source_config,
                "preview has a different release config",
            )?;
            let release = self.public_preview(repo, tag, &selected, &config, judge)?;
            let (origin, evidence) =
                self.preview_origin(repo, workflow, &selected, number, &release)?;
            let complete = self.complete(repo, &latest, &selected, judge)?;
            let development = self.compare(repo, &selected, "dev")?;
            let complete = super::validate_promotion(
                complete,
                &selected,
                series,
                version,
                |base, head| self.compare(repo, base, head),
                |main, expected_version| {
                    let mut request = json!({
                        "kind": "adopted", "checked_main": null, "selected": selected,
                        "tag": tag, "version": expected_version, "repository": repo,
                        "workflow": workflow, "origin": origin,
                        "development": development, "main": main,
                    });
                    if let Some(binding) = evidence {
                        check(
                            config["kind"] == "copier"
                                && config["check"]["dependency_landings"] == true,
                            "source did not configure landing releases",
                        )?;
                        request["landing"] = binding;
                    }
                    judge.promotion(request)?;
                    Ok(())
                },
            )?;
            if let Some(done) = complete {
                return Ok(done);
            }
            Ok(Plan(super::plan_fields(super::ReleaseOutput::Stable(
                selected,
                format!("v{version}"),
                tag.into(),
            ))))
        }
    }
    /// Execute the original workflow's event with an injectable GitHub boundary.
    // verus-boundary 6b1827e604e0a342484ba86be2b5b60424359c91aa624a335918ffc525c203ed Decode the event, invoke the selected GitHub operation and write the verified source fields to JSON.
    pub fn select_event(
        api: &mut impl LandingApi,
        repo: &str,
        event_name: &str,
        event: &Value,
        workflow: Option<&str>,
    ) -> Result<Option<Value>, String> {
        use super::LandingEvent;
        let source = super::landing_event(workflow, event_name)?;
        let recovered;
        let run = match source {
            LandingEvent::Pull(_) | LandingEvent::Codeql => &event["workflow_run"],
            LandingEvent::Recovery => {
                let (run, attempt) = locator(field(&event["inputs"], "codeql_attempt")?, "")
                    .map_err(|_| "expected a CodeQL run ID and attempt")?;
                recovered =
                    api.checked_attempt(repo, run, attempt, "unexpected CodeQL run or attempt")?;
                &recovered
            }
        };
        let selected = match source {
            LandingEvent::Pull(path) => api.pull_check(repo, path, run, true)?.map(|(v, _)| v),
            LandingEvent::Codeql | LandingEvent::Recovery => api.codeql_select(repo, run)?,
        };
        let Some((mut value, fields)) = super::event_result(
            source,
            selected,
            run["id"].as_u64(),
            run["run_attempt"].as_u64(),
        )?
        else {
            return Ok(None);
        };
        for (key, number) in fields {
            value[key] = json!(number);
        }
        Ok(Some(value))
    }

    pub struct EventSource<'a, C> {
        pub commands: &'a mut C,
        pub authenticated: bool,
    }
    impl<C: Commands> LandingApi for EventSource<'_, C> {
        // verus-boundary db51f83e1bb022643448f19f79c1bc0f29b6a70245902a450a72fa2d2cbd6ad4 Bridge the workflow check to GitHub GET or merge requests.
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String> {
            if self.authenticated {
                return Github {
                    commands: self.commands,
                }
                .get(repo, path);
            }
            let url = format!("https://api.github.com/repos/{repo}/{path}");
            let reply = self.commands.execute(
                "curl",
                &[
                    "--disable".into(),
                    "--silent".into(),
                    "--show-error".into(),
                    "--write-out".into(),
                    "\n%{http_code}".into(),
                    "--location".into(),
                    "--max-time".into(),
                    "30".into(),
                    url,
                ],
            )?;
            check(
                reply.exit == 0,
                &format!("GitHub GET {path} exited {}", reply.exit),
            )?;
            let end = reply
                .stdout
                .iter()
                .rposition(|&b| b == b'\n')
                .ok_or("missing GitHub HTTP status")?;
            let (body, status) = reply.stdout.split_at(end);
            let code = std::str::from_utf8(&status[1..])
                .map_err(|e| e.to_string())?
                .parse::<u16>()
                .map_err(|e| e.to_string())?;
            if !(200..300).contains(&code) {
                let error = codec::json(body).ok();
                let reason = error
                    .as_ref()
                    .and_then(|v| v["message"].as_str())
                    .unwrap_or("request failed");
                return Err(format!("HTTP Error {code}: {reason}"));
            }
            codec::json(body)
        }
        // verus-boundary 369fe42affb343be211ea5449a9bbd618f5cd5387cca8c9b79d51a26aa983662 Bridge the workflow check to GitHub GET or merge requests.
        fn merge(&mut self, repo: &str, number: u64, head: &str) -> Result<Option<String>, String> {
            check(self.authenticated, "missing GH_TOKEN")?;
            let path = format!("repos/{repo}/pulls/{number}/merge");
            let body = self
                .commands
                .body(&json!({"sha":head,"merge_method":"merge"}))?;
            let reply = self.commands.execute(
                "gh",
                &[
                    "api".into(),
                    "--method".into(),
                    "PUT".into(),
                    path.clone(),
                    "--include".into(),
                    "--input".into(),
                    body,
                ],
            )?;
            let (status, _, bytes) =
                crate::verified_recipe::template_publish::host::http_parts(&reply, "PUT", &path)?;
            if super::competing_merge(status) {
                return Ok(None);
            }
            check(
                reply.exit == 0 && (200..300).contains(&status),
                &format!(
                    "protected merge HTTP {status}: {}",
                    String::from_utf8_lossy(bytes)
                ),
            )?;
            let response = codec::json(bytes)?;
            let commit = field(&response, "sha")?;
            check(
                response["merged"] == true && sha(commit),
                "protected merge returned no merge commit",
            )?;
            Ok(Some(commit.to_string()))
        }
    }

    // verus-boundary 5dcee575144125a2040360f8b9cdae6067281a58f8974e61b1f24651ec258f4c Collect command output and workflow history from the host.
    fn command(commands: &mut impl Commands, tool: &str, args: &[&str]) -> Result<String, String> {
        let reply = commands.execute(
            tool,
            &args.iter().map(|arg| arg.to_string()).collect::<Vec<_>>(),
        )?;
        if reply.exit != 0 {
            let mut argv = vec![tool];
            argv.extend_from_slice(args);
            return Err(format!(
                "Command '{}' returned non-zero exit status {}.",
                format!("{argv:?}").replace('"', "'"),
                reply.exit
            ));
        }
        String::from_utf8(reply.stdout)
            .map(|text| text.trim().to_owned())
            .map_err(|e| e.to_string())
    }

    // verus-boundary 5283bd92743be971c31e47b7701e85e4033073b6425877b5d6dfb82cab100c2a Obtain Git history and checkout the revision admitted by checkout_allowed.
    pub fn checkout(
        commands: &mut impl Commands,
        candidate: &str,
        base: &str,
    ) -> Result<(), String> {
        let valid = sha(candidate) && sha(base);
        check(
            valid,
            "expected full commit IDs for the landed merge and first parent",
        )?;
        let tip = command(commands, "git", &["rev-parse", "HEAD"])?;
        let ancestor = command(
            commands,
            "git",
            &["merge-base", "--is-ancestor", candidate, &tip],
        );
        let protected = ancestor.is_ok();
        ancestor?;
        let parent = command(commands, "git", &["rev-parse", &format!("{candidate}^1")])?;
        check(
            super::checkout_allowed(valid, protected, parent == base),
            "landed merge first parent differs from the selected base",
        )?;
        command(commands, "git", &["checkout", "--detach", candidate])?;
        check(
            command(commands, "git", &["rev-parse", "HEAD"])? == candidate,
            "checkout did not reach the selected merge",
        )
    }

    // verus-boundary dc748300df2599b6bc7715d55da0dacf76546cd70c61371e2a686cbaa1372126 Supply GitHub pages and the first total_count to workflow_rows.
    fn recovery_runs(
        api: &mut Github<'_, impl Commands>,
        repo: &str,
        path: &str,
    ) -> Result<Vec<Value>, String> {
        let mut pages = api.call(&[
            "api".into(),
            "--paginate".into(),
            "--slurp".into(),
            format!("repos/{repo}/{path}&per_page=100"),
        ])?;
        let source = super::PageSource::Recovery(pages[0]["total_count"].as_u64());
        super::workflow_rows(pages.as_array_mut().map(std::mem::take), source, take_page)
            .map_err(String::from)
    }

    // The CLI prints Python's insertion order. Serialize all field values through the
    // existing ASCII JSON encoder without re-sorting the object keys.
    // verus-boundary cb3c60c27ab0f24a5f538bc7dbc666ec57fec1f45dcf0f6274da96ea31d6a907 Collect command output and workflow history from the host.
    fn ordered(fields: &[(&str, &Value)]) -> Result<String, String> {
        let pairs = fields
            .iter()
            .map(|(key, value)| Ok(format!("\"{key}\": {}", sorted_json(value)?)))
            .collect::<Result<Vec<_>, String>>()?;
        Ok(format!("{{{}}}", pairs.join(", ")))
    }

    // verus-boundary fcc6425e78a8cba25d8ee8b80299d1cafe96bbcb161677f717a2abafd6e2ed82 Project GitHub fields for source and history selection, serialize the selected rows and perform notice and dispatch I/O.
    pub fn recover(
        commands: &mut impl Commands,
        repo: &str,
        n: u64,
        workflow: Option<&str>,
        stderr: &mut impl Write,
    ) -> Result<String, String> {
        use super::Recovery;
        let mut api = Github { commands };
        let pr = api.get(repo, &format!("pulls/{n}"))?;
        let revision = pr["merge_commit_sha"].as_str().unwrap_or("");
        check(
            super::recovery_merge(pr["merged"].as_bool(), revision.as_bytes()),
            &format!("PR #{n} has no completed merge"),
        )?;
        let rows = recovery_runs(
            &mut api,
            repo,
            &format!("actions/runs?event=dynamic&head_sha={revision}"),
        )?;
        let index = super::unique_recovery(rows.len(), |i| {
            let row = &rows[i];
            super::recovery_row(
                row["path"].as_str(),
                row["head_sha"].as_str(),
                row["conclusion"].as_str(),
                revision,
            )
        })
        .map_err(|count| {
            format!("expected one successful CodeQL run for {revision}, found {count}")
        })?;
        let source = &rows[index];
        let (run, number) =
            super::run_locator(source["id"].as_u64(), source["run_attempt"].as_u64())?;
        let attempt = format!("{run}/{number}");
        let selected = select_event(
            &mut api,
            repo,
            "workflow_dispatch",
            &json!({"inputs":{"codeql_attempt":attempt}}),
            None,
        )?
        .ok_or("recovery requires a landed dependency merge by GitHub Actions")?;
        super::recovery_target(
            selected["pr"].as_u64(),
            selected["sha"].as_str(),
            n,
            revision,
        )?;
        let landing = ordered(
            &["pr", "base", "head", "sha", "codeql_run", "codeql_attempt"]
                .map(|key| (key, &selected[key])),
        )?;
        let prefix = format!(
            "{{\"repository\": {}, \"landing\": {landing}, \"codeql_attempt\": \"{attempt}\"",
            sorted_json(&json!(repo))?
        );
        let title = format!("CodeQL {attempt}");
        let mut previous = Vec::new();
        if let Some(name) = workflow {
            let created = field(source, "created_at")?;
            let query = super::query_value(format!(">={created}").as_bytes());
            let history = recovery_runs(
                &mut api,
                repo,
                &format!("actions/workflows/{name}/runs?branch=dev&created={query}"),
            )?;
            for i in super::recovery_history(history.len(), &title, |i| {
                let run = &history[i];
                (run["display_title"].as_str(), run["event"].as_str())
            }) {
                let run = &history[i];
                previous.push(ordered(&[
                    ("url", &run["html_url"]),
                    ("attempt", &run["run_attempt"]),
                    ("status", &run["status"]),
                    ("conclusion", &run["conclusion"]),
                ])?);
            }
        }
        let name = workflow.unwrap_or_default();
        let quoted = sorted_json(&json!(name))?;
        match super::recovery_mode(workflow.is_some(), previous.len()) {
            Recovery::Identify => Ok(format!("{prefix}, \"outcome\": \"identified\"}}")),
            Recovery::Existing => Ok(format!(
                "{prefix}, \"outcome\": \"existing\", \"workflow\": {quoted}, \"runs\": [{}]}}",
                previous.join(", ")
            )),
            Recovery::Dispatch => {
                let receipt = super::dispatch_recovery(
                    stderr,
                    |writer| {
                        writeln!(writer, "Dispatching {repo}/{name} on dev for {title}")
                            .map_err(|e| e.to_string())?;
                        Ok(writer)
                    },
                    |writer| writer.flush().map_err(|e| e.to_string()),
                    || {
                        command(
                            api.commands,
                            "gh",
                            &[
                                "workflow",
                                "run",
                                name,
                                "--repo",
                                repo,
                                "--ref",
                                "dev",
                                "-f",
                                &format!("codeql_attempt={attempt}"),
                            ],
                        )
                    },
                )?;
                Ok(format!(
                    "{prefix}, \"outcome\": \"dispatched\", \"workflow\": {quoted}, \"receipt\": {}}}",
                    sorted_json(&json!(receipt))?
                ))
            }
        }
    }

    // verus-boundary ca63839ba370634c9fbf5428fd03c8963a99bd7e4a5601ae33b5efb1de656de5 Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn recovery_args(args: &[String]) -> Result<(&str, u64, Option<&str>), String> {
        let mut positionals = Vec::new();
        let mut workflow = None;
        let mut args = args.iter();
        let mut options = true;
        while let Some(arg) = args.next() {
            if options && arg == "--" {
                options = false;
            } else if options && arg == "--dispatch" {
                workflow = Some(
                    args.next()
                        .ok_or("argument --dispatch: expected one argument")?
                        .as_str(),
                );
            } else if options && arg.starts_with("--dispatch=") {
                workflow = Some(&arg[11..]);
            } else if options && arg.starts_with("--") {
                return Err(format!("unrecognized arguments: {arg}"));
            } else {
                positionals.push(arg.as_str());
            }
        }
        let (repo, raw) = match positionals.as_slice() {
            [] => return Err("the following arguments are required: repository, pr".into()),
            [_] => return Err("the following arguments are required: pr".into()),
            [repo, raw] => (*repo, *raw),
            [_, _, extra @ ..] => {
                return Err(format!("unrecognized arguments: {}", extra.join(" ")));
            }
        };
        let number = raw
            .trim()
            .parse::<i128>()
            .map_err(|_| format!("argument pr: invalid int value: '{raw}'"))?;
        use super::component;
        check(
            repo.split_once('/')
                .is_some_and(|(owner, name)| component(owner) && component(name))
                && number > 0
                && number <= u64::MAX as i128,
            "expected owner/repository and a positive PR number",
        )?;
        if let Some(value) = workflow {
            check(
                value.is_empty()
                    || value.rsplit_once('.').is_some_and(|(stem, ext)| {
                        component(stem) && matches!(ext, "yml" | "yaml")
                    }),
                "expected a workflow filename",
            )?;
        }
        Ok((repo, number as u64, workflow))
    }

    // verus-boundary 8177a20f0cdd78373f00a33ca202b6c4d3730f6978f30403bfad0a83919cbb76 Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn run_recovery(args: &[String]) -> Result<i32, String> {
        use crate::publication::content::component_commands;
        let (title, args) = match args {
            [flag, minor, rest @ ..] if flag == "--python-entry" => (
                if minor.parse::<usize>().is_ok_and(|minor| minor < 10) {
                    "optional arguments"
                } else {
                    "options"
                },
                rest,
            ),
            _ => ("options", args),
        };
        let usage = "usage: recover_landing.py [-h] [--dispatch WORKFLOW] repository pr";
        if args.iter().any(|a| a == "--help" || a == "-h") {
            println!(
                "{usage}\n\nRecover a deployed dependency landing workflow from a merged pull request.\n\npositional arguments:\n  repository           GitHub owner/repository\n  pr                   number of the merged dependency PR\n\n{title}:\n  -h, --help           show this help message and exit\n  --dispatch WORKFLOW  recover using the host workflow filename"
            );
            return Ok(0);
        }
        let (repo, pr, workflow) = match recovery_args(args) {
            Ok(valid) => valid,
            Err(message) => {
                eprintln!("{usage}\nrecover_landing.py: error: {message}");
                return Ok(2);
            }
        };
        let result = recover(
            &mut component_commands()?,
            repo,
            pr,
            workflow,
            &mut std::io::stderr(),
        )?;
        println!("{result}");
        Ok(0)
    }

    #[derive(Clone, Copy)]
    pub enum WorkflowGit<'a> {
        Prepare(Option<(&'a str, &'a Path)>),
        Bind(&'a str),
        Pin(&'a str, &'a str, &'a Path),
        Head,
    }

    // Bash command substitution drops all trailing line feeds but no spaces.
    use super::captured;

    // verus-boundary 2b224a1290d2968855829cce534f92d0eed533ab3e57c4757f26a3b1bb5a924e Read workflow source and extract pinned actions with action_pin_line.
    fn workflow_pins(bytes: &[u8], action: &str) -> Vec<String> {
        let marker = format!("uses: {action}@");
        let mut pins = Vec::new();
        for mut line in bytes.split(|b| *b == b'\n') {
            let whitespace = |byte: &u8| byte.is_ascii_whitespace() || *byte == 0x0b;
            while line.first().is_some_and(whitespace) {
                line = &line[1..];
            }
            while line.last().is_some_and(whitespace) {
                line = &line[..line.len() - 1];
            }
            if super::action_pin_line(line, marker.as_bytes()) {
                pins.push(String::from_utf8_lossy(&line[marker.len()..]).into_owned());
            }
        }
        pins
    }

    // verus-boundary e9d5c58f425dd5aaee78f7478da213813023cb0eaf59bac5bb5f17da4e513f16 Translate run_landing steps to Git and file IO, capture readbacks, and append the selected pin after success.
    pub fn workflow_git(
        commands: &mut impl Commands,
        candidate: &str,
        base: &str,
        operation: WorkflowGit<'_>,
    ) -> Result<i32, String> {
        use super::{LandingMode, LandingStep::*, PinDecision};
        let mut git = |args: &[&str]| {
            commands.execute(
                "git",
                &args.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
            )
        };
        let mode = match operation {
            WorkflowGit::Prepare(_) => LandingMode::Prepare,
            WorkflowGit::Bind(_) => LandingMode::Bind,
            WorkflowGit::Pin(..) => LandingMode::Pin,
            WorkflowGit::Head => LandingMode::Head,
        };
        let mut tip = Vec::new();
        let mut previous = Vec::new();
        let mut selected = Vec::new();
        let mut observe = |step| -> Result<(i32, Vec<u8>), String> {
            let reply = match step {
                Tip => git(&["rev-parse", "HEAD"])?,
                Ancestor => {
                    let revision = std::str::from_utf8(&tip).map_err(|e| e.to_string())?;
                    git(&["merge-base", "--is-ancestor", candidate, revision])?
                }
                Parent => git(&["rev-parse", &format!("{candidate}^1")])?,
                Export => {
                    let WorkflowGit::Prepare(Some((source, path))) = operation else {
                        unreachable!()
                    };
                    let mut file = fs::File::create(path).map_err(|e| e.to_string())?;
                    let result = git(&["show", source])?;
                    file.write_all(&result.stdout).map_err(|e| e.to_string())?;
                    result
                }
                Detach => git(&["checkout", "--detach", candidate])?,
                Head => git(&["rev-parse", "HEAD"])?,
                FirstParent => git(&["rev-parse", "HEAD^1"])?,
                Update => git(&["update-ref", "refs/heads/dev", base])?,
                Redirect => {
                    let WorkflowGit::Bind(pwd) = operation else {
                        unreachable!()
                    };
                    git(&["remote", "set-url", "origin", pwd])?
                }
                Old | New => {
                    let WorkflowGit::Pin(path, _, _) = operation else {
                        unreachable!()
                    };
                    let rev = if step == Old { "HEAD^1" } else { "HEAD" };
                    git(&["show", &format!("{rev}:{path}")])?
                }
            };
            if matches!(step, Ancestor | Detach | Update | Redirect) {
                std::io::stdout()
                    .write_all(&reply.stdout)
                    .map_err(|e| e.to_string())?;
            }
            let value = match step {
                Parent | Head | FirstParent => {
                    let mut bytes = reply.stdout;
                    bytes.truncate(captured(&bytes).len());
                    bytes
                }
                Tip => {
                    tip = reply.stdout;
                    tip.truncate(captured(&tip).len());
                    Vec::new()
                }
                Old | New => {
                    let WorkflowGit::Pin(_, action, _) = operation else {
                        unreachable!()
                    };
                    let pins = workflow_pins(&reply.stdout, action);
                    if step == Old {
                        previous = pins;
                    } else {
                        selected = pins;
                    }
                    Vec::new()
                }
                _ => Vec::new(),
            };
            Ok((reply.exit, value))
        };
        let status = super::run_landing(
            mode,
            matches!(operation, WorkflowGit::Prepare(Some(_))),
            candidate.as_bytes(),
            base.as_bytes(),
            &mut observe,
        )?;
        if status != 0 {
            return Ok(status);
        }
        if let WorkflowGit::Pin(_, _, output) = operation {
            match super::changed_action(previous == selected, selected.len()) {
                PinDecision::Skip => (),
                PinDecision::Reject => return Ok(1),
                PinDecision::Emit => {
                    let mut file = OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open(output)
                        .map_err(|e| e.to_string())?;
                    writeln!(file, "sha={candidate}\naction={}", selected[0])
                        .map_err(|e| e.to_string())?;
                }
            }
        }
        Ok(0)
    }

    // verus-boundary a619db0be2479c593a49a76698c761de6740d1ae0ebcf2c540a4e496a11d05de Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn run_workflow_git(args: &[String]) -> Result<i32, String> {
        let variable = |key: &str| std::env::var(key).map_err(|_| format!("missing {key}"));
        let candidate = variable("CANDIDATE")?;
        let base = if matches!(args,[flag] if flag=="--head") {
            String::new()
        } else {
            variable("BASE")?
        };
        let pwd;
        let output;
        let operation = match args {
            [flag] if flag == "--prepare" => WorkflowGit::Prepare(None),
            [flag, source, output] if flag == "--prepare" => {
                WorkflowGit::Prepare(Some((source, Path::new(output))))
            }
            [flag] if flag == "--bind" => {
                pwd = variable("PWD")?;
                WorkflowGit::Bind(&pwd)
            }
            [flag, path, action] if flag == "--pin" => {
                output = variable("GITHUB_OUTPUT")?;
                WorkflowGit::Pin(path, action, Path::new(&output))
            }
            [flag] if flag == "--head" => WorkflowGit::Head,
            _ => return Err("invalid dependency checkout arguments".into()),
        };
        workflow_git(
            &mut crate::publication::content::template_commands()?,
            &candidate,
            &base,
            operation,
        )
    }

    // verus-boundary 5e11a60948074af739528c127cac3aacb276982616061932f2a93a08f373afe9 Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn run_checkout(script: Option<&str>) -> Result<i32, String> {
        let candidate = std::env::var("CANDIDATE").map_err(|_| "missing CANDIDATE")?;
        let base = std::env::var("BASE").map_err(|_| "missing BASE")?;
        checkout(
            &mut crate::publication::content::component_commands()?,
            &candidate,
            &base,
        ).map_err(|message|{
            let Some(script)=script else {return message;};
            let line=match message.as_str(){
                "expected full commit IDs for the landed merge and first parent"=>9,
                "landed merge first parent differs from the selected base"=>14,
                "checkout did not reach the selected merge"=>17,
                _=>return message,
            };
            format!("Traceback (most recent call last):\n  File \"{script}\", line 21, in <module>\n    checkout(os.environ[\"CANDIDATE\"], os.environ[\"BASE\"])\n  File \"{script}\", line {line}, in checkout\n    raise ValueError(\"{message}\")\nValueError: {message}")
        })?;
        Ok(0)
    }

    // Preserve the original script locations only when invoked by that launcher.
    // verus-boundary 993d0a8d37f8f5afd22300e2e92da44b52b1819a9cb56dbdda403b1087c0603a Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn workflow_diagnostic(script: &str, style: &str, pull: bool, error: String) -> String {
        let line = super::landing_rejection(&error);
        if line == 0 {
            return error;
        }
        let mut out = String::from("Traceback (most recent call last):\n");
        let (text, strong, reset) = if style == "color" {
            ("\x1b[35m", "\x1b[1;35m", "\x1b[0m")
        } else {
            ("", "", "")
        };
        let mut frame = |line: usize, name: &str, code: &str| {
            out.push_str(&format!(
                "  File {text}\"{script}\"{reset}, line {text}{line}{reset}, in {text}{name}{reset}\n    {code}\n"
            ));
            if style == "ranges" && !code.starts_with("raise ") {
                let start = code.find(" = ").map_or(7, |n| n + 3);
                out.push_str(&format!(
                    "{}{}\n",
                    " ".repeat(start + 4),
                    "^".repeat(code.len() - start)
                ));
            }
        };
        let merge = matches!(line, 84 | 99);
        let name = if pull {
            frame(
                195,
                "<module>",
                r#"result = pr_check_landing(repository, sys.argv[2], event["workflow_run"], read, github_merge)"#,
            );
            if merge {
                frame(
                    164,
                    "pr_check_landing",
                    "result = verified_merge(repository, number, sha, pr, read)",
                );
            }
            "pr_check_landing"
        } else {
            frame(
                197,
                "<module>",
                r#"result = bind(repository, os.environ["GITHUB_EVENT_NAME"], event, read)"#,
            );
            if line == 29 {
                frame(178, "bind", "run = codeql_attempt(run_id, attempt, read)");
                "codeql_attempt"
            } else if matches!(line, 43 | 59) || merge {
                frame(181, "bind", "result = select(repository, run, read)");
                if merge {
                    frame(
                        61,
                        "select",
                        r#"return verified_merge(repository, number, sha, read(f"pulls/{number}"), read)"#,
                    );
                }
                "select"
            } else {
                "bind"
            }
        };
        frame(
            line,
            if merge { "verified_merge" } else { name },
            &format!("raise ValueError(\"{error}\")"),
        );
        format!("{out}{strong}ValueError{reset}: {text}{error}{reset}")
    }

    // verus-boundary 0a5fe8e8a5b128dc8bc5f073ccf4cf5713f89e306f33fcb647c705a0e907c916 Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn run_selector(args: &[String]) -> Result<(), String> {
        if let [flag, script, style, rest @ ..] = args {
            if flag == "--workflow-python-trace" {
                return selector(rest, false)
                    .map_err(|e| workflow_diagnostic(script, style, !rest.is_empty(), e));
            }
        }
        let (args, codeql_only) = match args {
            [flag, rest @ ..] if flag == "--workflow-entry" => (rest, false),
            [flag] if flag == "--codeql-only" => (&args[..0], true),
            _ => (args, false),
        };
        selector(args, codeql_only)
    }

    // verus-boundary 278f7d2443802815c4e3167ad0e3b58dffe545cf737300f3e3aaf60979ff7cb9 Decode workflow CLI arguments and preserve shell diagnostics and output.
    fn selector(args: &[String], codeql_only: bool) -> Result<(), String> {
        let env = |key| std::env::var(key).map_err(|_| format!("missing {key}"));
        let event_name = env("GITHUB_EVENT_NAME")?;
        let first = args.first().map_or("", String::as_str);
        let workflow = match super::landing_invocation(args.len(), first, &event_name) {
            super::LandingInvocation::Codeql => None,
            super::LandingInvocation::PullCheck => Some(args[1].as_str()),
            super::LandingInvocation::Invalid => {
                return Err("expected a workflow_run for --pr-check WORKFLOW_PATH".into());
            }
        };
        let mut commands = crate::publication::content::landing_commands()?;
        let mut source = EventSource {
            commands: &mut commands,
            authenticated: !codeql_only
                && std::env::var_os("GH_TOKEN").is_some_and(|v| !v.is_empty()),
        };
        let event = codec::json(&fs::read(env("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?)?;
        let selected = select_event(
            &mut source,
            &env("GITHUB_REPOSITORY")?,
            &event_name,
            &event,
            workflow,
        )?;
        let Some(value) = selected else {
            println!("{}", super::empty_landing_message(codeql_only));
            return Ok(());
        };
        println!("{}", sorted_json(&value)?);
        let mut output = OpenOptions::new()
            .create(true)
            .append(true)
            .open(env("GITHUB_OUTPUT")?)
            .map_err(|e| e.to_string())?;
        writeln!(
            output,
            "sha={}\nbase={}",
            field(&value, "sha")?,
            field(&value, "base")?
        )
        .map_err(|e| e.to_string())
    }

    // verus-boundary eefb385d6946ea2237eaa2e899078ce4e48f0670fb69aa47d97369ad9e362b66 Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn run() -> Result<(), Failure> {
        run_source(
            &mut NativeJudge,
            PlanSource::Template,
            crate::publication::content::roadmap_commands,
        )
    }

    /// Execute the source distribution command, including its external release judges.
    // verus-boundary d8eca660819938861d3f6b7d0de1a41b21f5f806798a8d5febbb926ed9f75829 Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn run_script(judge: &mut impl PlanJudge) -> Result<(), Failure> {
        run_source(
            judge,
            PlanSource::OriginalScript,
            crate::publication::content::roadmap_commands,
        )
    }

    /// A source invocation already has its caller's command boundary, including stderr and PATH.
    // verus-boundary b3e3f1707820dfd6d4fba6880102be2425a5b45979213ac8aaa6c62627293134 Decode workflow CLI arguments and preserve shell diagnostics and output.
    pub fn run_original(
        commands: impl Commands,
        judge: &mut impl PlanJudge,
    ) -> Result<(), Failure> {
        run_source(judge, PlanSource::OriginalScript, || Ok(commands))
    }

    // verus-boundary 1270552011b2a21005b56288e31f5256719f7248290314302c042019e7e72dcc Decode workflow CLI arguments and preserve shell diagnostics and output.
    fn run_source<C: Commands>(
        judge: &mut impl PlanJudge,
        source: PlanSource,
        commands: impl FnOnce() -> Result<C, String>,
    ) -> Result<(), Failure> {
        let repository = env("GITHUB_REPOSITORY").map_err(|e| e.at("plan.repository"))?;
        let path = env("GITHUB_EVENT_PATH").map_err(|e| e.at("plan.event_path"))?;
        let event = read_json(Path::new(&path)).map_err(Failure::event_input)?;
        let mut commands = commands()?;
        let result = Github {
            commands: &mut commands,
        }
        .select(
            &repository,
            &event,
            &env("GITHUB_EVENT_NAME").map_err(|e| e.at("plan.event_name"))?,
            &env("GITHUB_SHA").map_err(|e| e.at("plan.workflow_sha"))?,
            None,
            judge,
            source,
        )
        .map_err(|e| e.at("plan.call"))?;
        result.write_to(std::io::stdout().lock(), || {
            env("GITHUB_OUTPUT")
                .map(Into::into)
                .map_err(|e| e.at("plan.output_variable"))
        })
    }
}
