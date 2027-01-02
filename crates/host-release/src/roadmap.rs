//! Pure decisions consumed by the generated GitHub issue-roadmap workflow.
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

fn has_publication(draft: bool, has_date: bool) -> (keep: bool)
    ensures keep == (!draft && has_date),
{ !draft && has_date }

pub fn published(draft: bool, date: &str) -> (keep: bool)
    ensures keep == (!draft && date@.len() > 0),
{ has_publication(draft, !date.is_empty()) }

/// GitHub supplies UTC publication timestamps in a fixed ISO 8601 representation.
pub open spec fn later(a: Seq<u8>, b: Seq<u8>, i: int) -> bool
    decreases (a.len() - i) as nat,
{
    if i < 0 || i >= a.len() { false }
    else if i >= b.len() || a[i] > b[i] { true }
    else { a[i] == b[i] && later(a, b, i + 1) }
}

fn newer_stamp(a: &[u8], b: &[u8]) -> (yes: bool)
    ensures yes == later(a@, b@, 0),
{
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len(), later(a@, b@, 0) == later(a@, b@, i as int),
        decreases a.len() - i,
    {
        if i >= b.len() || a[i] != b[i] { return i >= b.len() || a[i] > b[i]; }
        i += 1;
    }
    false
}

#[derive(Clone, Copy)]
pub struct ReleaseFacts<'a> {
    pub tag: &'a [u8],
    pub date: &'a [u8],
    pub draft: bool,
    pub preview: bool,
}

#[derive(Clone, Copy)]
pub enum Selection<'a> {
    Newest,
    Final(&'a [u8]),
    Preview(&'a [u8]),
}

pub open spec fn eligible(r: ReleaseFacts, kind: Selection) -> bool {
    !r.draft && r.date@.len() > 0 && match kind {
        Selection::Newest => true,
        Selection::Final(tag) => !r.preview && r.tag@ == tag@,
        Selection::Preview(tag) => r.preview && tag.len() < r.tag.len()
            && marker_at(r.tag@, tag@, 0) && r.tag@[tag.len() as int] == 45,
    }
}

fn accepts(r: ReleaseFacts, kind: Selection) -> (ok: bool)
    ensures ok == eligible(r, kind),
{
    if !has_publication(r.draft, !r.date.is_empty()) { return false; }
    match kind {
        Selection::Newest => true,
        Selection::Final(tag) => {
            if r.preview || r.tag.len() != tag.len() { return false; }
            let same = matches_at(r.tag, tag, 0);
            assert(r.tag@.subrange(0, tag.len() as int) =~= r.tag@);
            same
        },
        Selection::Preview(tag) => r.preview && tag.len() < r.tag.len()
            && matches_at(r.tag, tag, 0) && r.tag[tag.len()] == 45u8,
    }
}

// The stable tag map uses the last identical final. Newest/preview retain the
// first occurrence on a tied publication timestamp, including across API pages.
pub open spec fn choice(rows: Seq<ReleaseFacts>, kind: Selection, n: nat) -> Option<usize>
    decreases n,
{
    if n == 0 { None } else {
        let i = (n - 1) as int;
        let prev = choice(rows, kind, (n - 1) as nat);
        if eligible(rows[i], kind) && match prev {
            None => true,
            Some(k) => kind is Final || later(rows[i].date@, rows[k as int].date@, 0),
        } { Some(i as usize) } else { prev }
    }
}

pub fn select_release(rows: &[ReleaseFacts], kind: Selection) -> (best: Option<usize>)
    ensures best == choice(rows@, kind, rows.len() as nat),
            best.is_some() ==> best.unwrap() < rows.len(),
{
    let mut best: Option<usize> = None;
    for i in 0..rows.len()
        invariant best == choice(rows@, kind, i as nat),
                  best.is_some() ==> best.unwrap() < i,
    {
        let row = rows[i];
        let preferred = accepts(row, kind) && match best {
            None => true,
            Some(k) => matches!(kind, Selection::Final(_))
                || newer_stamp(row.date, rows[k].date),
        };
        if preferred { best = Some(i); }
        assert(best == choice(rows@, kind, (i+1) as nat));
    }
    best
}

pub fn event_or_newest<'a>(event: Option<&'a str>, newest: Option<&'a str>) -> (tag: Option<&'a str>)
    ensures tag == match event { Some(s) if s@.len() > 0 => event, _ => newest },
{
    match event { Some(s) if !s.is_empty() => Some(s), _ => newest }
}

pub fn unassigned_issue(pull: bool, state: &str, has_milestone: bool) -> (assign: bool)
    ensures assign == (!pull && state@ == "open"@ && !has_milestone),
{ !pull && str::eq(state, "open") && !has_milestone }

pub fn issue_destination<'a>(target: Option<&'a str>, final_index: Option<usize>) -> (title: &'a str)
    ensures title@ == match (target, final_index) {
        (Some(planned), None) => planned@,
        _ => "Backlog"@,
    },
{
    match (target, final_index) {
        (Some(planned), None) => planned,
        _ => "Backlog",
    }
}

/// The adapter splits the optional leading v and the three decimal components.
pub fn managed_title(prefixed: bool, parts: &[&str]) -> (valid: bool)
    ensures valid == (prefixed && parts.len() == 3
        && forall|i:int| 0 <= i < parts.len() ==> super::delivery::decimal(parts@[i].spec_bytes(), true)),
{ prefixed && super::delivery::version_numbers(parts) }

pub fn refresh_milestone(managed: bool, stable: Option<usize>, preview: Option<usize>) -> (refresh: bool)
    ensures refresh == (managed && (stable.is_some() || preview.is_some())),
{ managed && (stable.is_some() || preview.is_some()) }

pub fn changed_milestone(original: &str, description: &str, current: &str, desired: &str) -> (update: bool)
    ensures update == (original@ != description@ || current@ != desired@),
{ !super::same_text(original, description) || !super::same_text(current, desired) }

/// A release event may need the same title as the planned version.
pub fn ensure_released<'a>(valid: bool, released: &'a str, planned: Option<&str>) -> (title: Option<&'a str>)
    ensures title == (if valid && !(planned.is_some() && planned.unwrap()@ == released@) {
        Some(released)
    } else { None }),
{
    if !valid { return None; }
    if let Some(target) = planned {
        if super::same_text(released, target) { return None; }
    }
    Some(released)
}

/// Assign a GitHub issue to the returned milestone. An existing title skips creation.
pub fn existing_milestone(titles: &[&str], title: &str) -> (index: Option<usize>)
    ensures
        index.is_some() ==> index.unwrap() < titles.len() && titles@[index.unwrap() as int]@ == title@,
        index.is_some() ==> forall|i:int| 0 <= i < index.unwrap() ==> titles@[i]@ != title@,
        index.is_none() ==> forall|i:int| 0 <= i < titles.len() ==> titles@[i]@ != title@,
{
    for i in 0..titles.len()
        invariant forall|j:int| 0 <= j < i ==> titles@[j]@ != title@,
    {
        if super::same_text(titles[i], title) { return Some(i); }
    }
    None
}

pub fn milestone_state(final_release: bool, open_issues: u64) -> (state: &'static str)
    ensures state@ == (if final_release && open_issues == 0 { "closed"@ } else { "open"@ }),
{ if final_release && open_issues == 0 { "closed" } else { "open" } }

pub fn owns_failure(pull: bool, login: &str, body: &[u8], marker: &[u8]) -> (owned: bool)
    ensures owned == (!pull && login@ == "github-actions[bot]"@ &&
        marker.len() > 0 && marker.len() <= body.len() && body@.take(marker.len() as int) == marker@),
{
    if pull || !str::eq(login,"github-actions[bot]") || marker.len() == 0 || body.len() < marker.len() {
        return false;
    }
    let mut i = 0;
    while i < marker.len()
        invariant i <= marker.len() <= body.len(),
            forall|j:int| 0 <= j < i ==> body@[j] == marker@[j],
        decreases marker.len() - i,
    {
        if body[i] != marker[i] {
            assert(body@.take(marker.len() as int)[i as int] != marker@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(body@.take(marker.len() as int) =~= marker@);
    true
}

pub open spec fn marker_at(text: Seq<u8>, marker: Seq<u8>, index: int) -> bool {
    0 <= index && index + marker.len() <= text.len()
        && text.subrange(index, index + marker.len()) == marker
}

pub open spec fn first_at(text: Seq<u8>, marker: Seq<u8>, index: int) -> bool {
    marker_at(text, marker, index)
        && forall|earlier: int| 0 <= earlier < index ==> !marker_at(text, marker, earlier)
}

fn matches_at(text: &[u8], marker: &[u8], index: usize) -> (found: bool)
    requires index <= text.len(), marker.len() <= text.len() - index,
    ensures found == marker_at(text@, marker@, index as int),
{
    let mut offset = 0;
    while offset < marker.len()
        invariant offset <= marker.len(), index <= text.len(), marker.len() <= text.len() - index,
            forall|j: int| 0 <= j < offset ==> text@[index + j] == marker@[j],
        decreases marker.len() - offset,
    {
        if text[index + offset] != marker[offset] {
            assert(text@.subrange(index as int, index + marker.len())[offset as int] != marker@[offset as int]);
            return false;
        }
        offset += 1;
    }
    assert(text@.subrange(index as int, index + marker.len()) =~= marker@);
    true
}

pub(crate) fn first_marker(text: &[u8], marker: &[u8]) -> (found: Option<usize>)
    requires marker.len() > 0,
    ensures
        found.is_some() ==> first_at(text@, marker@, found.unwrap() as int),
        found.is_none() ==> forall|i: int| !marker_at(text@, marker@, i),
{
    let mut index = 0;
    while index <= text.len() && marker.len() <= text.len() - index
        invariant index <= text.len(), marker.len() > 0,
            forall|i: int| 0 <= i < index ==> !marker_at(text@, marker@, i),
        decreases text.len() - index,
    {
        if matches_at(text, marker, index) { return Some(index); }
        index += 1;
    }
    None
}

/// Keep a recovery message already present anywhere in the original issue.
pub fn recovery_body(original: &[u8], recovery: &[u8]) -> (body: Vec<u8>)
    requires recovery.len() > 0,
    ensures body@ == (if exists|i:int| marker_at(original@,recovery@,i) { original@ }
        else { original@ + seq![10u8,10u8] + recovery@ }),
{
    let mut body = vstd::slice::slice_to_vec(original);
    if first_marker(original, recovery).is_none() {
        body.push(10u8);
        body.push(10u8);
        assert(body@ =~= original@ + seq![10u8,10u8]);
        body.extend_from_slice(recovery);
    }
    body
}

/// Replace the first ordered pair. A lone or reversed first marker is invalid.
pub fn release_block(text: &[u8], begin: &[u8], end: &[u8], block: &[u8]) -> (result: Option<Vec<u8>>)
    requires begin.len() > 0, end.len() > 0,
    ensures
        !(exists|i:int| marker_at(text@,begin@,i)) && !(exists|i:int| marker_at(text@,end@,i)) ==>
            result.is_some() && result.unwrap()@ ==
                (if text.len() == 0 { block@ } else { text@ + seq![10u8, 10u8] + block@ }),
        forall|b:int, e:int| #[trigger] first_at(text@,begin@,b) && #[trigger] first_at(text@,end@,e) ==>
            (result.is_some() == (b <= e) && (b <= e ==> result.unwrap()@ ==
                text@.take(b) + block@ + text@.skip(e + end.len()))),
        ((exists|i:int| marker_at(text@,begin@,i)) != (exists|i:int| marker_at(text@,end@,i)))
            ==> result.is_none(),
{
    let mut output = Vec::new();
    match (first_marker(text, begin), first_marker(text, end)) {
        (None, None) => {
            if text.len() > 0 {
                output.extend_from_slice(text);
                output.push(10u8);
                output.push(10u8);
                assert(output@ =~= text@ + seq![10u8, 10u8]);
            }
            output.extend_from_slice(block);
        }
        (Some(b), Some(e)) if b <= e => {
            assert(first_at(text@,end@,e as int));
            assert(e + end.len() <= text.len());
            output.extend_from_slice(slice_subrange(text, 0, b));
            output.extend_from_slice(block);
            output.extend_from_slice(slice_subrange(text, e + end.len(), text.len()));
            assert(output@ =~= text@.take(b as int) + block@ + text@.skip(e + end.len()));
        }
        _ => return None,
    }
    Some(output)
}

#[cfg_attr(not(verus_keep_ghost), derive(Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub enum IssueAction { None, Close, Reopen, Create }

pub enum ReleaseResult { Success, Failure, Unrelated }

#[derive(Clone, Copy)]
pub enum LabelStep { Lookup, Post, Recheck }

pub enum LabelResponse { Present, Create, ReadAgain, Fail }

pub fn label_response(step: LabelStep, exit: i32, http: u16) -> (response: LabelResponse)
    ensures
        (response is Present) == (exit == 0 && 200 <= http < 300),
        (response is Create) == ((step is Lookup) && exit == 1 && http == 404),
        (response is ReadAgain) == ((step is Post) && exit == 1 && http == 422),
        (response is Fail) == !(response is Present || response is Create || response is ReadAgain),
{
    if exit == 0 && 200 <= http && http < 300 { LabelResponse::Present }
    else if matches!(step, LabelStep::Lookup) && exit == 1 && http == 404 { LabelResponse::Create }
    else if matches!(step, LabelStep::Post) && exit == 1 && http == 422 { LabelResponse::ReadAgain }
    else { LabelResponse::Fail }
}

pub fn release_result(status: &str, conclusion: &str) -> (result: ReleaseResult)
    ensures
        (result is Success) == (status@ == "completed"@ && conclusion@ == "success"@),
        (result is Failure) == (status@ == "completed"@ && (conclusion@ == "failure"@ || conclusion@ == "timed_out"@)),
{
    proof {
        reveal_strlit("success"); reveal_strlit("failure"); reveal_strlit("timed_out");
        assert("success"@[0] != "failure"@[0]);
        assert("success"@.len() != "timed_out"@.len());
    }
    if !str::eq(status, "completed") { return ReleaseResult::Unrelated; }
    if str::eq(conclusion, "success") { return ReleaseResult::Success; }
    if str::eq(conclusion, "failure") || str::eq(conclusion, "timed_out") {
        return ReleaseResult::Failure;
    }
    ReleaseResult::Unrelated
}

/// A failed or timed-out release owns one issue across all attempts of the same run.
pub fn release_issue(
    status: &str, conclusion: &str, issue: Option<&str>, reason: &str,
) -> (action: IssueAction)
    ensures
        (action is Close) == (status@ == "completed"@ && conclusion@ == "success"@
            && issue is Some && issue.unwrap()@ == "open"@),
        (action is Create) == (status@ == "completed"@ && (conclusion@ == "failure"@ || conclusion@ == "timed_out"@)
            && issue is None),
        (action is Reopen) == (status@ == "completed"@ && (conclusion@ == "failure"@ || conclusion@ == "timed_out"@)
            && issue is Some && issue.unwrap()@ == "closed"@ && reason@ != "not_planned"@),
{
    match release_result(status, conclusion) {
        ReleaseResult::Success => {
            if let Some(state) = issue {
                if str::eq(state, "open") { return IssueAction::Close; }
            }
        }
        ReleaseResult::Failure => match issue {
            None => return IssueAction::Create,
            Some(state) if str::eq(state, "closed") && !str::eq(reason, "not_planned") => return IssueAction::Reopen,
            _ => (),
        },
        ReleaseResult::Unrelated => (),
    }
    IssueAction::None
}

/// A missing plan selects the existing release-only path. Other open and
/// parse errors stop reconciliation before the client is constructed.
pub(crate) fn reconcile_plan<F,V,R,D>(opened:Result<Option<F>,String>, read:R, dispatch:D)
    -> (out:Result<(),String>)
    where R:FnOnce(F)->Result<Option<V>,String>, D:FnOnce(Option<V>)->Result<(),String>,
    requires
        opened is Ok && opened->Ok_0 is None ==> dispatch.requires((None,)),
        opened is Ok && opened->Ok_0 is Some ==> read.requires((opened->Ok_0->Some_0,)),
        forall|v:Option<V>| opened is Ok && opened->Ok_0 is Some
            && #[trigger] read.ensures((opened->Ok_0->Some_0,),Ok(v))
            ==> dispatch.requires((v,)),
    ensures match opened {
        Err(e) => out == Err(e),
        Ok(None) => dispatch.ensures((None,),out),
        Ok(Some(file)) => (out matches Err(e) && read.ensures((file,),Err(e)))
            || exists|v:Option<V>| #[trigger] read.ensures((file,),Ok(v)) && dispatch.ensures((v,),out),
    },
{
    match opened? {
        None => dispatch(None),
        Some(file) => {
            let parsed = read(file);
            assert(read.ensures((file,),parsed));
            let plan = parsed?;
            assert(read.ensures((file,),Ok(plan)));
            let result = dispatch(plan);
            assert(dispatch.ensures((plan,),result));
            result
        }
    }
}

/// Both clients request releases before milestones. Preserve the session returned
/// by each successful read, including any Octokit result references.
pub(crate) fn read_catalog<C, T, R>(client: C, read: R) -> (out: Result<(C, T, T), String>)
    where R: Fn(C, Method) -> Result<(C, T), String>,
    requires
        read.requires((client, Method::Releases)),
        forall|next:C, rows:T| #[trigger] read.ensures((client, Method::Releases), Ok((next, rows)))
            ==> read.requires((next, Method::Milestones)),
    ensures
        (out matches Err(e) && read.ensures((client, Method::Releases), Err(e)))
        || exists|next:C, rows:T| #[trigger] read.ensures((client, Method::Releases), Ok((next, rows)))
            && match out {
                Err(e) => read.ensures((next, Method::Milestones), Err(e)),
                Ok((last, releases, milestones)) => releases == rows
                    && read.ensures((next, Method::Milestones), Ok((last, milestones))),
            },
{
    let first = read(client, Method::Releases);
    assert(read.ensures((client, Method::Releases), first));
    let (next, releases) = first?;
    assert(read.ensures((client, Method::Releases), Ok((next, releases))));
    let second = read(next, Method::Milestones);
    assert(read.ensures((next, Method::Milestones), second));
    let (last, milestones) = second?;
    Ok((last, releases, milestones))
}

/// Even an empty list may require milestone writes. A failed list or a
/// malformed issue, however, must never be interpreted as an empty list.
pub(crate) fn reconcile_issues<C, T, I, R, D, W>(client: C, read: R, decode: D, write: W)
    -> (out: Result<(), String>)
    where R: FnOnce(C, Method) -> Result<(C, T), String>,
          D: FnOnce(C, T) -> Result<(C, Vec<I>), String>,
          W: FnOnce(C, Vec<I>) -> Result<(), String>,
    requires
        read.requires((client, Method::OpenIssues)),
        forall|next:C, raw:T| read.ensures((client, Method::OpenIssues), Ok((next, raw)))
            ==> #[trigger] decode.requires((next, raw)),
        forall|next:C, raw:T, last:C, rows:Vec<I>|
            #[trigger] read.ensures((client, Method::OpenIssues), Ok((next, raw)))
            && #[trigger] decode.ensures((next, raw), Ok((last, rows)))
            ==> write.requires((last, rows)),
    ensures
        (out matches Err(e) && read.ensures((client, Method::OpenIssues), Err(e)))
        || exists|next:C, raw:T| #[trigger] read.ensures((client, Method::OpenIssues), Ok((next, raw)))
            && ((out matches Err(e) && decode.ensures((next, raw), Err(e)))
                || exists|last:C, rows:Vec<I>| #[trigger] decode.ensures((next, raw), Ok((last, rows)))
                    && write.ensures((last, rows), out)),
{
    let listed = read(client, Method::OpenIssues);
    assert(read.ensures((client, Method::OpenIssues), listed));
    let (next, raw) = listed?;
    assert(read.ensures((client, Method::OpenIssues), Ok((next, raw))));
    let parsed = decode(next, raw);
    assert(decode.ensures((next, raw), parsed));
    let (last, rows) = parsed?;
    assert(decode.ensures((next, raw), Ok((last, rows))));
    write(last, rows)
}

/// A failed milestone lookup or creation leaves the issue untouched. The
/// returned milestone belongs in the body, never in the issue path.
pub(crate) fn assign_issue<T, W>(issue: u64, milestone: Result<u64, String>, update: W)
    -> (out: Result<T, String>)
    where W: FnOnce(Method, u64) -> Result<T, String>,
    requires milestone is Ok ==> update.requires((Method::UpdateIssue(issue), milestone->Ok_0)),
    ensures match milestone {
        Err(e) => out == Err(e),
        Ok(number) => update.ensures((Method::UpdateIssue(issue), number), out),
    },
{
    let number = milestone?;
    update(Method::UpdateIssue(issue), number)
}

fn version_title(version: &str) -> (title: String)
    ensures title@ == "v"@ + version@,
{
    let mut title = "v".to_string();
    title.push_str(version);
    title
}

/// A fixed floor bypasses both template commands. A rolling floor uses
/// the latest stable release from this same catalog before computing next.
pub(crate) fn version_target<'a, C, L, N>(client: C, floor: Option<&'a str>, rolling: bool,
    latest: L, next: N) -> (out: Result<(C, Option<String>), String>)
    where L: FnOnce(C, &'static str) -> Result<(C, Option<String>), String>,
          N: FnOnce(C, &'static str, &'a str, Option<String>) -> Result<(C, String), String>,
    requires
        floor is Some && rolling ==> latest.requires((client, "template-latest-stable-v1")),
        forall|after:C, tag:Option<String>| floor is Some && rolling
            && #[trigger] latest.ensures((client, "template-latest-stable-v1"), Ok((after, tag)))
            ==> next.requires((after, "template-next-version-v1", floor.unwrap(), tag)),
    ensures match floor {
        None => out == Ok((client, None)),
        Some(base) if !rolling => out matches Ok((c, Some(title))) && c == client && title@ == "v"@ + base@,
        Some(base) =>
            (out matches Err(e) && latest.ensures((client, "template-latest-stable-v1"), Err(e)))
            || exists|after:C, tag:Option<String>|
                #[trigger] latest.ensures((client, "template-latest-stable-v1"), Ok((after, tag)))
                && match out {
                    Err(e) => next.ensures((after, "template-next-version-v1", base, tag), Err(e)),
                    Ok((c, target)) => target is Some && exists|v:String|
                        #[trigger] next.ensures((after, "template-next-version-v1", base, tag), Ok((c, v)))
                        && target.unwrap()@ == "v"@ + v@,
                },
    },
{
    let Some(base) = floor else { return Ok((client, None)); };
    if !rolling { return Ok((client, Some(version_title(base)))); }
    let observed = latest(client, "template-latest-stable-v1");
    assert(latest.ensures((client, "template-latest-stable-v1"), observed));
    let (after, tag) = observed?;
    assert(latest.ensures((client, "template-latest-stable-v1"), Ok((after, tag))));
    let computed = next(after, "template-next-version-v1", base, tag);
    assert(next.ensures((after, "template-next-version-v1", base, tag), computed));
    let (last, version) = computed?;
    assert(next.ensures((after, "template-next-version-v1", base, tag), Ok((last, version))));
    let result: Result<(C, Option<String>), String> = Ok((last, Some(version_title(&version))));
    proof {
        let answer = result->Ok_0;
        assert(next.ensures((after, "template-next-version-v1", base, tag), Ok((answer.0, version))));
        assert(exists|v:String| #[trigger] next.ensures((after, "template-next-version-v1", base, tag), Ok((answer.0, v)))
            && answer.1.unwrap()@ == "v"@ + v@);
    }
    result
}

/// The release links and milestone titles belong to roadmap-v1 even if
/// the very same release rows were valid input to latest-stable.
pub(crate) fn decode_catalog<C, V, T, M, R, D>(client: C, releases: V, milestones: V, links: R, titles: D)
    -> (out: Result<(C, T, M), String>)
    where R: FnOnce(C, &'static str, V) -> Result<(C, T), String>,
          D: FnOnce(C, &'static str, V) -> Result<(C, M), String>,
    requires
        links.requires((client, "roadmap-v1", releases)),
        forall|next:C, rows:T| #[trigger] links.ensures((client, "roadmap-v1", releases), Ok((next, rows)))
            ==> titles.requires((next, "roadmap-v1", milestones)),
    ensures
        (out matches Err(e) && links.ensures((client, "roadmap-v1", releases), Err(e)))
        || exists|next:C, rows:T| #[trigger] links.ensures((client, "roadmap-v1", releases), Ok((next, rows)))
            && match out {
                Err(e) => titles.ensures((next, "roadmap-v1", milestones), Err(e)),
                Ok((last, facts, known)) => facts == rows
                    && titles.ensures((next, "roadmap-v1", milestones), Ok((last, known))),
            },
{
    let decoded = links(client, "roadmap-v1", releases);
    assert(links.ensures((client, "roadmap-v1", releases), decoded));
    let (next, facts) = decoded?;
    assert(links.ensures((client, "roadmap-v1", releases), Ok((next, facts))));
    let parsed = titles(next, "roadmap-v1", milestones);
    assert(titles.ensures((next, "roadmap-v1", milestones), parsed));
    let (last, known) = parsed?;
    Ok((last, facts, known))
}

#[verifier::prophetic]
pub(crate) open spec fn visited<C, T, F>(first: C, rows: Seq<T>, step: F, path: Seq<C>,
    count: nat, last: C) -> bool
    where F: Fn(C, &T) -> Result<C, String>,
{
    count <= rows.len() && path.len() == count + 1 && path[0] == first
        && path[count as int] == last && forall|i:int| 0 <= i < count ==>
            #[trigger] step.ensures((path[i], &rows[i]), Ok(path[i+1]))
}

#[verifier::prophetic]
pub(crate) open spec fn stage_result<C, T, F>(first: C, rows: Seq<T>, step: F, result: Result<C, String>) -> bool
    where F: Fn(C, &T) -> Result<C, String>,
{
    match result {
        Ok(last) => exists|path:Seq<C>| #[trigger] visited(first, rows, step, path, rows.len(), last),
        Err(e) => exists|path:Seq<C>, i:nat, prev:C| i < rows.len()
            && #[trigger] visited(first, rows, step, path, i, prev)
            && step.ensures((prev, &rows[i as int]), Err(e)),
    }
}

/// Each callback receives the session left by the preceding row. On error,
/// return that row's failure without starting the suffix.
pub(crate) fn visit<C, T, F>(first: C, rows: &[T], step: F) -> (out: Result<C, String>)
    where F: Fn(C, &T) -> Result<C, String>,
    requires forall|c:C, row:&T| step.requires((c, row)),
    ensures stage_result(first, rows@, step, out),
{
    let mut session = first;
    let mut i = 0usize;
    let ghost mut path = seq![first];
    while i < rows.len()
        invariant
            i <= rows.len(), visited(first, rows@, step, path, i as nat, session),
            forall|c:C, row:&T| step.requires((c, row)),
        decreases rows.len() - i,
    {
        let ghost prev = session;
        let observed = step(session, &rows[i]);
        assert(step.ensures((prev, &rows[i as int]), observed));
        let next = match observed {
            Err(e) => {
                assert(step.ensures((prev, &rows[i as int]), Err(e)));
                return Err(e);
            }
            Ok(next) => next,
        };
        assert(step.ensures((prev, &rows[i as int]), Ok(next)));
        proof {
            let more = path.push(next);
            assert forall|j:int| 0 <= j <= i implies
                #[trigger] step.ensures((more[j], &rows[j]), Ok(more[j+1])) by {
                if j < i { assert(step.ensures((path[j], &rows[j]), Ok(path[j+1]))); }
            }
            path = more;
        }
        session = next;
        i += 1;
    }
    let result: Result<C, String> = Ok(session);
    assert(visited(first, rows@, step, path, rows@.len(), result->Ok_0));
    assert(exists|p:Seq<C>| #[trigger] visited(first, rows@, step, p, rows@.len(), result->Ok_0));
    assert(stage_result(first, rows@, step, result));
    result
}

/// Assign first, then ensure planned and released titles. Refresh the resulting
/// collection, including milestones created by either preceding phase.
pub(crate) fn maintain<C, I, M, A, E, R>(
    initial: (C, Vec<M>), issues: &[I], titles: &[&str], assign: A, ensure: E, refresh: R,
) -> (out: Result<C, String>)
    where A: Fn((C, Vec<M>), &I) -> Result<(C, Vec<M>), String>,
          E: Fn((C, Vec<M>), &&str) -> Result<(C, Vec<M>), String>,
          R: Fn(C, &M) -> Result<C, String>,
    requires
        forall|c:(C, Vec<M>), row:&I| assign.requires((c, row)),
        forall|c:(C, Vec<M>), title:&&str| ensure.requires((c, title)),
        forall|c:C, row:&M| refresh.requires((c, row)),
    ensures
        (out matches Err(e) && stage_result(initial, issues@, assign, Err(e)))
        || exists|assigned:(C, Vec<M>)| #[trigger] stage_result(initial, issues@, assign, Ok(assigned))
            && ((out matches Err(e) && stage_result(assigned, titles@, ensure, Err(e)))
                || exists|ready:(C, Vec<M>)| #[trigger] stage_result(assigned, titles@, ensure, Ok(ready))
                    && stage_result(ready.0, ready.1@, refresh, out)),
{
    let assigned = visit(initial, issues, assign)?;
    assert(stage_result(initial, issues@, assign, Ok(assigned)));
    let ready = visit(assigned, titles, ensure)?;
    assert(stage_result(assigned, titles@, ensure, Ok(ready)));
    visit(ready.0, ready.1.as_slice(), refresh)
}

fn release_lines(preview: Option<usize>, stable: Option<usize>, english: bool)
    -> (lines: [(Option<usize>, &'static str); 2])
    ensures lines[0].0 == preview && lines[1].0 == stable,
        lines[0].1@ == (if english { "Prerelease"@ } else { "测试版"@ }),
        lines[1].1@ == (if english { "Stable release"@ } else { "正式版"@ }),
{
    [(preview, if english { "Prerelease" } else { "测试版" }),
     (stable, if english { "Stable release" } else { "正式版" })]
}

/// Refresh the milestone returned by GET, only when the description or
/// computed state differs. Do not lose an update rejection.
pub(crate) fn refresh_if_changed<'a, W>(number: u64, stable: bool, open: u64, original: &str,
    description: &'a str, state: &str, update: W) -> (out: Result<(), String>)
    where W: FnOnce(Method, &'static str, &'a str) -> Result<(), String>,
    requires
        forall|desired:&'static str| desired@ == (if stable && open == 0 { "closed"@ } else { "open"@ })
            && (original@ != description@ || state@ != desired@)
            ==> update.requires((Method::UpdateMilestone(number), desired, description)),
    ensures
        if original@ == description@ && state@ == (if stable && open == 0 { "closed"@ } else { "open"@ }) {
            out == Ok(())
        } else {
            exists|desired:&'static str| desired@ == (if stable && open == 0 { "closed"@ } else { "open"@ })
                && #[trigger] update.ensures((Method::UpdateMilestone(number), desired, description), out)
        },
{
    let desired = milestone_state(stable, open);
    if !changed_milestone(original, description, state, desired) {
        return Ok(());
    }
    let written = update(Method::UpdateMilestone(number), desired, description);
    assert(update.ensures((Method::UpdateMilestone(number), desired, description), written));
    written
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "operation", rename_all = "kebab-case", deny_unknown_fields)]
enum Query {
    RollingPlan {
        plan: Option<serde_json::Value>,
    },
    Published {
        releases: Vec<Release>,
    },
    ReleaseSelection {
        releases: Vec<MilestoneRelease>,
        event_tag: Option<String>,
        target: Option<String>,
        milestones: Vec<String>,
        #[serde(default)]
        reconcile: bool,
    },
    Unassigned {
        issues: Vec<Issue>,
    },
    Milestone {
        final_release: bool,
        open_issues: u64,
    },
    MilestoneUpdate {
        milestone: u64,
        original: String,
        lines: Vec<String>,
        state: String,
        final_release: bool,
        open_issues: u64,
    },
    RecoveryBody {
        original: String,
        recovery: String,
    },
    ReleaseBlock {
        milestone: u64,
        original: String,
        lines: Vec<String>,
    },
    ReleaseRun {
        status: String,
        conclusion: Option<String>,
    },
    ReleaseIssue {
        status: String,
        conclusion: String,
        run_id: u64,
        issues: Vec<Issue>,
    },
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Release {
    draft: bool,
    published_at: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct MilestoneRelease {
    tag_name: String,
    draft: bool,
    #[serde(default)]
    prerelease: bool,
    published_at: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct ReleaseIndices {
    #[serde(rename = "final")]
    final_release: Option<usize>,
    preview: Option<usize>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct User {
    login: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Issue {
    number: u64,
    state: String,
    state_reason: Option<String>,
    pull_request: Option<serde_json::Value>,
    milestone: Option<serde_json::Value>,
    user: Option<User>,
    body: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 28a21d4ab6b472dc3fb0317546dc0a22a9e6d1a10a6b29a890466214bcf38edd Map GitHub issue or milestone text into the proven ownership and release predicates.
fn owned_issue<'a>(issues: &'a [Issue], marker: &str) -> Option<&'a Issue> {
    issues.iter().find(|i| {
        owns_failure(
            i.pull_request.is_some(),
            i.user.as_ref().map_or("", |u| u.login.as_str()),
            i.body.as_deref().unwrap_or("").as_bytes(),
            marker.as_bytes(),
        )
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c01f74b00d9a4545acecaaed5a010973128d2c615cc92cc421703a59e2c90acb Map GitHub issue or milestone text into the proven ownership and release predicates.
fn release_description(milestone: u64, original: &str, lines: &[String]) -> Result<String, String> {
    let begin = "<!-- chrono-harness release -->";
    let end = "<!-- /chrono-harness release -->";
    let block = std::iter::once(begin)
        .chain(lines.iter().map(String::as_str))
        .chain(std::iter::once(end))
        .collect::<Vec<_>>()
        .join("\n");
    let bytes = release_block(
        original.as_bytes(),
        begin.as_bytes(),
        end.as_bytes(),
        block.as_bytes(),
    )
    .ok_or_else(|| format!("Incomplete release block in milestone {milestone}"))?;
    String::from_utf8(bytes).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 00da618442566805029e72fb621dd02a31d49eaffe6f9e52fce66662269c3caf Map GitHub issue or milestone text into the proven ownership and release predicates.
fn canonical_title(title: &str) -> bool {
    let version = title.strip_prefix('v');
    let parts: Vec<_> = version.unwrap_or("").split('.').collect();
    managed_title(version.is_some(), &parts)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3fd5e562eba31e2c1b2580fd791236d458ce336ac6a903e10d314eae0904a1a1 Read the version policy from the optional release plan.
fn rolling_plan(plan: Option<&serde_json::Value>) -> Result<bool, String> {
    use super::delivery::{VersionPolicy, version_numbers, version_policy};
    let Some(plan) = plan else {
        return Ok(false);
    };
    let version = plan["version"].as_str().unwrap_or("");
    let parts: Vec<_> = version.split('.').collect();
    if !version_numbers(&parts) {
        return Err("Expected version X.Y.Z in .chrono-harness/release.json".into());
    }
    let policy = plan.get("version_policy");
    match version_policy(
        plan["kind"].as_str(),
        policy.is_some(),
        policy.and_then(|v| v.as_str()),
    ) {
        VersionPolicy::NextPatch => Ok(true),
        VersionPolicy::WrongProduct => Err("next_patch requires a Copier source product".into()),
        VersionPolicy::Explicit | VersionPolicy::Unknown => Ok(false),
    }
}

#[cfg(not(verus_keep_ghost))]
struct RoadmapSelection<'a> {
    destination: &'a str,
    tag: Option<&'a str>,
    ensure: Vec<&'a str>,
    milestones: std::collections::BTreeMap<&'a str, ReleaseIndices>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> RoadmapSelection<'a> {
    // verus-boundary 5f5ed305b79c37105585e5fb4ce7d879c9d64df5431d8736603632ab50f76340 Project GitHub releases into the milestone selection inputs and collect the chosen rows.
    fn refresh(&self) -> std::collections::BTreeMap<&'a str, &ReleaseIndices> {
        self.milestones
            .iter()
            .filter_map(|(&title, idx)| {
                refresh_milestone(canonical_title(title), idx.final_release, idx.preview)
                    .then_some((title, idx))
            })
            .collect()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bf2f912bbaece425f896d48222d673f288904a6e13b820cee14511f2666032cd Project GitHub releases into the milestone selection inputs and collect the chosen rows.
fn select_milestones<'a>(
    releases: &'a [MilestoneRelease],
    event_tag: Option<&'a str>,
    target: Option<&'a str>,
    milestones: &'a [String],
) -> RoadmapSelection<'a> {
    let rows: Vec<_> = releases
        .iter()
        .map(|r| ReleaseFacts {
            tag: r.tag_name.as_bytes(),
            date: r.published_at.as_deref().unwrap_or("").as_bytes(),
            draft: r.draft,
            preview: r.prerelease,
        })
        .collect();
    let newest = select_release(&rows, Selection::Newest).map(|i| releases[i].tag_name.as_str());
    let tag = event_or_newest(event_tag, newest);
    let mut selected = std::collections::BTreeMap::new();
    // The release event can create its milestone during this reconciliation.
    let released_milestone = tag.and_then(|value| value.split('-').next());
    for milestone in milestones
        .iter()
        .map(String::as_str)
        .chain(released_milestone)
        .chain(target)
    {
        selected.entry(milestone).or_insert_with(|| ReleaseIndices {
            final_release: select_release(&rows, Selection::Final(milestone.as_bytes())),
            preview: select_release(&rows, Selection::Preview(milestone.as_bytes())),
        });
    }
    let final_index = target.and_then(|planned| selected[planned].final_release);
    let destination = issue_destination(target, final_index);

    let released =
        released_milestone.and_then(|title| ensure_released(canonical_title(title), title, target));
    RoadmapSelection {
        destination,
        tag,
        ensure: target.into_iter().chain(released).collect(),
        milestones: selected,
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 88eab94b6bd2ec367c47db1762f6b97bea55f08550d94e3d2f35e314a188d643 Connect roadmap requests, the GitHub client and CLI output.
pub fn run(input: impl std::io::Read, output: impl std::io::Write) -> Result<i32, String> {
    use serde_json::{json, to_writer};
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let result = match query {
        Query::RollingPlan { plan } => json!(rolling_plan(plan.as_ref())?),
        Query::Published { releases } => json!(
            releases
                .iter()
                .enumerate()
                .filter_map(|(index, r)| {
                    published(r.draft, r.published_at.as_deref().unwrap_or("")).then_some(index)
                })
                .collect::<Vec<_>>()
        ),
        Query::ReleaseSelection {
            releases,
            event_tag,
            target,
            milestones,
            reconcile,
        } => {
            let selection = select_milestones(
                &releases,
                event_tag.as_deref(),
                target.as_deref(),
                &milestones,
            );
            if reconcile {
                json!({"ensure":selection.ensure, "refresh":selection.refresh(), "destination":selection.destination})
            } else {
                json!({"tag":selection.tag,"milestones":selection.milestones,"destination":selection.destination})
            }
        }
        Query::Unassigned { issues } => json!(
            issues
                .iter()
                .filter(|i| unassigned_issue(
                    i.pull_request.is_some(),
                    &i.state,
                    i.milestone.is_some()
                ))
                .map(|i| i.number)
                .collect::<Vec<_>>()
        ),
        Query::Milestone {
            final_release,
            open_issues,
        } => json!(milestone_state(final_release, open_issues)),
        Query::MilestoneUpdate {
            milestone,
            original,
            lines,
            state,
            final_release,
            open_issues,
        } => {
            let description = release_description(milestone, &original, &lines)?;
            let desired = milestone_state(final_release, open_issues);
            if changed_milestone(&original, &description, &state, desired) {
                json!({"description":description,"state":desired})
            } else {
                serde_json::Value::Null
            }
        }
        Query::RecoveryBody { original, recovery } => {
            if recovery.is_empty() {
                return Err("expected a nonempty recovery message".into());
            }
            let body = recovery_body(original.as_bytes(), recovery.as_bytes());
            json!(String::from_utf8(body).map_err(|e| e.to_string())?)
        }
        Query::ReleaseBlock {
            milestone,
            original,
            lines,
        } => {
            json!(release_description(milestone, &original, &lines)?)
        }
        Query::ReleaseRun { status, conclusion } => json!(!matches!(
            release_result(&status, conclusion.as_deref().unwrap_or("")),
            ReleaseResult::Unrelated
        )),
        Query::ReleaseIssue {
            status,
            conclusion,
            run_id,
            issues,
        } => {
            let marker = format!("<!-- chrono-harness release-run {run_id} -->");
            let issue = owned_issue(&issues, &marker);
            let action = release_issue(
                &status,
                &conclusion,
                issue.map(|i| i.state.as_str()),
                issue.and_then(|i| i.state_reason.as_deref()).unwrap_or(""),
            );
            json!({"action":action,"issue":issue.map(|i| i.number)})
        }
    };
    to_writer(output, &result).map_err(|e| e.to_string())?;
    Ok(0)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct WorkflowRun {
    status: String,
    conclusion: Option<String>,
    name: String,
    run_number: u64,
    run_attempt: u64,
    html_url: String,
    head_sha: String,
}

#[path = "roadmap_client.rs"]
pub mod client;
use client::Method;
#[cfg(not(verus_keep_ghost))]
use client::{Client, Gh};

#[cfg(not(verus_keep_ghost))]
// verus-boundary e89c34b60bb31c345da35049c2828ba5e4020972a4ef36ffdeae0696b15dd105 Fetch or create the GitHub failure label using label_response.
fn ensure_failure_label(client: &mut impl Client) -> Result<(), String> {
    let mut step = LabelStep::Lookup;
    loop {
        let (exit, status) = client.label(step)?;
        match label_response(step, exit, status) {
            LabelResponse::Present => return Ok(()),
            LabelResponse::Create => step = LabelStep::Post,
            LabelResponse::ReadAgain => step = LabelStep::Recheck,
            _ => {
                return Err(format!(
                    "release-failure label request returned HTTP {status}, exit {}",
                    exit
                ));
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 53d942bd1df48539506e4f1fc643ec98e9eddfd03c023f0ac2a3ab6b9573fe62 Connect roadmap requests, the GitHub client and CLI output.
pub fn sync_release_issue(
    commands: &mut impl crate::publication::Commands,
    repo: &str,
    id: u64,
    english: bool,
) -> Result<(), String> {
    let (owner, project) = repo.split_once('/').ok_or("expected OWNER/REPO")?;
    if !super::delivery::name(owner.as_bytes())
        || !super::delivery::name(project.as_bytes())
        || id == 0
    {
        return Err("invalid GitHub repository or workflow run ID".into());
    }
    let mut client = Gh { commands, repo };
    sync_issue_with(&mut client, id, english)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 601f5bf0a0743dc60b0e17f58ba46b0643a75dcd1732ec07ff7c11ffcd3ab57d Read workflow run and issue data and apply release_result and release_issue to GitHub writes.
fn sync_issue_with(client: &mut impl Client, id: u64, english: bool) -> Result<(), String> {
    use serde_json::json;
    let run = client.call(Method::Run(id), None)?;
    let status = run["status"].as_str().unwrap_or("");
    let conclusion = run["conclusion"].as_str().unwrap_or("");
    if matches!(release_result(status, conclusion), ReleaseResult::Unrelated) {
        return Ok(());
    }
    let history: Vec<Issue> = serde_json::from_value(client.call(Method::History, None)?)
        .map_err(|err| err.to_string())?;
    let marker = format!("<!-- chrono-harness release-run {id} -->");
    let issue = owned_issue(&history, &marker);
    let attempt = &run["run_attempt"];
    let url = format!(
        "{}/attempts/{attempt}",
        run["html_url"].as_str().unwrap_or("undefined")
    );
    let action = release_issue(
        status,
        conclusion,
        issue.map(|i| i.state.as_str()),
        issue.and_then(|i| i.state_reason.as_deref()).unwrap_or(""),
    );
    match action {
        IssueAction::None => (),
        IssueAction::Close | IssueAction::Reopen => {
            let issue = issue.ok_or("missing release failure issue")?;
            let update = if matches!(action, IssueAction::Close) {
                let recovery = if english {
                    format!("This run recovered. [Successful attempt {attempt}]({url})")
                } else {
                    format!("同次运行已恢复。[成功的第 {attempt} 次尝试]({url})")
                };
                let original = issue.body.as_deref().unwrap_or("");
                let body =
                    String::from_utf8(recovery_body(original.as_bytes(), recovery.as_bytes()))
                        .map_err(|err| err.to_string())?;
                json!({"state":"closed","body":body})
            } else {
                json!({"state":"open"})
            };
            client.call(Method::UpdateIssue(issue.number), Some(update))?;
        }
        IssueAction::Create => {
            ensure_failure_label(client)?;
            let sha = run["head_sha"].as_str().unwrap_or("undefined");
            let title = format!(
                "{} · {} #{}",
                if english {
                    "Release failed"
                } else {
                    "发行失败"
                },
                run["name"].as_str().unwrap_or("undefined"),
                run["run_number"]
            );
            let body = if english {
                format!(
                    "{marker}\n\nAttempt {attempt} finished with `{conclusion}` at commit `{sha}`. A successful retry of this run closes the issue. If a later release fixes it, link this issue from the fix and retain the original run.\n\n[View release run]({url})"
                )
            } else {
                format!(
                    "{marker}\n\n工作流在第 {attempt} 次尝试返回 `{conclusion}`。提交为 `{sha}`。同一次运行重试成功会关闭本事项。通过后续版本修复时，从修复事项或 PR 引用此处并保留原始运行。\n\n[查看发布作业]({url})"
                )
            };
            client.call(
                Method::CreateIssue,
                Some(json!({"labels":["release-failure"],"title":title,"body":body})),
            )?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Milestone {
    title: String,
    number: Option<u64>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c5f00c1abff5f79697808f4d44142cb0429fa41c92b1cc8f31aff37b07d4447 Fetch or create a milestone selected by existing_milestone.
fn ensure_milestone(
    client: &mut impl Client,
    milestones: &mut Vec<Milestone>,
    title: &str,
) -> Result<u64, String> {
    use serde_json::json;
    let titles: Vec<_> = milestones.iter().map(|m| m.title.as_str()).collect();
    if let Some(index) = existing_milestone(&titles, title) {
        return milestones[index]
            .number
            .ok_or_else(|| "missing milestone number".into());
    }
    let row = client.call(Method::CreateMilestone, Some(json!({"title":title})))?;
    let created: Milestone = serde_json::from_value(row).map_err(|err| err.to_string())?;
    let number = created.number.ok_or("missing created milestone number")?;
    milestones.push(created);
    Ok(number)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct LinkedRelease {
    #[serde(flatten)]
    release: MilestoneRelease,
    html_url: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d462e02f9774e1240c4ac1191b71353e0a78edff266583f4523a4f3b0da4cebe Connect roadmap requests, the GitHub client and CLI output.
pub fn reconcile(
    commands: &mut impl crate::publication::Commands,
    repo: &str,
    plan: Option<&serde_json::Value>,
    event_tag: Option<&str>,
    english: bool,
) -> Result<(), String> {
    let (owner, project) = repo.split_once('/').ok_or("expected OWNER/REPO")?;
    if !super::delivery::name(owner.as_bytes()) || !super::delivery::name(project.as_bytes()) {
        return Err("invalid GitHub repository".into());
    }
    reconcile_with(&mut Gh { commands, repo }, plan, event_tag, english)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3943809323462b56cde4d14fa139e86ccafe9e471fa8d74d699d0905b50da716 Read GitHub releases, issues and milestones and execute the selected milestone updates.
fn reconcile_with<'a, C: Client>(
    client: &'a mut C,
    plan: Option<&serde_json::Value>,
    event_tag: Option<&str>,
    english: bool,
) -> Result<(), String> {
    use crate::template_run;
    use serde_json::json;
    let rolling = client.decision("roadmap-v1", rolling_plan(plan))?;
    let read = |client: &'a mut C, method| {
        let rows = client.call(method, None)?;
        Ok((client, rows))
    };
    let (client, raw_releases, raw_milestones) = read_catalog(client, read)?;
    let (client, target) = version_target(
        client,
        plan.and_then(|p| p["version"].as_str()),
        rolling,
        |client, command| {
            let tag = client.decision(command, template_run::latest_stable_rows(&raw_releases))?;
            Ok((client, tag))
        },
        |client, command, base, tag| {
            let latest = tag.as_deref().and_then(|t| t.strip_prefix('v'));
            let next = client.decision(
                command,
                template_run::next_version_from(base.to_owned(), latest),
            )?;
            Ok((client, next))
        },
    )?;
    let (client, releases, milestones) = decode_catalog(
        client,
        raw_releases,
        raw_milestones,
        |client, command, rows| {
            let links: Vec<LinkedRelease> = client.decision(
                command,
                serde_json::from_value(rows).map_err(|e| e.to_string()),
            )?;
            Ok((client, links))
        },
        |client, command, rows| {
            let known: Vec<Milestone> = client.decision(
                command,
                serde_json::from_value(rows).map_err(|e| e.to_string()),
            )?;
            Ok((client, known))
        },
    )?;
    let (facts, links): (Vec<_>, Vec<_>) = releases
        .into_iter()
        .map(|r| (r.release, r.html_url))
        .unzip();
    let titles: Vec<_> = milestones.iter().map(|m| m.title.clone()).collect();
    let selection = select_milestones(&facts, event_tag, target.as_deref(), &titles);
    reconcile_issues(
        client,
        read,
        |client, rows| {
            let issues: Vec<Issue> = client.decision(
                "roadmap-v1",
                serde_json::from_value(rows).map_err(|e| e.to_string()),
            )?;
            Ok((client, issues))
        },
        |client, unassigned| {
            let refresh = selection.refresh();
            maintain(
                (client, milestones),
                &unassigned,
                &selection.ensure,
                |(client, mut known), issue| {
                    if unassigned_issue(
                        issue.pull_request.is_some(),
                        &issue.state,
                        issue.milestone.is_some(),
                    ) {
                        let destination =
                            ensure_milestone(client, &mut known, selection.destination);
                        assign_issue(issue.number, destination, |method, number| {
                            client.call(method, Some(json!({"milestone":number})))
                        })?;
                    }
                    Ok((client, known))
                },
                |(client, mut known), title| {
                    ensure_milestone(client, &mut known, title)?;
                    Ok((client, known))
                },
                |client, known| {
                    let Some(indices) = refresh.get(known.title.as_str()) else {
                        return Ok(client);
                    };
                    let current = client.call(
                        Method::GetMilestone(known.number.ok_or("missing milestone number")?),
                        None,
                    )?;
                    let mut lines = Vec::new();
                    for (idx, label) in
                        release_lines(indices.preview, indices.final_release, english)
                    {
                        if let Some(i) = idx {
                            lines.push(format!("{label} [{}]({})", facts[i].tag_name, links[i]));
                        }
                    }
                    let number = current["number"]
                        .as_u64()
                        .ok_or("missing milestone number")?;
                    let original = current["description"].as_str().unwrap_or("");
                    let description = client
                        .decision("roadmap-v1", release_description(number, original, &lines))?;
                    let open = current["open_issues"]
                        .as_u64()
                        .ok_or("missing milestone open_issues")?;
                    let state = current["state"].as_str().ok_or("missing milestone state")?;
                    refresh_if_changed(
                        number,
                        indices.final_release.is_some(),
                        open,
                        original,
                        &description,
                        state,
                        |method, desired, text| {
                            client
                                .call(method, Some(json!({"state":desired,"description":text})))?;
                            Ok(())
                        },
                    )?;
                    Ok(client)
                },
            )?;
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c4e63014061a3c0398883a16fdd590944c1e5e48f7f818287266e4802ec6726b Connect roadmap requests, the GitHub client and CLI output.
pub fn run_reconcile(
    repo: &str,
    plan: &std::path::Path,
    event_tag: Option<&str>,
    english: bool,
) -> Result<(), String> {
    let opened = match std::fs::File::open(plan) {
        Ok(file) => Ok(Some(file)),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(err.to_string()),
    };
    reconcile_plan(
        opened,
        |file| {
            serde_json::from_reader::<_, Option<serde_json::Value>>(file)
                .map_err(|err| err.to_string())
        },
        |plan| {
            reconcile(
                &mut crate::publication::content::roadmap_commands()?,
                repo,
                plan.as_ref(),
                event_tag,
                english,
            )
        },
    )
}
