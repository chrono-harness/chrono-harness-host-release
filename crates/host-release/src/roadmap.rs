//! Pure decisions consumed by the generated GitHub issue-roadmap workflow.
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
use vstd::contrib::exec_spec::ExecSpecEq;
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
{ !pull && <&str>::exec_eq(state, "open") && !has_milestone }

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
    if pull || !<&str>::exec_eq(login,"github-actions[bot]") || marker.len() == 0 || body.len() < marker.len() {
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
    if !<&str>::exec_eq(status, "completed") { return ReleaseResult::Unrelated; }
    if <&str>::exec_eq(conclusion, "success") { return ReleaseResult::Success; }
    if <&str>::exec_eq(conclusion, "failure") || <&str>::exec_eq(conclusion, "timed_out") {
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
                if <&str>::exec_eq(state, "open") { return IssueAction::Close; }
            }
        }
        ReleaseResult::Failure => match issue {
            None => return IssueAction::Create,
            Some(state) if <&str>::exec_eq(state, "closed") && !<&str>::exec_eq(reason, "not_planned") => return IssueAction::Reopen,
            _ => (),
        },
        ReleaseResult::Unrelated => (),
    }
    IssueAction::None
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
#[derive(Deserialize)]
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
fn canonical_title(title: &str) -> bool {
    let version = title.strip_prefix('v');
    let parts: Vec<_> = version.unwrap_or("").split('.').collect();
    managed_title(version.is_some(), &parts)
}

#[cfg(not(verus_keep_ghost))]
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
#[derive(Deserialize)]
struct WorkflowRun {
    status: String,
    conclusion: Option<String>,
    name: String,
    run_number: u64,
    run_attempt: u64,
    html_url: String,
    head_sha: String,
}

#[cfg(not(verus_keep_ghost))]
fn ensure_failure_label(
    commands: &mut impl crate::publication::Commands,
    repo: &str,
) -> Result<(), String> {
    use serde_json::json;
    let label = format!("repos/{repo}/labels/release-failure");
    let mut step = LabelStep::Lookup;
    loop {
        let mut args = vec!["api".into(), "--include".into(), "--method".into()];
        if matches!(step, LabelStep::Post) {
            let body = commands.body(&json!({"name":"release-failure","color":"b60205","description":"Failed product release run"}))?;
            args.extend([
                "POST".into(),
                format!("repos/{repo}/labels"),
                "--input".into(),
                body,
            ]);
        } else {
            args.extend(["GET".into(), label.clone()]);
        }
        let reply = commands.execute("gh", &args)?;
        let (status, _, _) = super::release_document::split(&reply.stdout)?;
        match label_response(step, reply.exit, status) {
            LabelResponse::Present => return Ok(()),
            LabelResponse::Create => step = LabelStep::Post,
            LabelResponse::ReadAgain => step = LabelStep::Recheck,
            _ => {
                return Err(format!(
                    "release-failure label request returned HTTP {status}, exit {}",
                    reply.exit
                ));
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn sync_release_issue(
    commands: &mut impl crate::publication::Commands,
    repo: &str,
    id: u64,
    english: bool,
) -> Result<(), String> {
    use crate::publication::{api, read_api};
    use serde_json::json;
    let (owner, project) = repo.split_once('/').ok_or("expected OWNER/REPO")?;
    if !super::delivery::name(owner.as_bytes())
        || !super::delivery::name(project.as_bytes())
        || id == 0
    {
        return Err("invalid GitHub repository or workflow run ID".into());
    }
    let run: WorkflowRun = serde_json::from_value(read_api(
        commands,
        format!("repos/{repo}/actions/runs/{id}"),
    )?)
    .map_err(|err| err.to_string())?;
    let conclusion = run.conclusion.as_deref().unwrap_or("");
    if matches!(
        release_result(&run.status, conclusion),
        ReleaseResult::Unrelated
    ) {
        return Ok(());
    }
    let issues = format!("repos/{repo}/issues");
    let reply = commands.execute(
        "gh",
        &[
            "api".into(),
            "--paginate".into(),
            "--slurp".into(),
            format!("{issues}?labels=release-failure&state=all&per_page=100"),
        ],
    )?;
    if reply.exit != 0 {
        return Err(format!("GitHub issue history exited {}", reply.exit));
    }
    let history: Vec<Vec<Issue>> =
        serde_json::from_slice(&reply.stdout).map_err(|err| err.to_string())?;
    let marker = format!("<!-- chrono-harness release-run {id} -->");
    let issue = history.iter().find_map(|page| owned_issue(page, &marker));
    let url = format!("{}/attempts/{}", run.html_url, run.run_attempt);
    let attempt = run.run_attempt;
    let action = release_issue(
        &run.status,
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
            api(
                commands,
                "PATCH",
                format!("{issues}/{}", issue.number),
                Some(update),
                false,
            )?;
        }
        IssueAction::Create => {
            ensure_failure_label(commands, repo)?;
            let sha = run.head_sha;
            let title = format!(
                "{} · {} #{}",
                if english {
                    "Release failed"
                } else {
                    "发行失败"
                },
                run.name,
                run.run_number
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
            api(
                commands,
                "POST",
                issues,
                Some(json!({"labels":["release-failure"],"title":title,"body":body})),
                false,
            )?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Milestone {
    title: String,
    number: u64,
}

#[cfg(not(verus_keep_ghost))]
fn ensure_milestone(
    commands: &mut impl crate::publication::Commands,
    path: &str,
    milestones: &mut Vec<Milestone>,
    title: &str,
) -> Result<u64, String> {
    use serde_json::json;
    let titles: Vec<_> = milestones.iter().map(|m| m.title.as_str()).collect();
    if let Some(index) = existing_milestone(&titles, title) {
        return Ok(milestones[index].number);
    }
    let row = crate::publication::api(
        commands,
        "POST",
        path.into(),
        Some(json!({"title":title})),
        false,
    )?
    .ok_or("missing created milestone")?;
    let created: Milestone = serde_json::from_value(row).map_err(|err| err.to_string())?;
    let number = created.number;
    milestones.push(created);
    Ok(number)
}

#[cfg(not(verus_keep_ghost))]
fn paginated<T: serde::de::DeserializeOwned>(
    commands: &mut impl crate::publication::Commands,
    path: String,
) -> Result<Vec<T>, String> {
    let reply = commands.execute(
        "gh",
        &[
            "api".into(),
            "--paginate".into(),
            "--slurp".into(),
            path.clone(),
        ],
    )?;
    if reply.exit != 0 {
        return Err(format!("GitHub {path} exited {}", reply.exit));
    }
    let pages: Vec<Vec<T>> =
        serde_json::from_slice(&reply.stdout).map_err(|err| err.to_string())?;
    Ok(pages.into_iter().flatten().collect())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct LinkedRelease {
    #[serde(flatten)]
    release: MilestoneRelease,
    html_url: String,
}

#[cfg(not(verus_keep_ghost))]
pub fn reconcile(
    commands: &mut impl crate::publication::Commands,
    repo: &str,
    plan: Option<&serde_json::Value>,
    event_tag: Option<&str>,
    english: bool,
) -> Result<(), String> {
    use crate::{
        publication::{api, read_api},
        template_run,
    };
    use serde_json::json;
    let (owner, project) = repo.split_once('/').ok_or("expected OWNER/REPO")?;
    if !super::delivery::name(owner.as_bytes()) || !super::delivery::name(project.as_bytes()) {
        return Err("invalid GitHub repository".into());
    }
    let rolling = rolling_plan(plan)?;
    let repo_path = format!("repos/{repo}");
    let milestones_path = format!("{repo_path}/milestones");
    let releases: Vec<LinkedRelease> =
        paginated(commands, format!("{repo_path}/releases?per_page=100"))?;
    let mut milestones: Vec<Milestone> = paginated(
        commands,
        format!("{milestones_path}?state=all&per_page=100"),
    )?;
    let (facts, links): (Vec<_>, Vec<_>) = releases
        .into_iter()
        .map(|r| (r.release, r.html_url))
        .unzip();
    let target = match plan.and_then(|p| p["version"].as_str()) {
        Some(floor) if rolling => {
            let latest = template_run::latest_stable_from(facts.iter().map(|row| {
                (
                    row.tag_name.as_str(),
                    row.draft,
                    row.prerelease,
                    row.published_at.as_deref(),
                )
            }))
            .and_then(|tag| tag.strip_prefix('v'));
            Some(format!(
                "v{}",
                template_run::next_version_from(floor.to_owned(), latest)?
            ))
        }
        Some(explicit) => Some(format!("v{explicit}")),
        None => None,
    };
    let titles: Vec<_> = milestones.iter().map(|m| m.title.clone()).collect();
    let selection = select_milestones(&facts, event_tag, target.as_deref(), &titles);
    let unassigned: Vec<Issue> = paginated(
        commands,
        format!("{repo_path}/issues?state=open&milestone=none&per_page=100"),
    )?;
    for issue in unassigned
        .into_iter()
        .filter(|i| unassigned_issue(i.pull_request.is_some(), &i.state, i.milestone.is_some()))
    {
        let number = ensure_milestone(
            commands,
            &milestones_path,
            &mut milestones,
            selection.destination,
        )?;
        api(
            commands,
            "PATCH",
            format!("{repo_path}/issues/{}", issue.number),
            Some(json!({"milestone":number})),
            false,
        )?;
    }
    for title in &selection.ensure {
        ensure_milestone(commands, &milestones_path, &mut milestones, title)?;
    }
    let refresh = selection.refresh();
    for known in milestones {
        let Some(indices) = refresh.get(known.title.as_str()) else {
            continue;
        };
        let endpoint = format!("{milestones_path}/{}", known.number);
        let current = read_api(commands, endpoint.clone())?;
        let mut lines = Vec::new();
        for (idx, label) in [
            (
                indices.preview,
                if english { "Prerelease" } else { "测试版" },
            ),
            (
                indices.final_release,
                if english {
                    "Stable release"
                } else {
                    "正式版"
                },
            ),
        ] {
            if let Some(i) = idx {
                lines.push(format!("{label} [{}]({})", facts[i].tag_name, links[i]));
            }
        }
        let number = current["number"]
            .as_u64()
            .ok_or("missing milestone number")?;
        let original = current["description"].as_str().unwrap_or("");
        let description = release_description(number, original, &lines)?;
        let open = current["open_issues"]
            .as_u64()
            .ok_or("missing milestone open_issues")?;
        let desired = milestone_state(indices.final_release.is_some(), open);
        let state = current["state"].as_str().ok_or("missing milestone state")?;
        if changed_milestone(original, &description, state, desired) {
            api(
                commands,
                "PATCH",
                format!("{milestones_path}/{number}"),
                Some(json!({"state":desired,"description":description})),
                false,
            )?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub fn run_reconcile(
    repo: &str,
    plan: &std::path::Path,
    event_tag: Option<&str>,
    english: bool,
) -> Result<(), String> {
    let plan = match std::fs::File::open(plan) {
        Ok(file) => serde_json::from_reader(file).map_err(|err| err.to_string())?,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
        Err(err) => return Err(err.to_string()),
    };
    reconcile(
        &mut crate::publication::content::roadmap_commands()?,
        repo,
        plan.as_ref(),
        event_tag,
        english,
    )
}
