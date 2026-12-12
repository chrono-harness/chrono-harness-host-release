//! Select the exact Copier release, source commit and downstream acceptance run.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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

pub enum Recovery { Identify, Existing, Dispatch }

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

pub fn recovery_run(title: bool, dispatch: bool, automatic: bool) -> (reuse: bool)
    ensures reuse == (title && (dispatch || automatic)),
{ title && (dispatch || automatic) }

pub fn recovery_complete(observed: usize, total: u64) -> (complete: bool)
    ensures complete == (observed as int >= total as int),
{ (observed as u128) >= (total as u128) }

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

pub fn landing_steps(mode:LandingMode, export:bool)->(steps:Vec<LandingStep>)
    ensures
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
    steps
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

pub fn merge_parent_matches(same_commit: bool, two_parents: bool, valid_ids: bool, same_repo: bool, head: bool) -> (valid: bool)
    ensures valid == (same_commit && two_parents && valid_ids && same_repo && head),
{ same_commit && two_parents && valid_ids && same_repo && head }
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

    fn field<'a>(doc: &'a Value, key: &str) -> Result<&'a str, String> {
        doc[key].as_str().ok_or_else(|| format!("missing {key}"))
    }
    fn integer(doc: &Value, key: &str) -> Result<u64, String> {
        doc[key].as_u64().ok_or_else(|| format!("invalid {key}"))
    }
    fn check(ok: bool, message: &str) -> Result<(), String> {
        if ok { Ok(()) } else { Err(message.to_owned()) }
    }
    fn promotion(data: Value) -> Result<Value, String> {
        template_run::promotion(data.to_string().as_bytes())
    }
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
        fn promotion(&mut self, request: Value) -> Result<Value, String> {
            promotion(request)
        }
        fn run(&mut self, request: Value) -> Result<(), String> {
            template_run::check(request.to_string().as_bytes())
        }
    }
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Adoption {
        repository: String,
        workflow: String,
        run: u64,
        attempt: u64,
        commit: String,
        preview: String,
    }

    impl Adoption {
        fn from_event(event: &Value) -> Result<Option<Self>, String> {
            match event["inputs"].get("adoption") {
                None => Ok(None),
                Some(Value::String(text)) if text.is_empty() => Ok(None),
                Some(Value::String(text)) => serde_json::from_str(text)
                    .map(Some)
                    .map_err(|e| format!("invalid adoption input: {e}")),
                _ => Err("invalid adoption input type".into()),
            }
        }
    }

    fn same_repo(run: &Value, repo: &str) -> bool {
        run["repository"]["full_name"] == repo && run["head_repository"]["full_name"] == repo
    }
    fn sha(s: &str) -> bool {
        component_pin::source_commit(s.as_bytes())
    }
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

    /// Both historical Python entrypoints used the same config_at(repo, commit) read.
    pub(crate) fn fixed_config(
        commands: &mut impl Commands,
        repo: &str,
        revision: &str,
        native_failure: Option<&str>,
    ) -> Result<Value, Failure> {
        check(sha(revision), "release config requires a commit SHA")
            .map_err(|e| Failure::from(e).at("require.raise").at("config.require"))?;
        let path = format!("repos/{repo}/contents/.chrono-harness/release.json?ref={revision}");
        let args = ["api".to_owned(), path];
        let reply = commands.execute("gh", &args)?;
        if reply.exit != 0 {
            let native = native_failure
                .map(str::to_owned)
                .unwrap_or_else(|| format!("gh {} exited {}", args.join(" "), reply.exit));
            return Err(Failure::gh_exit(&args, reply.exit, Some(native))
                .at("api.check_output")
                .at("config.api"));
        }
        let response = super::super::component_cli::host::json_input(
            super::super::component_cli::host::utf8(&reply.stdout)?,
        )?;
        super::super::component_cli::host::json_input(&component_pin::host::decode(&response)?)
    }

    /// Release files are read at the same immutable revision as the plan.
    pub(crate) fn release_files(
        commands: &mut impl Commands,
        repo: &str,
        revision: &str,
        config: &Value,
    ) -> Result<std::collections::BTreeMap<String, Vec<u8>>, String> {
        let mut files = std::collections::BTreeMap::new();
        let Some(paths) = config.get("release_files") else {
            return Ok(files);
        };
        check(sha(revision), "release files require a commit SHA")?;
        check(
            config["kind"] == "binary",
            "release_files requires a binary plan",
        )?;
        let binary = field(config, "binary")?;
        let reserved = [
            "SHA256SUMS".to_owned(),
            format!("{binary}-macos-aarch64"),
            format!("{binary}-linux-x86_64"),
        ];
        for entry in paths
            .as_array()
            .ok_or("release_files must be a list of repository paths")?
        {
            let path = entry.as_str().ok_or("expected a release file path")?;
            crate::files::relative_path(path)?;
            check(
                path.split('/').all(|part| {
                    !part.is_empty()
                        && part != "."
                        && part
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b"-._".contains(&b))
                }),
                "invalid release file path",
            )?;
            let name = path.rsplit('/').next().unwrap();
            check(
                !name.starts_with('.')
                    && !reserved.iter().any(|s| s == name)
                    && !files.contains_key(name),
                "invalid or duplicate release asset name",
            )?;
            let endpoint = format!("repos/{repo}/contents/{path}?ref={revision}");
            let reply = commands.execute(
                "gh",
                &[
                    "api".into(),
                    "-H".into(),
                    "Accept: application/vnd.github.raw+json".into(),
                    endpoint,
                ],
            )?;
            check(
                reply.exit == 0,
                &format!("cannot read release file {path} at {revision}"),
            )?;
            files.insert(name.to_owned(), reply.stdout);
        }
        Ok(files)
    }

    pub struct Github<'a, C> {
        pub commands: &'a mut C,
    }
    impl<C: Commands> Github<'_, C> {
        fn call(&mut self, args: &[String]) -> Result<Value, String> {
            let reply = self.commands.execute("gh", args)?;
            check(
                reply.exit == 0,
                &format!("gh {} exited {}", args.join(" "), reply.exit),
            )?;
            codec::json(&reply.stdout)
        }
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String> {
            self.call(&["api".into(), format!("repos/{repo}/{path}")])
        }
        fn rows(&mut self, repo: &str, path: &str, key: &str) -> Result<Vec<Value>, String> {
            let pages = self.call(&[
                "api".into(),
                "--paginate".into(),
                "--slurp".into(),
                format!("repos/{repo}/{path}"),
            ])?;
            let mut rows = Vec::new();
            for page in pages.as_array().ok_or("invalid paginated response")? {
                rows.extend_from_slice(page[key].as_array().ok_or("invalid response page")?);
            }
            Ok(rows)
        }
        fn contents(&mut self, repo: &str, path: &str, revision: &str) -> Result<String, String> {
            let data = self.get(repo, &format!("contents/{path}?ref={revision}"))?;
            component_pin::host::decode_contents(&data)
        }
        fn config(&mut self, repo: &str, revision: &str) -> Result<Value, Failure> {
            fixed_config(self.commands, repo, revision, None)
        }
        fn reference(&mut self, repo: &str, name: &str) -> Result<String, String> {
            let data = self.get(repo, &format!("git/ref/{name}"))?;
            let object = &data["object"];
            let revision = field(object, "sha")?;
            check(
                object["type"] == "commit" && sha(revision),
                &format!("{name} must point directly to a commit"),
            )?;
            Ok(revision.to_owned())
        }
        fn compare(&mut self, repo: &str, base: &str, head: &str) -> Result<Value, String> {
            self.get(repo, &format!("compare/{base}...{head}"))
        }
        fn contains(
            &mut self,
            repo: &str,
            base: &str,
            head: &str,
            judge: &mut impl PlanJudge,
        ) -> Result<(), String> {
            judge
                .promotion(json!({"kind":"contains","comparison":self.compare(repo,base,head)?}))?;
            Ok(())
        }
        fn jobs(&mut self, repo: &str, run: u64, attempt: u64) -> Result<Vec<Value>, String> {
            self.rows(
                repo,
                &format!("actions/runs/{run}/attempts/{attempt}/jobs?per_page=100"),
                "jobs",
            )
        }
        fn successful(
            &mut self,
            repo: &str,
            branch: &str,
            workflow: &str,
            revision: &str,
            source: PlanSource,
        ) -> Result<Value, String> {
            let data=self.get(repo,&format!("actions/workflows/{workflow}/runs?event=push&branch={}&head_sha={revision}&status=success&per_page=1",query_value(branch)))?;
            if let Some(first) = data["workflow_runs"]
                .as_array()
                .ok_or("invalid workflow list")?
                .first()
            {
                return Ok(first.clone());
            }
            if source == PlanSource::OriginalScript {
                return Err(format!(
                    "no successful {workflow} push for {repo}@{revision}"
                ));
            }
            let runs = self.rows(
                repo,
                &format!("actions/runs?head_sha={revision}&per_page=100"),
                "workflow_runs",
            )?;
            runs.into_iter()
                .find(|run| checked_run(run, repo, branch, workflow, revision, None).is_ok())
                .ok_or_else(|| format!("no successful {workflow} push for {repo}@{revision}"))
        }
        fn latest(
            &mut self,
            repo: &str,
            judge: &mut impl PlanJudge,
        ) -> Result<Option<(String, String)>, String> {
            let rows = self.all_pages(repo, "releases")?;
            let mut reduced = Vec::new();
            for row in &rows {
                let mut item = json!({});
                for key in ["tag_name", "draft", "prerelease", "published_at"] {
                    item[key] = row.get(key).ok_or("invalid release listing")?.clone();
                }
                reduced.push(item);
            }
            let latest = judge.other("template-latest-stable-v1", json!(reduced))?;
            let Some(tag) = latest.as_str() else {
                return Ok(None);
            };
            let commit = self.reference(repo, &format!("tags/{tag}"))?;
            self.contains(repo, &commit, "main", judge)?;
            Ok(Some((tag.to_owned(), commit)))
        }
        fn complete(
            &mut self,
            repo: &str,
            latest: &Option<(String, String)>,
            candidate: &str,
            judge: &mut impl PlanJudge,
        ) -> Result<Option<Plan>, String> {
            if let Some((tag, commit)) = latest {
                if judge.promotion(
                    json!({"kind":"candidate","comparison":self.compare(repo,commit,candidate)?}),
                )? == true
                {
                    return Ok(Some(Plan::complete(tag, commit)));
                }
            }
            Ok(None)
        }
        fn public_preview(
            &mut self,
            repo: &str,
            tag: &str,
            checksums: &Value,
            judge: &mut impl PlanJudge,
        ) -> Result<Value, String> {
            let release = self.get(repo, &format!("releases/tags/{tag}"))?;
            let mut assets = if checksums.is_null() {
                json!({})
            } else {
                checksums.clone()
            };
            if !checksums.is_null() {
                assets["SHA256SUMS"] = Value::Null;
            }
            judge.other("template-release-v1", json!({"release":release,"tag":tag,"prerelease":true,"draft":false,"assets":assets}))?;
            Ok(release)
        }
        fn consumer_pin(
            &mut self,
            config: &Value,
            repository: &str,
            adopted: &str,
            rolling: bool,
            judge: &mut impl PlanJudge,
        ) -> Result<Value, String> {
            let consumer = &config["consumer"];
            let downstream = field(consumer, "repository")?;
            let raw = self.contents(downstream, field(consumer, "pin")?, adopted)?;
            let request = if config["kind"] == "copier" {
                let answers: Value = serde_yaml_ng::from_str(&raw).map_err(|e| e.to_string())?;
                json!({"kind":"copier","repository":repository,"version":config["version"],"rolling":rolling,"answers":answers})
            } else {
                let binary = field(config, "binary")?;
                let parsed: Value = toml::from_str(&raw).map_err(|e| e.to_string())?;
                json!({"kind":"binary","repository":repository,"binary":binary,"version":config["version"],"tool":parsed["tools"][format!("http:{binary}")]})
            };
            judge.other("template-consumer-pin-v1", request)
        }
    }

    fn query_value(value: &str) -> String {
        let mut output = String::new();
        for b in value.bytes() {
            if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
                output.push(b as char);
            } else if b == b' ' {
                output.push('+');
            } else {
                use std::fmt::Write;
                write!(output, "%{b:02X}").unwrap();
            }
        }
        output
    }

    pub trait LandingApi {
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String>;
        fn merge(
            &mut self,
            _repo: &str,
            _number: u64,
            _head: &str,
        ) -> Result<Option<String>, String> {
            Err("the checked PR has not merged".into())
        }
        fn all_pages(&mut self, repo: &str, endpoint: &str) -> Result<Vec<Value>, String> {
            let mut result = Vec::new();
            let mut page = 1u64;
            loop {
                let data = self.get(repo, &format!("{endpoint}?per_page=100&page={page}"))?;
                let rows = data.as_array().ok_or("invalid response page")?;
                result.extend_from_slice(rows);
                if rows.len() < 100 {
                    return Ok(result);
                }
                page = page.checked_add(1).ok_or("release page limit")?;
            }
        }
        fn attempts(&mut self, repo: &str, run: u64, attempt: u64) -> Result<Value, String> {
            self.checked_attempt(repo, run, attempt, "different run or attempt")
        }
        fn checked_attempt(
            &mut self,
            repo: &str,
            run: u64,
            attempt: u64,
            mismatch: &str,
        ) -> Result<Value, String> {
            let result = self.get(repo, &format!("actions/runs/{run}/attempts/{attempt}"))?;
            check(
                result["id"] == run && result["run_attempt"] == attempt,
                mismatch,
            )?;
            Ok(result)
        }
        fn verified_merge(
            &mut self,
            repo: &str,
            n: u64,
            revision: &str,
            pr: &Value,
        ) -> Result<Option<Value>, String> {
            check(
                pr["number"] == n
                    && pr["merged"] == true
                    && pr["merged_at"].as_str().is_some_and(|d| !d.is_empty())
                    && pr["merge_commit_sha"] == revision
                    && pr["base"]["repo"]["full_name"] == repo
                    && pr["base"]["ref"] == "dev"
                    && pr["user"]["login"] == "dependabot[bot]",
                "pull request does not identify this merge",
            )?;
            if !super::actions_merged(
                pr["merged_by"]["login"] == "github-actions[bot]",
                pr["auto_merge"]["enabled_by"]["login"] == "github-actions[bot]",
            ) {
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
            check(
                super::merge_parent_matches(
                    commit["sha"] == revision,
                    ids.len() == 2,
                    ids.iter().all(|id| sha(id)),
                    pr["head"]["repo"]["full_name"] == repo,
                    ids.get(1)
                        .copied()
                        .is_some_and(|id| pr["head"]["sha"] == id),
                ),
                "Git merge parents do not bind the dependency pull request head",
            )?;
            Ok(Some(
                json!({"pr":n,"base":ids[0],"head":ids[1],"sha":revision}),
            ))
        }
        fn codeql_select(&mut self, repo: &str, run: &Value) -> Result<Option<Value>, String> {
            let revision = field(run, "head_sha")?;
            check(
                same_repo(run, repo)
                    && run["path"] == "dynamic/github-code-scanning/codeql"
                    && run["event"] == "dynamic"
                    && run["head_branch"] == "dev"
                    && run["status"] == "completed"
                    && run["conclusion"] == "success"
                    && sha(revision),
                "expected a successful CodeQL run on this repository's dev branch",
            )?;
            let rows = self.all_pages(repo, &format!("commits/{revision}/pulls"))?;
            let mut matching = rows.iter().filter(|p| {
                p["merge_commit_sha"] == revision
                    && p["merged_at"].as_str().is_some_and(|d| !d.is_empty())
                    && p["base"]["ref"] == "dev"
                    && p["base"]["repo"]["full_name"] == repo
                    && p["user"]["login"] == "dependabot[bot]"
            });
            let Some(first) = matching.next() else {
                return Ok(None);
            };
            check(
                matching.next().is_none(),
                "ambiguous landed dependency pull request",
            )?;
            let n = integer(first, "number")?;
            let pr = self.get(repo, &format!("pulls/{n}"))?;
            self.verified_merge(repo, n, revision, &pr)
        }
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
                same_repo(run, repo)
                    && run["event"] == "pull_request"
                    && run["path"] == workflow
                    && run["status"] == "completed"
                    && run["conclusion"] == "success"
                    && run["actor"]["login"] == "dependabot[bot]"
                    && branch.starts_with("dependabot/")
                    && sha(revision),
                "expected the successful dependency PR check for this repository",
            )?;
            let rows = self.all_pages(repo, &format!("commits/{revision}/pulls"))?;
            let matches = |pr: &Value| {
                pr["user"]["login"] == "dependabot[bot]"
                    && pr["base"]["ref"] == "dev"
                    && pr["base"]["repo"]["full_name"] == repo
                    && pr["head"]["repo"]["full_name"] == repo
                    && pr["head"]["ref"] == branch
                    && pr["head"]["sha"] == revision
            };
            let numbers = rows
                .iter()
                .filter(|p| matches(p))
                .map(|p| integer(p, "number"))
                .collect::<Result<Vec<_>, _>>()?;
            let [n] = numbers.as_slice() else {
                return Err("expected one Dependabot PR at the checked head".into());
            };
            let mut pr = self.get(repo, &format!("pulls/{n}"))?;
            check(
                pr["number"] == *n && matches(&pr),
                "dependency PR identity changed after its check",
            )?;
            if pr["merged"] != true {
                if pr["state"] == "closed" {
                    return Ok(None);
                }
                check(may_merge, "the checked PR has not merged")?;
                let auto = &pr["auto_merge"];
                check(
                    super::merge_allowed(
                        pr["state"] == "open",
                        pr["draft"] == true,
                        pr["head"]["repo"]["fork"] == true,
                        auto["enabled_by"]["login"] == "github-actions[bot]",
                        auto["merge_method"]
                            .as_str()
                            .is_some_and(|m| m.eq_ignore_ascii_case("merge")),
                    ),
                    "checked PR has no authorized native auto-merge; inspect and rerun this check",
                )?;
                let response = self.merge(repo, *n, revision)?;
                pr = self.get(repo, &format!("pulls/{n}"))?;
                check(
                    pr["number"] == *n && pr["merged"] == true && matches(&pr),
                    "protected merge did not land the checked head; inspect and rerun this check",
                )?;
                if let Some(fixed) = response {
                    check(
                        pr["merge_commit_sha"] == fixed,
                        "protected merge and PR record disagree",
                    )?;
                }
            }
            let revision = field(&pr, "merge_commit_sha")?;
            let selected = self.verified_merge(repo, *n, revision, &pr)?;
            Ok(selected.map(|v| (v, pr)))
        }
    }

    impl<C: Commands> LandingApi for Github<'_, C> {
        fn get(&mut self, repo: &str, path: &str) -> Result<Value, String> {
            Github::get(self, repo, path)
        }
    }

    struct Landing {
        receipt: Value,
        evidence: Value,
    }

    impl<C: Commands> Github<'_, C> {
        fn landing(&mut self, repo: &str, run: &Value) -> Result<Option<Landing>, String> {
            let fixed = field(run, "head_sha")?;
            check(sha(fixed), "invalid landing workflow revision")?;
            self.contains(repo, fixed, "dev", &mut NativeJudge)?;
            let id = integer(run, "id")?;
            let attempt = integer(run, "run_attempt")?;
            let mut source = json!({"id":id,"attempt":attempt,"event":run["event"]});
            let title = field(run, "display_title")?;
            let (selected, extras) = if run["path"] == ".github/workflows/dependency-landing.yml" {
                let config = self.config(repo, fixed)?;
                check(
                    config["check"]["pr_check_landings"] == true && run["event"] == "workflow_run",
                    "PR check landing is not enabled for this workflow",
                )?;
                let (up_id, up_attempt) = locator(title, "PR check ")?;
                let check_run = self.attempts(repo, up_id, up_attempt)?;
                let Some((selected, pr)) = self.pull_check(
                    repo,
                    &format!(".github/workflows/{}", field(&config["check"], "file")?),
                    &check_run,
                    false,
                )?
                else {
                    return Ok(None);
                };
                source["pr_check_run"] = json!(up_id);
                source["pr_check_attempt"] = json!(up_attempt);
                (selected, Some((check_run, pr)))
            } else {
                let (up_id, up_attempt) = locator(title, "CodeQL ")?;
                check(
                    run["event"] == "workflow_run" || run["event"] == "workflow_dispatch",
                    "invalid landing event or CodeQL locator",
                )?;
                let codeql = self.attempts(repo, up_id, up_attempt)?;
                let Some(selected) = self.codeql_select(repo, &codeql)? else {
                    check(
                        run["event"] == "workflow_run",
                        "recovery requires an eligible dependency merge",
                    )?;
                    return Ok(None);
                };
                source["codeql_run"] = json!(up_id);
                source["codeql_attempt"] = json!(up_attempt);
                (selected, None)
            };
            let mut evidence = source.clone();
            evidence["jobs"] = json!(self.jobs(repo, id, attempt)?);
            if let Some((check_run, pr)) = extras {
                evidence["pr_check"] = check_run;
                evidence["pull_request"] = pr;
                evidence["commit"] =
                    self.get(repo, &format!("commits/{}", field(&selected, "sha")?))?;
            }
            let mut receipt = source;
            receipt
                .as_object_mut()
                .ok_or("invalid source")?
                .extend(selected.as_object().ok_or("invalid landing")?.clone());
            Ok(Some(Landing { receipt, evidence }))
        }

        fn preview_origin(
            &mut self,
            repo: &str,
            workflow: &str,
            selected: &str,
            release: &Value,
        ) -> Result<(Value, Option<Value>), String> {
            let body = release["body"].as_str().unwrap_or_default();
            if !body.contains("Dependency landing") {
                return Ok((
                    self.successful(repo, "dev", workflow, selected, PlanSource::Template)?,
                    None,
                ));
            }
            let prefix = format!("Preview of {selected}\n\nDependency landing\n");
            let stored = codec::json(
                body.strip_prefix(&prefix)
                    .ok_or("invalid landing preview notes")?
                    .as_bytes(),
            )?;
            let id = integer(&stored, "id")?;
            let attempt = integer(&stored, "attempt")?;
            check(id > 0 && attempt > 0, "invalid preview attempt")?;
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
        pub fn fields(&self) -> &[(&'static str, String)] {
            &self.0
        }

        fn complete(tag: &str, sha: &str) -> Self {
            Self(vec![
                ("mode", "complete".into()),
                ("sha", sha.into()),
                ("tag", tag.into()),
            ])
        }
        fn ignored() -> Self {
            Self(vec![("mode", "complete".into())])
        }
        pub fn write(&self, stdout: impl Write, output: &Path) -> Result<(), String> {
            self.write_to(stdout, || Ok(output.to_owned()))
                .map_err(Failure::native)
        }

        fn write_to(
            &self,
            mut stdout: impl Write,
            output: impl FnOnce() -> Result<std::path::PathBuf, Failure>,
        ) -> Result<(), Failure> {
            let pairs = self
                .0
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
            let path = output()?;
            let mut output = BufWriter::new(
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(&path)
                    .map_err(|e| Failure::io(e, &path))?,
            );
            for (key, value) in &self.0 {
                writeln!(output, "{key}={value}").map_err(|e| e.to_string())?;
            }
            output.flush().map_err(|e| Failure::io(e, &path))
        }
    }
    fn sorted_json(value: &Value) -> Result<String, String> {
        crate::verified_recipe::template_publish::host::notes_json(value, false)
    }
    impl<C: Commands> Github<'_, C> {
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

        /// Source commands used the first successful branch push and no landing or adoption fallback.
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
            fn require_mapping(value: &Value, frame: &'static str) -> Result<(), Failure> {
                let kind = match value {
                    Value::Object(_) => return Ok(()),
                    Value::Array(_) => "list",
                    Value::Bool(_) => "bool",
                    Value::Null => "NoneType",
                    Value::String(_) => "str",
                    Value::Number(n) if n.is_f64() => "float",
                    Value::Number(_) => "int",
                };
                Err(Failure::typed(
                    "AttributeError",
                    format!("'{kind}' object has no attribute 'get'"),
                )
                .at(frame)
                .at("event.route"))
            }
            require_mapping(event, "route.repository_get")?;
            if let Some(run) = event.get("workflow_run") {
                require_mapping(run, "route.branch_get")?;
            }
            let run = &event["workflow_run"];
            let route = judge.promotion(
                json!({"kind":"event","repository":repo,"event_name":event_name,
                "event":{"repository":event["repository"],"ref":event["ref"],"workflow_run":{"head_branch":run["head_branch"]}}}),
            ).map_err(|e| Failure::from(e).at("judge.raise").at("route.judge").at("event.route"))?;
            let landing = if source == PlanSource::Template
                && route == "dev"
                && matches!(
                    run["event"].as_str(),
                    Some("workflow_dispatch" | "workflow_run")
                ) {
                let pub_config = self
                    .config(repo, workflow_sha)
                    .map_err(|e| e.at("event.workflow_config"))?;
                let check_config = &pub_config["check"];
                let selected = run["path"]
                    == format!(".github/workflows/{}", field(check_config, "file")?)
                    || check_config["pr_check_landings"] == true
                        && run["path"] == ".github/workflows/dependency-landing.yml";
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
                    return Ok(Plan::ignored());
                };
                Some(receipt)
            } else {
                None
            };
            let fixed = match &landing {
                Some(binding) => field(&binding.receipt, "sha")?,
                None if route == "dispatch" => workflow_sha,
                None => field(run, "head_sha")?,
            };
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
            let checked_main = if matches!(route.as_str(), Some("dev" | "main")) {
                let evidence = landing.as_ref().map(|v| &v.evidence);
                if evidence.is_some() {
                    check(
                        route == "dev" && config["kind"] == "copier",
                        "unconfigured landing release",
                    )?;
                }
                judge.run(run_request(
                    run,
                    repo,
                    field(run, "head_branch")?,
                    workflow,
                    fixed,
                    evidence,
                ))?;
                if let Some(done) = self.complete(repo, &latest, fixed, judge)? {
                    return Ok(done);
                }
                if route == "dev" {
                    if evidence.is_some() {
                        check(
                            config["check"]["dependency_landings"] == true,
                            "source did not configure landing releases",
                        )?;
                    }
                    check(sha(fixed), "invalid source commit")?;
                    let comparison = self.compare(repo, fixed, "dev")?;
                    judge.promotion(json!({"kind":"contains", "comparison":comparison}))?;
                    let tag = format!("v{version}");
                    let refs = self.get(repo, &format!("git/matching-refs/tags/{tag}"))?;
                    if judge.promotion(json!({"kind":"tag","tag":tag,"refs":refs}))? == true {
                        let release = self.get(repo, &format!("releases/tags/{tag}"))?;
                        if judge
                            .promotion(json!({"kind":"explicit","release":release,"tag":tag}))?
                            == true
                        {
                            let revision = self.reference(repo, &format!("tags/{tag}"))?;
                            self.contains(repo, &revision, "main", judge)?;
                            return Ok(Plan::complete(&tag, &revision));
                        }
                    }
                    let check_run = evidence
                        .and_then(|item| item.get("pr_check"))
                        .unwrap_or(run);
                    let number = integer(check_run, "run_number")?;
                    let mut result = Plan(vec![
                        ("mode", "preview".into()),
                        ("sha", fixed.into()),
                        ("tag", format!("{tag}-alpha.{number}")),
                    ]);
                    if let Some(binding) = landing {
                        result.0.push(("landing", sorted_json(&binding.receipt)?));
                    }
                    return Ok(result);
                }
                Some(fixed)
            } else {
                None
            };
            let consumer = &config["consumer"];
            let downstream = field(consumer, "repository")?;
            let branch = field(consumer, "branch")?;
            let consumer_workflow = field(consumer, "workflow")?;
            let observation = if source == PlanSource::Template {
                Adoption::from_event(event)?
            } else {
                None
            };
            let (adopted, accepted) = if let Some(fixed) = &observation {
                check(
                    route == "dispatch"
                        && fixed.repository == downstream
                        && fixed.workflow == consumer_workflow
                        && sha(&fixed.commit)
                        && fixed.run > 0
                        && fixed.attempt > 0,
                    "adoption does not identify the configured downstream workflow",
                )?;
                let run = self.attempts(downstream, fixed.run, fixed.attempt)?;
                self.contains(downstream, &fixed.commit, branch, judge)?;
                (fixed.commit.clone(), run)
            } else {
                let head = self.reference(downstream, &format!("heads/{branch}"))?;
                let accepted =
                    self.successful(downstream, branch, consumer_workflow, &head, source)?;
                (head, accepted)
            };
            judge.run(run_request(
                &accepted,
                downstream,
                branch,
                consumer_workflow,
                &adopted,
                None,
            ))?;
            let jobs = self.jobs(
                downstream,
                integer(&accepted, "id")?,
                integer(&accepted, "run_attempt")?,
            )?;
            judge.other("template-acceptance-v1", json!({"jobs":jobs,"sha":accepted["head_sha"],"required_jobs":consumer["jobs"],"step":consumer["step"]}))?;
            let selection = self.consumer_pin(&config, repo, &adopted, rolling, judge)?;
            let tag = selection[0].as_str().ok_or("invalid consumer tag")?;
            if let Some(fixed) = &observation {
                check(
                    tag == fixed.preview,
                    "downstream preview differs from the adoption",
                )?;
            }
            let mut checksums = selection[1].clone();
            let selected = self.reference(repo, &format!("tags/{tag}"))?;
            if let Some(done) = self.complete(repo, &latest, &selected, judge)? {
                return Ok(done);
            }
            if route == "dispatch" {
                check(
                    self.config(repo, &selected)? == source_config,
                    "adopted preview has a different release config",
                )?;
            }
            if source == PlanSource::Template && config.get("release_files").is_some() {
                for (name, bytes) in release_files(self.commands, repo, &selected, &config)? {
                    checksums[&name] = json!(format!("sha256:{}", crate::files::sha256(&bytes)));
                }
            }
            let landing_enabled = source == PlanSource::Template
                && config["kind"] == "copier"
                && config["check"]["dependency_landings"] == true;
            let release = if landing_enabled {
                self.public_preview(repo, tag, &checksums, judge)?
            } else {
                Value::Null
            };
            let (origin, evidence) = if source == PlanSource::OriginalScript {
                (
                    self.successful(repo, "dev", workflow, &selected, source)?,
                    None,
                )
            } else {
                self.preview_origin(repo, workflow, &selected, &release)?
            };
            let development = self.compare(repo, &selected, "dev")?;
            let main = self.compare(repo, "main", &selected)?;
            let mut request = json!({"kind":"adopted","checked_main":checked_main,"selected":selected,"tag":tag,"version":version,
                "repository":repo,"workflow":workflow,"origin":origin,"development":development,"main":main});
            if let Some(binding) = evidence {
                request["landing"] = binding;
            }
            judge.promotion(request)?;
            if !landing_enabled {
                self.public_preview(repo, tag, &checksums, judge)?;
            }
            let url = field(&accepted, "html_url")?;
            let proof = match &observation {
                Some(fixed) => format!("{url}/attempts/{}", fixed.attempt),
                None => url.to_owned(),
            };
            Ok(Plan(vec![
                ("mode", "stable".into()),
                ("sha", selected),
                ("tag", format!("v{version}")),
                ("preview", tag.into()),
                ("consumer", downstream.into()),
                ("adopted", adopted),
                ("proof", proof),
            ]))
        }
    }
    /// Execute the original workflow's event with an injectable GitHub boundary.
    pub fn select_event(
        api: &mut impl LandingApi,
        repo: &str,
        event_name: &str,
        event: &Value,
        workflow: Option<&str>,
    ) -> Result<Option<Value>, String> {
        if let Some(workflow) = workflow {
            check(
                event_name == "workflow_run",
                "expected a workflow_run for --pr-check WORKFLOW_PATH",
            )?;
            let run = &event["workflow_run"];
            let selected = api.pull_check(repo, workflow, run, true)?;
            if let Some((mut value, _)) = selected {
                value["pr_check_run"] = json!(integer(run, "id")?);
                value["pr_check_attempt"] = json!(integer(run, "run_attempt")?);
                return Ok(Some(value));
            }
            return Ok(None);
        }
        let recovered;
        let run = match event_name {
            "workflow_run" => &event["workflow_run"],
            "workflow_dispatch" => {
                let (run, attempt) = locator(field(&event["inputs"], "codeql_attempt")?, "")
                    .map_err(|_| "expected a CodeQL run ID and attempt")?;
                recovered =
                    api.checked_attempt(repo, run, attempt, "unexpected CodeQL run or attempt")?;
                &recovered
            }
            _ => return Err("unsupported landing event".into()),
        };
        let Some(mut selected) = api.codeql_select(repo, run)? else {
            check(
                event_name != "workflow_dispatch",
                "recovery requires a landed dependency merge by GitHub Actions",
            )?;
            return Ok(None);
        };
        selected["codeql_run"] = json!(integer(run, "id")?);
        selected["codeql_attempt"] = json!(integer(run, "run_attempt")?);
        Ok(Some(selected))
    }

    pub struct EventSource<'a, C> {
        pub commands: &'a mut C,
        pub authenticated: bool,
    }
    impl<C: Commands> LandingApi for EventSource<'_, C> {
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

    fn recovery_runs(
        api: &mut Github<'_, impl Commands>,
        repo: &str,
        path: &str,
    ) -> Result<Vec<Value>, String> {
        let pages = api.call(&[
            "api".into(),
            "--paginate".into(),
            "--slurp".into(),
            format!("repos/{repo}/{path}&per_page=100"),
        ])?;
        let total = integer(&pages[0], "total_count")?;
        let mut rows = Vec::new();
        for page in pages.as_array().ok_or("invalid paginated response")? {
            rows.extend_from_slice(
                page["workflow_runs"]
                    .as_array()
                    .ok_or("invalid response page")?,
            );
        }
        check(
            super::recovery_complete(rows.len(), total),
            "GitHub returned an incomplete run list",
        )?;
        Ok(rows)
    }

    // The CLI prints Python's insertion order. Serialize all field values through the
    // existing ASCII JSON encoder without re-sorting the object keys.
    fn ordered(fields: &[(&str, &Value)]) -> Result<String, String> {
        let pairs = fields
            .iter()
            .map(|(key, value)| Ok(format!("\"{key}\": {}", sorted_json(value)?)))
            .collect::<Result<Vec<_>, String>>()?;
        Ok(format!("{{{}}}", pairs.join(", ")))
    }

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
            pr["merged"] == true && sha(revision),
            &format!("PR #{n} has no completed merge"),
        )?;
        let rows = recovery_runs(
            &mut api,
            repo,
            &format!("actions/runs?event=dynamic&head_sha={revision}"),
        )?;
        let sources = rows
            .iter()
            .filter(|r| {
                super::recovery_source(
                    r["path"] == "dynamic/github-code-scanning/codeql",
                    r["head_sha"] == revision,
                    r["conclusion"] == "success",
                )
            })
            .collect::<Vec<_>>();
        let [source] = sources.as_slice() else {
            return Err(format!(
                "expected one successful CodeQL run for {revision}, found {}",
                sources.len()
            ));
        };
        let attempt = format!(
            "{}/{}",
            integer(source, "id")?,
            integer(source, "run_attempt")?
        );
        let selected = select_event(
            &mut api,
            repo,
            "workflow_dispatch",
            &json!({"inputs":{"codeql_attempt":attempt}}),
            None,
        )?
        .ok_or("recovery requires a landed dependency merge by GitHub Actions")?;
        check(
            selected["pr"] == n && selected["sha"] == revision,
            "selected landing differs from the requested PR",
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
            let query = query_value(&format!(">={}", field(source, "created_at")?));
            for run in recovery_runs(
                &mut api,
                repo,
                &format!("actions/workflows/{name}/runs?branch=dev&created={query}"),
            )? {
                if super::recovery_run(
                    run["display_title"] == title,
                    run["event"] == "workflow_dispatch",
                    run["event"] == "workflow_run",
                ) {
                    previous.push(ordered(&[
                        ("url", &run["html_url"]),
                        ("attempt", &run["run_attempt"]),
                        ("status", &run["status"]),
                        ("conclusion", &run["conclusion"]),
                    ])?);
                }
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
                writeln!(stderr, "Dispatching {repo}/{name} on dev for {title}")
                    .and_then(|_| stderr.flush())
                    .map_err(|e| e.to_string())?;
                let receipt = command(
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
                )?;
                Ok(format!(
                    "{prefix}, \"outcome\": \"dispatched\", \"workflow\": {quoted}, \"receipt\": {}}}",
                    sorted_json(&json!(receipt))?
                ))
            }
        }
    }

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
        fn component(text: &str) -> bool {
            text.as_bytes()
                .first()
                .is_some_and(u8::is_ascii_alphanumeric)
                && text
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
        }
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
    fn captured(bytes: &[u8]) -> &[u8] {
        let last = bytes.iter().rposition(|b| *b != b'\n').map_or(0, |i| i + 1);
        &bytes[..last]
    }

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
        let valid = sha(candidate) && sha(base);
        if mode == LandingMode::Prepare && !valid {
            return Ok(1);
        }
        let mut tip = String::new();
        let mut protected = false;
        let mut previous = Vec::new();
        for step in super::landing_steps(mode, matches!(operation, WorkflowGit::Prepare(Some(_)))) {
            let reply = match step {
                Tip => git(&["rev-parse", "HEAD"])?,
                Ancestor => git(&["merge-base", "--is-ancestor", candidate, &tip])?,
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
            // test "$(git rev-parse ...)" propagates the comparison status.
            if !matches!(step, Parent | Head | FirstParent) && reply.exit != 0 {
                return Ok(reply.exit);
            }
            let value = captured(&reply.stdout);
            match step {
                Tip => tip = String::from_utf8(value.to_vec()).map_err(|e| e.to_string())?,
                Ancestor => protected = true,
                Parent if !super::checkout_allowed(valid, protected, value == base.as_bytes()) => {
                    return Ok(1);
                }
                Head if value != candidate.as_bytes() => return Ok(1),
                FirstParent if value != base.as_bytes() => return Ok(1),
                Old | New => {
                    let WorkflowGit::Pin(_, action, output) = operation else {
                        unreachable!()
                    };
                    let selected = workflow_pins(&reply.stdout, action);
                    if step == Old {
                        previous = selected;
                        continue;
                    }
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
                _ => (),
            }
        }
        Ok(0)
    }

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

    pub fn run() -> Result<(), Failure> {
        run_source(
            &mut NativeJudge,
            PlanSource::Template,
            crate::publication::content::roadmap_commands,
        )
    }

    /// Execute the source distribution command, including its external release judges.
    pub fn run_script(judge: &mut impl PlanJudge) -> Result<(), Failure> {
        run_source(
            judge,
            PlanSource::OriginalScript,
            crate::publication::content::roadmap_commands,
        )
    }

    /// A source invocation already has its caller's command boundary, including stderr and PATH.
    pub fn run_original(
        commands: impl Commands,
        judge: &mut impl PlanJudge,
    ) -> Result<(), Failure> {
        run_source(judge, PlanSource::OriginalScript, || Ok(commands))
    }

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
