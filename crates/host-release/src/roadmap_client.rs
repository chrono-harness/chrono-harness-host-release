//! Execute requests selected by the roadmap through gh or the caller's Octokit client.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy)]
pub enum Method {
    Releases,
    Milestones,
    OpenIssues,
    History,
    Run(u64),
    CreateIssue,
    UpdateIssue(u64),
    CreateMilestone,
    GetMilestone(u64),
    UpdateMilestone(u64),
    GetLabel,
    CreateLabel,
}


pub enum ResultReference { None, Retain, Append }

impl Method {
    pub fn result_reference(self) -> (reference: ResultReference)
        ensures (reference is Retain) == (self is Milestones),
            (reference is Append) == (self is CreateMilestone),
            (reference is None) == (!(self is Milestones) && !(self is CreateMilestone)),
    {
        match self {
            Self::Milestones => ResultReference::Retain,
            Self::CreateMilestone => ResultReference::Append,
            _ => ResultReference::None,
        }
    }

    pub fn paginated(self) -> (pages: bool)
        ensures pages == (self is Releases || self is Milestones || self is OpenIssues || self is History),
    {
        matches!(self, Self::Releases | Self::Milestones | Self::OpenIssues | Self::History)
    }
}

#[derive(Clone, Copy)]
pub enum Completion { Done, Rejected, Failed }

pub fn completion(succeeded: bool, last_rejected: bool) -> (action: Completion)
    ensures (action is Done) == succeeded,
        (action is Rejected) == (!succeeded && last_rejected),
        (action is Failed) == (!succeeded && !last_rejected),
{
    if succeeded { Completion::Done } else if last_rejected { Completion::Rejected } else { Completion::Failed }
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::run;
#[cfg(not(verus_keep_ghost))]
pub(super) use native::{Client, Gh};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{LabelStep, WorkflowRun, reconcile_with, sync_issue_with};
    use super::{Completion, Method, ResultReference, completion};
    use crate::publication::{Commands, api};
    use serde::Deserialize;
    use serde_json::{Map, Value, json};
    use std::io::{BufRead, Write};

    impl Method {
        // verus-boundary 5c106f39e9bac330e93e5f3870f5312839b87e2735360b0b5cda4a83cf3da410 Encode the GitHub method, resource path and request fields.
        fn octokit(self) -> (&'static str, &'static str, Value) {
            match self {
                Self::Releases => ("repos", "listReleases", json!({"per_page":100})),
                Self::Milestones => (
                    "issues",
                    "listMilestones",
                    json!({"state":"all","per_page":100}),
                ),
                Self::OpenIssues => (
                    "issues",
                    "listForRepo",
                    json!({"state":"open","milestone":"none","per_page":100}),
                ),
                Self::History => (
                    "issues",
                    "listForRepo",
                    json!({"labels":"release-failure","state":"all","per_page":100}),
                ),
                Self::Run(id) => ("actions", "getWorkflowRun", json!({"run_id":id})),
                Self::CreateIssue => ("issues", "create", json!({})),
                Self::UpdateIssue(id) => ("issues", "update", json!({"issue_number":id})),
                Self::CreateMilestone => ("issues", "createMilestone", json!({})),
                Self::GetMilestone(id) => {
                    ("issues", "getMilestone", json!({"milestone_number":id}))
                }
                Self::UpdateMilestone(id) => {
                    ("issues", "updateMilestone", json!({"milestone_number":id}))
                }
                Self::GetLabel => ("issues", "getLabel", json!({"name":"release-failure"})),
                Self::CreateLabel => ("issues", "createLabel", json!({})),
            }
        }

        // verus-boundary 0f1e9618eff7d1a0d18b84b92eb638cd18c89b6e8566aadbca146e154b475491 Encode the GitHub method, resource path and request fields.
        fn route(self) -> (&'static str, String) {
            match self {
                Self::Releases => ("GET", "releases?per_page=100".into()),
                Self::Milestones => ("GET", "milestones?state=all&per_page=100".into()),
                Self::OpenIssues => (
                    "GET",
                    "issues?state=open&milestone=none&per_page=100".into(),
                ),
                Self::History => (
                    "GET",
                    "issues?labels=release-failure&state=all&per_page=100".into(),
                ),
                Self::Run(id) => ("GET", format!("actions/runs/{id}")),
                Self::CreateIssue => ("POST", "issues".into()),
                Self::UpdateIssue(id) => ("PATCH", format!("issues/{id}")),
                Self::CreateMilestone => ("POST", "milestones".into()),
                Self::GetMilestone(id) => ("GET", format!("milestones/{id}")),
                Self::UpdateMilestone(id) => ("PATCH", format!("milestones/{id}")),
                Self::GetLabel => ("GET", "labels/release-failure".into()),
                Self::CreateLabel => ("POST", "labels".into()),
            }
        }
    }

    pub trait Client {
        // verus-boundary d5305b6edf06ea47f1be034e314b1aabea26818ae9888f0d07a9e712f212e66f Translate the API response to the registered roadmap decision.
        fn decision<T>(
            &mut self,
            _command: &'static str,
            result: Result<T, String>,
        ) -> Result<T, String> {
            result
        }
        fn call(&mut self, method: Method, body: Option<Value>) -> Result<Value, String>;
        fn label(&mut self, step: LabelStep) -> Result<(i32, u16), String>;
    }

    // verus-boundary cfac30ae053c096c8b0b069af08ff54284e487eca2ea42f379255e2ec64d9f1b Encode the GitHub method, resource path and request fields.
    fn label_request(step: LabelStep) -> (Method, Option<Value>) {
        if matches!(step, LabelStep::Post) {
            (
                Method::CreateLabel,
                Some(
                    json!({"name":"release-failure","color":"b60205","description":"Failed product release run"}),
                ),
            )
        } else {
            (Method::GetLabel, None)
        }
    }

    pub struct Gh<'a, C> {
        pub commands: &'a mut C,
        pub repo: &'a str,
    }

    impl<C: Commands> Client for Gh<'_, C> {
        // verus-boundary 87162d9efe8d55f6bfc287216650f888576ff038cca49094ece92f33f1807c22 Exchange issue and label requests with the native GitHub client.
        fn call(&mut self, method: Method, body: Option<Value>) -> Result<Value, String> {
            let (verb, suffix) = method.route();
            let endpoint = format!("repos/{}/{suffix}", self.repo);
            if method.paginated() {
                let reply = self.commands.execute(
                    "gh",
                    &[
                        "api".into(),
                        "--paginate".into(),
                        "--slurp".into(),
                        endpoint.clone(),
                    ],
                )?;
                if reply.exit != 0 {
                    let target = if matches!(method, Method::History) {
                        "issue history"
                    } else {
                        &endpoint
                    };
                    return Err(format!("GitHub {target} exited {}", reply.exit));
                }
                if matches!(method, Method::Releases) {
                    // The CLI validates the full REST page before making another request.
                    let pages: Vec<Vec<super::super::LinkedRelease>> =
                        serde_json::from_slice(&reply.stdout).map_err(|e| e.to_string())?;
                    return serde_json::to_value(pages.into_iter().flatten().collect::<Vec<_>>())
                        .map_err(|e| e.to_string());
                }
                if matches!(method, Method::Milestones) {
                    // gh supplies a full REST collection. Preserve its eager schema check
                    // even if no milestone needs refreshing in the current release plan.
                    #[derive(Deserialize, serde::Serialize)]
                    struct NumberedMilestone {
                        title: String,
                        number: u64,
                    }
                    let pages: Vec<Vec<NumberedMilestone>> =
                        serde_json::from_slice(&reply.stdout).map_err(|e| e.to_string())?;
                    return serde_json::to_value(pages.into_iter().flatten().collect::<Vec<_>>())
                        .map_err(|e| e.to_string());
                }
                let pages: Vec<Vec<Value>> =
                    serde_json::from_slice(&reply.stdout).map_err(|e| e.to_string())?;
                return Ok(Value::Array(pages.into_iter().flatten().collect()));
            }
            let value = api(self.commands, verb, endpoint, body, false)?
                .ok_or("missing original API result")?;
            if matches!(method, Method::Run(_)) {
                let run: WorkflowRun =
                    serde_json::from_value(value).map_err(|err| err.to_string())?;
                return serde_json::to_value(run).map_err(|err| err.to_string());
            }
            Ok(value)
        }
        // verus-boundary 471e655095b87e5649998c6ed3814d899c9589db151cf0c451d171c32135d891 Exchange issue and label requests with the native GitHub client.
        fn label(&mut self, step: LabelStep) -> Result<(i32, u16), String> {
            let (method, body) = label_request(step);
            let (verb, suffix) = method.route();
            let mut args = vec![
                "api".into(),
                "--include".into(),
                "--method".into(),
                verb.into(),
                format!("repos/{}/{suffix}", self.repo),
            ];
            if let Some(body) = body {
                args.extend(["--input".into(), self.commands.body(&body)?]);
            }
            let reply = self.commands.execute("gh", &args)?;
            let (status, _, _) = super::super::super::release_document::split(&reply.stdout)?;
            Ok((reply.exit, status))
        }
    }

    #[derive(Deserialize)]
    #[serde(tag = "operation")]
    enum Input {
        #[serde(rename = "sync-roadmap")]
        Roadmap {
            #[serde(default)]
            repo: Map<String, Value>,
            plan: Option<Value>,
            event_tag: Option<String>,
        },
        #[serde(rename = "sync-release-issue")]
        Release {
            repo: Map<String, Value>,
            run_id: u64,
        },
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "snake_case")]
    enum Response {
        Data(Value),
        Error { status: Option<u16> },
    }

    // verus-boundary a93d08aecec6adfdee50c7a4aacc147a0866739eb7e4c04df25785498d6c119d Read and write the roadmap client wire protocol.
    fn read<T: serde::de::DeserializeOwned>(input: &mut impl BufRead) -> Result<T, String> {
        let mut line = String::new();
        if input.read_line(&mut line).map_err(|e| e.to_string())? == 0 {
            return Err("roadmap client closed the response stream".into());
        }
        serde_json::from_str(&line).map_err(|e| e.to_string())
    }

    // verus-boundary 0a8534e238a75a78b555fc2ec1fcd00fade5d738168849e0e19226dc81a98816 Read and write the roadmap client wire protocol.
    fn send(output: &mut impl Write, value: &Value) -> Result<(), String> {
        serde_json::to_writer(&mut *output, value).map_err(|e| e.to_string())?;
        output
            .write_all(b"\n")
            .and_then(|_| output.flush())
            .map_err(|e| e.to_string())
    }

    struct Octokit<'a, R, W> {
        repo: Map<String, Value>,
        input: &'a mut R,
        output: &'a mut W,
        rejected: bool,
    }

    impl<R: BufRead, W: Write> Octokit<'_, R, W> {
        // verus-boundary 36e665693529f03046c7c1e8fab43e3704f1a26ee3b89108a89291b1d700933f Read and write the roadmap client wire protocol.
        fn exchange(&mut self, method: Method, body: Option<Value>) -> Result<Response, String> {
            self.rejected = false;
            let (namespace, name, extra) = method.octokit();
            let mut params = self.repo.clone();
            for fields in [Some(extra), body].into_iter().flatten() {
                if let Value::Object(fields) = fields {
                    params.extend(fields);
                }
            }
            let mut request = json!({"namespace":namespace,"method":name,"paginate":method.paginated(),"params":params});
            match method.result_reference() {
                ResultReference::Retain => request["result_ref"] = json!("milestones"),
                ResultReference::Append => request["append_result_to"] = json!("milestones"),
                ResultReference::None => (),
            }
            send(self.output, &request)?;
            let response = read(self.input)?;
            self.rejected = matches!(response, Response::Error { .. });
            Ok(response)
        }
    }

    impl<R: BufRead, W: Write> Client for Octokit<'_, R, W> {
        // verus-boundary 6732678f497c729bef66382e8bc415145a745853ac81bebb57abeae2f906c592 Translate the API response to the registered roadmap decision.
        fn decision<T>(
            &mut self,
            command: &'static str,
            result: Result<T, String>,
        ) -> Result<T, String> {
            if result.is_err() {
                send(
                    self.output,
                    &json!({"failed_command":command,"error":{
                        "message":format!("Command failed: chrono-host-release {command}"),
                        "status":2,"signal":null,"output":[null,"",null],"stdout":"","stderr":null
                    }}),
                )?;
            }
            result
        }
        // verus-boundary cf34d69cd4ad444399af36a386248fe70e0663d080bd5e1d3d9262931da101f2 Exchange issue and label requests with the native GitHub client.
        fn call(&mut self, method: Method, body: Option<Value>) -> Result<Value, String> {
            match self.exchange(method, body)? {
                Response::Data(value) => Ok(value),
                Response::Error { .. } => Err("GitHub client rejected request".into()),
            }
        }

        // verus-boundary b773b06e1e99811523a76df6b1f6ec844de85b79455f76a229663967de2e36d5 Exchange issue and label requests with the native GitHub client.
        fn label(&mut self, step: LabelStep) -> Result<(i32, u16), String> {
            let (method, body) = label_request(step);
            match self.exchange(method, body)? {
                Response::Data(_) => Ok((0, 200)),
                Response::Error { status } => Ok((1, status.unwrap_or(0))),
            }
        }
    }

    // verus-boundary ee0ace6269f07622275c3dab1a8eb9066ef1736c151de51ab9df3022b4fcd289 Read and write the roadmap client wire protocol.
    pub fn run(
        mut input: impl BufRead,
        mut output: impl Write,
        english: bool,
    ) -> Result<i32, String> {
        let start: Input = read(&mut input)?;
        let (Input::Roadmap { repo, .. } | Input::Release { repo, .. }) = &start;
        let mut client = Octokit {
            repo: repo.clone(),
            input: &mut input,
            output: &mut output,
            rejected: false,
        };
        let result = match start {
            Input::Roadmap {
                plan, event_tag, ..
            } => reconcile_with(&mut client, plan.as_ref(), event_tag.as_deref(), english),
            Input::Release { run_id, .. } => sync_issue_with(&mut client, run_id, english),
        };
        match completion(result.is_ok(), client.rejected) {
            Completion::Done => {
                send(&mut output, &json!({"done":true}))?;
                Ok(0)
            }
            Completion::Rejected => {
                send(&mut output, &json!({"rejected":true}))?;
                Ok(2)
            }
            Completion::Failed => result.map(|()| 0),
        }
    }
}
