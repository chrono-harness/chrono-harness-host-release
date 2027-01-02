//! Execute requests selected by the roadmap through gh or the caller's Octokit client.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
verus! {
pub open spec fn page_rows<T>(pages: Seq<Vec<T>>) -> Seq<T>
    decreases pages.len(),
{
    if pages.len() == 0 { seq![] }
    else { pages[0]@ + page_rows(pages.drop_first()) }
}

/// Empty pages do not terminate a slurped collection. Move rows in wire order.
pub(crate) fn flatten_pages<T>(pages: Vec<Vec<T>>) -> (rows: Vec<T>)
    ensures rows@ == page_rows(pages@),
{
    let mut rows = Vec::new();
    let mut iter = pages.into_iter();
    loop
        invariant rows@ + page_rows(iter.remaining()) == page_rows(pages@),
        decreases iter.remaining().len(),
    {
        let ghost before = iter.remaining();
        let Some(mut page) = iter.next() else { return rows; };
        assert(page_rows(before) == page@ + page_rows(iter.remaining()));
        rows.append(&mut page);
    }
}

/// A failed gh command may still have emitted well-formed pages. Its exit
/// takes precedence over every decoder, including the history request.
pub(crate) fn page_response<'a, T, R, M, I, F>(
    method: Method, exit: i32, bytes: &'a [u8], releases: R, milestones: M, issues: I, failure: F,
) -> (out: Result<T, String>)
    where R: FnOnce(&'a [u8]) -> Result<T, String>,
          M: FnOnce(&'a [u8]) -> Result<T, String>,
          I: FnOnce(&'a [u8]) -> Result<T, String>,
          F: FnOnce(bool, i32) -> String,
    requires
        exit != 0 ==> failure.requires((method is History, exit)),
        exit == 0 && method is Releases ==> releases.requires((bytes,)),
        exit == 0 && method is Milestones ==> milestones.requires((bytes,)),
        exit == 0 && !(method is Releases) && !(method is Milestones) ==> issues.requires((bytes,)),
    ensures
        if exit != 0 { out matches Err(e) && failure.ensures((method is History, exit), e) }
        else if method is Releases { releases.ensures((bytes,), out) }
        else if method is Milestones { milestones.ensures((bytes,), out) }
        else { issues.ensures((bytes,), out) },
{
    if exit != 0 {
        return Err(failure(matches!(method, Method::History), exit));
    }
    match method {
        Method::Releases => releases(bytes),
        Method::Milestones => milestones(bytes),
        _ => issues(bytes),
    }
}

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
pub(crate) enum Fields {
    Empty, Pages, Milestones, OpenIssues, History, Run(u64), Issue(u64), Milestone(u64), Label,
}

impl Method {
    pub(crate) fn octokit_request(self) -> (out:(&'static str,&'static str,Fields))
        ensures out == match self {
            Self::Releases => ("repos","listReleases",Fields::Pages),
            Self::Milestones => ("issues","listMilestones",Fields::Milestones),
            Self::OpenIssues => ("issues","listForRepo",Fields::OpenIssues),
            Self::History => ("issues","listForRepo",Fields::History),
            Self::Run(id) => ("actions","getWorkflowRun",Fields::Run(id)),
            Self::CreateIssue => ("issues","create",Fields::Empty),
            Self::UpdateIssue(id) => ("issues","update",Fields::Issue(id)),
            Self::CreateMilestone => ("issues","createMilestone",Fields::Empty),
            Self::GetMilestone(id) => ("issues","getMilestone",Fields::Milestone(id)),
            Self::UpdateMilestone(id) => ("issues","updateMilestone",Fields::Milestone(id)),
            Self::GetLabel => ("issues","getLabel",Fields::Label),
            Self::CreateLabel => ("issues","createLabel",Fields::Empty),
        },
    {
        match self {
            Self::Releases => ("repos","listReleases",Fields::Pages),
            Self::Milestones => ("issues","listMilestones",Fields::Milestones),
            Self::OpenIssues => ("issues","listForRepo",Fields::OpenIssues),
            Self::History => ("issues","listForRepo",Fields::History),
            Self::Run(id) => ("actions","getWorkflowRun",Fields::Run(id)),
            Self::CreateIssue => ("issues","create",Fields::Empty),
            Self::UpdateIssue(id) => ("issues","update",Fields::Issue(id)),
            Self::CreateMilestone => ("issues","createMilestone",Fields::Empty),
            Self::GetMilestone(id) => ("issues","getMilestone",Fields::Milestone(id)),
            Self::UpdateMilestone(id) => ("issues","updateMilestone",Fields::Milestone(id)),
            Self::GetLabel => ("issues","getLabel",Fields::Label),
            Self::CreateLabel => ("issues","createLabel",Fields::Empty),
        }
    }

    pub(crate) fn rest_request(self) -> (out:(&'static str,&'static str,Option<u64>))
        ensures out == match self {
            Self::Releases => ("GET","releases?per_page=100",None),
            Self::Milestones => ("GET","milestones?state=all&per_page=100",None),
            Self::OpenIssues => ("GET","issues?state=open&milestone=none&per_page=100",None),
            Self::History => ("GET","issues?labels=release-failure&state=all&per_page=100",None),
            Self::Run(id) => ("GET","actions/runs/",Some(id)),
            Self::CreateIssue => ("POST","issues",None),
            Self::UpdateIssue(id) => ("PATCH","issues/",Some(id)),
            Self::CreateMilestone => ("POST","milestones",None),
            Self::GetMilestone(id) => ("GET","milestones/",Some(id)),
            Self::UpdateMilestone(id) => ("PATCH","milestones/",Some(id)),
            Self::GetLabel => ("GET","labels/release-failure",None),
            Self::CreateLabel => ("POST","labels",None),
        },
    {
        match self {
            Self::Releases => ("GET","releases?per_page=100",None),
            Self::Milestones => ("GET","milestones?state=all&per_page=100",None),
            Self::OpenIssues => ("GET","issues?state=open&milestone=none&per_page=100",None),
            Self::History => ("GET","issues?labels=release-failure&state=all&per_page=100",None),
            Self::Run(id) => ("GET","actions/runs/",Some(id)),
            Self::CreateIssue => ("POST","issues",None),
            Self::UpdateIssue(id) => ("PATCH","issues/",Some(id)),
            Self::CreateMilestone => ("POST","milestones",None),
            Self::GetMilestone(id) => ("GET","milestones/",Some(id)),
            Self::UpdateMilestone(id) => ("PATCH","milestones/",Some(id)),
            Self::GetLabel => ("GET","labels/release-failure",None),
            Self::CreateLabel => ("POST","labels",None),
        }
    }
}

pub(crate) fn label_action(step:super::LabelStep)
    -> (out:(Method,Option<(&'static str,&'static str,&'static str)>))
    ensures out == if step is Post {
        (Method::CreateLabel,Some(("release-failure","b60205","Failed product release run")))
    } else { (Method::GetLabel,None) },
{
    if matches!(step,super::LabelStep::Post) {
        (Method::CreateLabel,Some(("release-failure","b60205","Failed product release run")))
    } else { (Method::GetLabel,None) }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "snake_case"))]
enum Response<T> {
    Data(T),
    Error { status:Option<u16> },
}

fn response_data<T>(response:Response<T>) -> (out:Result<T,String>)
    ensures match response {
        Response::Data(value) => out == Ok(value),
        Response::Error{..} => out matches Err(error) && error@ == "GitHub client rejected request"@,
    },
{
    match response {
        Response::Data(value) => Ok(value),
        Response::Error{..} => Err("GitHub client rejected request".to_string()),
    }
}

fn response_status<T>(response:Response<T>) -> (out:(i32,u16))
    ensures out == match response {
        Response::Data(_) => (0i32,200u16),
        Response::Error{status:Some(status)} => (1i32,status),
        Response::Error{status:None} => (1i32,0u16),
    },
{
    match response {
        Response::Data(_) => (0,200),
        Response::Error{status} => (1,status.unwrap_or(0)),
    }
}

pub(crate) fn read_frame<T,D>(read:Result<(usize,String),String>, decode:D) -> (out:Result<T,String>)
    where D:FnOnce(String)->Result<T,String>,
    requires match read {
        Ok((n,line)) if n > 0 => decode.requires((line,)),
        _ => true,
    },
    ensures match read {
        Err(error) => out == Err(error),
        Ok((n,line)) => if n == 0 {
            out matches Err(e) && e@ == "roadmap client closed the response stream"@
        } else { decode.ensures((line,),out) },
    },
{
    let (count,line) = read?;
    if count == 0 { return Err("roadmap client closed the response stream".to_string()); }
    decode(line)
}

/// Keep one writer through encoding, line termination and flushing.
pub(crate) fn send_frame<W,E,N,F>(writer:W, encode:E, newline:N, flush:F)
    -> (out:Result<(),String>)
    where E:FnOnce(W)->Result<W,String>, N:FnOnce(W)->Result<W,String>, F:FnOnce(W)->Result<(),String>,
    requires encode.requires((writer,)),
        forall|w:W| #[trigger] encode.ensures((writer,),Ok(w)) ==> newline.requires((w,)),
        forall|w:W,next:W| #[trigger] encode.ensures((writer,),Ok(w)) && #[trigger] newline.ensures((w,),Ok(next))
            ==> flush.requires((next,)),
    ensures (out matches Err(e) && encode.ensures((writer,),Err(e))) ||
        exists|w:W| #[trigger] encode.ensures((writer,),Ok(w)) && (
            (out matches Err(e) && newline.ensures((w,),Err(e))) ||
            exists|next:W| #[trigger] newline.ensures((w,),Ok(next)) && flush.ensures((next,),out)
        ),
{
    let encoded = encode(writer);
    assert(encode.ensures((writer,),encoded));
    let w = encoded?;
    assert(encode.ensures((writer,),Ok(w)));
    let terminated = newline(w);
    assert(newline.ensures((w,),terminated));
    let next = terminated?;
    assert(newline.ensures((w,),Ok(next)));
    let result = flush(next);
    assert(flush.ensures((next,),result));
    result
}

/// A diagnostic frame is secondary to the decision error it describes.
pub(crate) fn report_decision<T,F>(result:Result<T,String>, command:&'static str, report:F) -> (out:Result<T,String>)
    where F:FnOnce(&'static str)->Result<(),String>,
    requires result is Err ==> report.requires((command,)),
    ensures out == result,
        result is Err ==> exists|written:Result<(),String>| #[trigger] report.ensures((command,),written),
{
    if result.is_err() {
        let written = report(command);
        assert(report.ensures((command,),written));
    }
    result
}

pub(crate) fn label_observation<T,D>(reply:Result<(i32,T),String>, decode:D) -> (out:Result<(i32,u16),String>)
    where D:FnOnce(T)->Result<u16,String>,
    requires match reply {
        Ok((_,bytes)) => decode.requires((bytes,)),
        Err(_) => true,
    },
    ensures match reply {
        Err(e) => out == Err(e),
        Ok((exit,bytes)) => match out {
            Ok((code,http)) => code==exit && decode.ensures((bytes,),Ok(http)),
            Err(e) => decode.ensures((bytes,),Err(e)),
        },
    },
{
    let (exit,bytes) = reply?;
    Ok((exit,decode(bytes)?))
}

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
        // verus-boundary 365d65de10eb36f8c7be66378c8195acc03a5da3e3609feb188f4d497be045a2 Encode the GitHub method, resource path and request fields.
        fn octokit(self) -> (&'static str, &'static str, Value) {
            let (namespace, name, fields) = self.octokit_request();
            let params = match fields {
                super::Fields::Empty => json!({}),
                super::Fields::Pages => json!({"per_page":100}),
                super::Fields::Milestones => json!({"state":"all","per_page":100}),
                super::Fields::OpenIssues => {
                    json!({"state":"open","milestone":"none","per_page":100})
                }
                super::Fields::History => {
                    json!({"labels":"release-failure","state":"all","per_page":100})
                }
                super::Fields::Run(id) => json!({"run_id":id}),
                super::Fields::Issue(id) => json!({"issue_number":id}),
                super::Fields::Milestone(id) => json!({"milestone_number":id}),
                super::Fields::Label => json!({"name":"release-failure"}),
            };
            (namespace, name, params)
        }

        // verus-boundary 0ff74a43525cb7e66fd68a384322d01eba535e89810c9f5b1674e1f1db009477 Encode the GitHub method, resource path and request fields.
        fn route(self) -> (&'static str, String) {
            let (verb, suffix, id) = self.rest_request();
            (
                verb,
                match id {
                    Some(id) => format!("{suffix}{id}"),
                    None => suffix.into(),
                },
            )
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

    // verus-boundary 0c357cec73bf7b53e5ac73b0cb4f8a5a488c5b054071fd729d2e750f180beb82 Encode the GitHub method, resource path and request fields.
    fn label_request(step: LabelStep) -> (Method, Option<Value>) {
        let (method, fields) = super::label_action(step);
        (method, fields.map(|(name,color,description)| json!({"name":name,"color":color,"description":description})))
    }

    pub struct Gh<'a, C> {
        pub commands: &'a mut C,
        pub repo: &'a str,
    }

    // verus-boundary 4909f8e7bfd767655e5cf9b422096b9e70744e853671bbbace6f1e4425285666 Deserialize every gh REST row in the selected schema and serialize its projected fields.
    fn decode_pages<T: serde::de::DeserializeOwned + serde::Serialize>(
        bytes: &[u8],
    ) -> Result<Value, String> {
        let pages: Vec<Vec<T>> = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        serde_json::to_value(super::flatten_pages(pages)).map_err(|e| e.to_string())
    }

    impl<C: Commands> Client for Gh<'_, C> {
        // verus-boundary 5c2df9371a41cff7bbdbbba4f94eecf90496e8b18458b58e784e6e070bf9efc1 Exchange issue and label requests with the native GitHub client.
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
                // gh supplies complete REST rows. Octokit has its own result-reference protocol.
                #[derive(Deserialize, serde::Serialize)]
                struct NumberedMilestone {
                    title: String,
                    number: u64,
                }
                return super::page_response(
                    method,
                    reply.exit,
                    &reply.stdout,
                    decode_pages::<super::super::LinkedRelease>,
                    decode_pages::<NumberedMilestone>,
                    |bytes| {
                        let pages: Vec<Vec<Value>> =
                            serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
                        Ok(Value::Array(super::flatten_pages(pages)))
                    },
                    |history, code| {
                        let target = if history { "issue history" } else { &endpoint };
                        format!("GitHub {target} exited {code}")
                    },
                );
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
        // verus-boundary 1bd4802429dc312443d5de9b76bc824a9f5a722b26618055283bed1284809cbf Exchange issue and label requests with the native GitHub client.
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
            super::label_observation(
                self.commands
                    .execute("gh", &args)
                    .map(|reply| (reply.exit, reply.stdout)),
                |bytes| {
                    super::super::super::release_document::split(&bytes)
                        .map(|(status, _, _)| status)
                },
            )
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

    use super::Response;

    // verus-boundary 03be8908f77f97fcaa9351f76f53c2cee33a26d8a526a8887d1b075bdc62b3cb Read and write the roadmap client wire protocol.
    fn read<T: serde::de::DeserializeOwned>(input: &mut impl BufRead) -> Result<T, String> {
        let mut line = String::new();
        let read = input
            .read_line(&mut line)
            .map(|count| (count, line))
            .map_err(|e| e.to_string());
        super::read_frame(read, |line| {
            serde_json::from_str(&line).map_err(|e| e.to_string())
        })
    }

    // verus-boundary 932aad04b7e436031b6679ad406278660aca34e78da85f334c36276f26ba016d Read and write the roadmap client wire protocol.
    fn send(output: &mut impl Write, value: &Value) -> Result<(), String> {
        super::send_frame(
            output,
            |writer| {
                serde_json::to_writer(&mut *writer, value)
                    .map(|()| writer)
                    .map_err(|e| e.to_string())
            },
            |writer| {
                writer
                    .write_all(b"\n")
                    .map(|()| writer)
                    .map_err(|e| e.to_string())
            },
            |writer| writer.flush().map_err(|e| e.to_string()),
        )
    }

    struct Octokit<'a, R, W> {
        repo: Map<String, Value>,
        input: &'a mut R,
        output: &'a mut W,
        rejected: bool,
    }

    impl<R: BufRead, W: Write> Octokit<'_, R, W> {
        // verus-boundary c967f5a729bdb31334ff93378a3847f0b65f9937498597903483591352966b41 Read and write the roadmap client wire protocol.
        fn exchange(
            &mut self,
            method: Method,
            body: Option<Value>,
        ) -> Result<Response<Value>, String> {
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
        // verus-boundary df189028bbf6258ebf9589f681ea2193b8cc4e31675c38328aa8c2075c851946 Translate the API response to the registered roadmap decision.
        fn decision<T>(
            &mut self,
            command: &'static str,
            result: Result<T, String>,
        ) -> Result<T, String> {
            super::report_decision(result, command, |command| {
                send(
                    self.output,
                    &json!({"failed_command":command,"error":{
                        "message":format!("Command failed: chrono-host-release {command}"),
                        "status":2,"signal":null,"output":[null,"",null],"stdout":"","stderr":null
                    }}),
                )
            })
        }
        // verus-boundary 12236843db871a2c7896e14231e1aba5c583a7aa4223087fc4040be1addc919e Exchange issue and label requests with the native GitHub client.
        fn call(&mut self, method: Method, body: Option<Value>) -> Result<Value, String> {
            self.exchange(method, body).and_then(super::response_data)
        }

        // verus-boundary bc34cb829153f736dac7afce87c5323d20c7f4c944ecd66d9bace7431f34070a Exchange issue and label requests with the native GitHub client.
        fn label(&mut self, step: LabelStep) -> Result<(i32, u16), String> {
            let (method, body) = label_request(step);
            self.exchange(method, body).map(super::response_status)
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
