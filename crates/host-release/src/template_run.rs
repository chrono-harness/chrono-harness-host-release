//! Read the selected GitHub run and its expected identity from the publisher.
#[cfg(verus_keep_ghost)]
use super::{delivery, graphic_token, same_text, template_build};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{delivery, graphic_token, same_text, template_build};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// The receipt chooses an upload. Keep its identifiers separate from both
/// the current workflow and GitHub's observations.
pub(crate) struct BuildReceipt<'a> {
    pub run: u64,
    pub selected: u64,
    pub attempt: u64,
    pub current: u64,
    pub artifact: u64,
    pub head: &'a str,
    pub archive: &'a str,
    pub file: &'a str,
    pub downloaded: &'a str,
}

pub(crate) struct BuildJob<'a> {
    pub id: Option<u64>,
    pub run: Option<u64>,
    pub attempt: Option<u64>,
    pub evidence: delivery::JobEvidence<'a>,
}

pub(crate) struct Upload<'a> {
    pub id: Option<u64>,
    pub expired: Option<bool>,
    pub size: Option<u64>,
    pub run: Option<u64>,
    pub texts: &'a [(Option<&'a str>, &'a str)],
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum OriginError { Selection, Workflow, Missing, Job, Artifact, Download }

pub(crate) open spec fn job_passes(job:BuildJob, r:&BuildReceipt, name:&str) -> bool {
    delivery::positive_spec(job.id) && job.run == Some(r.run) && job.attempt == Some(r.attempt)
        && job.evidence.passes(name, r.head, "Build and exercise the release binary")
        && job.evidence.passes(name, r.head, "Upload the exercised binary")
}

pub(crate) open spec fn original_upload(a:&Upload, r:&BuildReceipt) -> bool {
    r.archive.spec_bytes().len() == 64 && delivery::lower_hex(r.archive.spec_bytes())
        && r.artifact > 0 && a.id == Some(r.artifact) && a.expired == Some(false)
        && delivery::positive_spec(a.size) && a.run == Some(r.run)
        && forall|i:int| 0 <= i < a.texts.len() ==> delivery::text_pair(a.texts@[i])
}

/// The provider's final exact-name match wins, even when a previous job passed.
pub(crate) fn build_origin<'a, F:Fn(usize)->BuildJob<'a>>(
    r:&BuildReceipt, run:Option<u64>, attempt:Option<u64>, texts:&[(Option<&str>, &str)],
    event:Option<&str>, head:Option<&[u8]>, names:&[Option<&str>], name:&str, read:F, a:&Upload,
) -> (out:Result<usize,OriginError>)
    requires forall|i:usize| i < names.len() ==> read.requires((i,)),
    ensures
        if r.run == 0 || r.selected != r.run || r.attempt == 0 || r.current < r.attempt || r.artifact == 0 {
            out == Err::<usize,OriginError>(OriginError::Selection)
        } else if run != Some(r.run) || attempt != Some(r.attempt)
            || (exists|i:int| 0 <= i < texts.len() && !delivery::text_pair(texts@[i]))
            || !(delivery::text_pair((event,"workflow_run")) || delivery::text_pair((event,"workflow_dispatch")))
            || !(head matches Some(h) && delivery::release_oid(h@)) {
            out == Err::<usize,OriginError>(OriginError::Workflow)
        } else {
            match out {
                Err(OriginError::Missing) => forall|j:int| 0 <= j < names.len()
                    ==> !delivery::text_pair((#[trigger] names@[j], name)),
                _ => exists|i:usize, job:BuildJob<'a>| i < names.len()
                    && delivery::text_pair((names@[i as int], name))
                    && (forall|j:int| i < j < names.len() ==> !delivery::text_pair((#[trigger] names@[j], name)))
                    && #[trigger] read.ensures((i,), job)
                    && out == (if !job_passes(job,r,name) { Err(OriginError::Job) }
                        else if !original_upload(a,r) { Err(OriginError::Artifact) }
                        else if r.file.spec_bytes().len() != 64 || !delivery::lower_hex(r.file.spec_bytes())
                            || r.file@ != r.downloaded@ { Err(OriginError::Download) }
                        else { Ok(i) }),
            }
        },
{
    if !delivery::producing_attempt(r.run, r.selected, r.attempt, r.current) || r.artifact == 0 {
        return Err(OriginError::Selection);
    }
    let fields = [(run,r.run), (attempt,r.attempt)];
    if !delivery::promotion_run(&fields, texts, event, head) {
        assert((forall|i:int| 0 <= i < fields.len() ==> fields@[i].0 == Some(fields@[i].1))
            <==> (run == Some(r.run) && attempt == Some(r.attempt))) by {
            if run == Some(r.run) && attempt == Some(r.attempt) {
                assert forall|j:int| 0 <= j < fields.len() implies fields@[j].0 == Some(fields@[j].1)
                    by { assert(j == 0 || j == 1); }
            }
        }
        return Err(OriginError::Workflow);
    }
    let Some(index) = delivery::last_job_named(names, name) else { return Err(OriginError::Missing); };
    let job = read(index);
    assert(read.ensures((index,), job));
    if !delivery::positive(job.id) || job.run != Some(r.run) || job.attempt != Some(r.attempt)
        || !job.evidence.exercised(name, r.head, "Build and exercise the release binary")
        || !job.evidence.exercised(name, r.head, "Upload the exercised binary") {
        return Err(OriginError::Job);
    }
    let owner = [(a.run, r.run)];
    assert((forall|i:int| 0 <= i < owner.len() ==> owner@[i].0 == Some(owner@[i].1))
        == (a.run == Some(r.run)));
    if !delivery::valid_digest(r.archive)
        || !delivery::promotion_artifact(a.id, Some(r.artifact), a.expired, a.size, &owner, a.texts) {
        return Err(OriginError::Artifact);
    }
    if !delivery::valid_digest(r.file) || !same_text(r.file, r.downloaded) {
        return Err(OriginError::Download);
    }
    Ok(index)
}

/// Check identity precedes both builds. Preserve platform order and the first error.
pub(crate) fn origin_pair<T, M, L>(id:u64, attempt:u64, actual:Option<u64>, observed:Option<u64>,
    mac:M, linux:L) -> (out:Result<[T;2],String>)
    where M:FnOnce()->Result<T,String>, L:FnOnce()->Result<T,String>,
    requires
        id > 0 && attempt > 0 && actual == Some(id) && observed == Some(attempt) ==> mac.requires(()),
        id > 0 && attempt > 0 && actual == Some(id) && observed == Some(attempt)
            && (exists|first:T| mac.ensures((),Ok(first))) ==> linux.requires(()),
    ensures
        if id == 0 || attempt == 0 || actual != Some(id) || observed != Some(attempt) {
            out matches Err(e) && e@ == "different check attempt"@
        } else {
            match out {
                Err(e) => mac.ensures((),Err(e)) ||
                    ((exists|first:T| mac.ensures((),Ok(first))) && linux.ensures((),Err(e))),
                Ok(rows) => mac.ensures((),Ok(rows@[0])) && linux.ensures((),Ok(rows@[1])),
            }
        },
{
    if id == 0 || attempt == 0 || actual != Some(id) || observed != Some(attempt) {
        return Err("different check attempt".to_string());
    }
    let first = mac()?;
    let second = linux()?;
    Ok([first, second])
}
pub fn page_failure(status: u16, limited: bool) -> (out: Option<&'static str>)
    ensures
        out.is_none() == (status != 401 && status != 403 && status != 429),
        status == 429 || (status == 403 && limited) ==>
            out.is_some() && out.unwrap()@ == "GitHub API rate limit reached."@,
        status == 401 || (status == 403 && !limited) ==>
            out.is_some() && out.unwrap()@ == "GitHub API access denied."@,
{
    if status == 429 || (status == 403 && limited) { Some("GitHub API rate limit reached.") }
    else if status == 401 || status == 403 { Some("GitHub API access denied.") }
    else { None }
}

pub fn landing_event(branch: &str, event: &str, run: u64, attempt: u64, upstream: u64, upstream_attempt: u64) -> (ok: bool)
    ensures ok == (branch@ == "dev"@ && (event@ == "workflow_run"@ || event@ == "workflow_dispatch"@)
        && run > 0 && attempt > 0 && upstream > 0 && upstream_attempt > 0),
{
    same_text(branch, "dev") && (same_text(event, "workflow_run") || same_text(event, "workflow_dispatch"))
        && run > 0 && attempt > 0 && upstream > 0 && upstream_attempt > 0
}

/// Each call records exactly one observation at the requested page.
pub trait InstallPageReader<E> {
    spec fn history(&self) -> Seq<(u64, Result<bool, E>)>;
    fn read(&mut self, page: u64) -> (response: Result<bool, E>)
        ensures final(self).history() == old(self).history().push((page, response));
}

pub enum PageEnd<E> { Complete, Failed(E), Exhausted }

/// Every preceding page had a next link. The last response decides the outcome.
pub fn collect_install_pages<E, R: InstallPageReader<E>>(reader: &mut R) -> (end: PageEnd<E>)
    ensures ({
        let start = old(reader).history().len() as int;
        let h = final(reader).history();
        &&& h.len() > start
        &&& h.take(start) == old(reader).history()
        &&& forall|i: int| start <= i < h.len() ==> (#[trigger] h[i]).0 == i - start + 1
        &&& forall|i: int| start <= i < h.len() - 1 ==> (#[trigger] h[i]).1 == Ok::<bool,E>(true)
        &&& match end {
            PageEnd::Complete => h.last().1 == Ok::<bool,E>(false),
            PageEnd::Failed(e) => h.last().1 == Err::<bool,E>(e),
            PageEnd::Exhausted => h.last().1 == Ok::<bool,E>(true) && h.last().0 == u64::MAX,
        }
    }),
{
    let ghost start = reader.history().len() as int;
    let mut page: u64 = 1;
    loop
        invariant
            start == old(reader).history().len(),
            1 <= page,
            page == reader.history().len() - start + 1,
            reader.history().take(start) == old(reader).history(),
            forall|i: int| start <= i < reader.history().len() ==> (#[trigger] reader.history()[i]).0 == i - start + 1,
            forall|i: int| start <= i < reader.history().len() ==> (#[trigger] reader.history()[i]).1 == Ok::<bool,E>(true),
        decreases u64::MAX - page,
    {
        let ghost before = reader.history();
        let result = reader.read(page);
        assert(reader.history().take(start) =~= before.take(start));
        match result {
            Err(e) => return PageEnd::Failed(e),
            Ok(false) => return PageEnd::Complete,
            Ok(true) if page == u64::MAX => return PageEnd::Exhausted,
            Ok(true) => page += 1,
        }
    }
}

/// A read error belongs to the input stream. Decode only the complete bytes.
pub(crate) fn decode_input<T,D>(read:Result<Vec<u8>,String>, decode:D)
    -> (out:Result<T,String>)
    where D:FnOnce(Vec<u8>)->Result<T,String>,
    requires read matches Ok(bytes) ==> decode.requires((bytes,)),
    ensures match read {
        Err(error) => out == Err(error),
        Ok(bytes) => decode.ensures((bytes,),out),
    },
{
    decode(read?)
}

pub(crate) trait InstallTagSyntax {
    type Pre;

    spec fn prefix_spec<'a>(&self, tag:&'a str) -> Option<&'a str>;
    spec fn split_spec<'a>(&self, text:&'a str, delimiter:char) -> Option<(&'a str, &'a str)>;
    spec fn build_spec(&self, text:&str) -> bool;
    spec fn pre_spec(&self, text:&str) -> Option<Self::Pre>;

    fn prefix<'a>(&self, tag:&'a str) -> (out:Option<&'a str>)
        ensures out == self.prefix_spec(tag);
    fn split<'a>(&self, text:&'a str, delimiter:char) -> (out:Option<(&'a str,&'a str)>)
        ensures out == self.split_spec(text,delimiter);
    fn build(&self, text:&str) -> (out:bool)
        ensures out == self.build_spec(text);
    fn pre(&self, text:&str) -> (out:Option<Self::Pre>)
        ensures out == self.pre_spec(text);
}

pub(crate) open spec fn build_core<'a,S:InstallTagSyntax>(syntax:&S, version:&'a str)
    -> Option<&'a str>
{
    match syntax.split_spec(version, '+') {
        Some((raw, build)) if build@.len() != 0 && syntax.build_spec(build) => Some(raw),
        Some(_) => None,
        None => Some(version),
    }
}

pub(crate) open spec fn install_tag_spec<'a,S:InstallTagSyntax>(syntax:&S, tag:&'a str, empty:S::Pre)
    -> Option<(&'a str, S::Pre)>
{
    match syntax.prefix_spec(tag) {
        Some(version) => match build_core(syntax,version) {
            Some(raw) => match syntax.split_spec(raw, '-') {
                Some((core, suffix)) if suffix@.len() != 0 => match syntax.pre_spec(suffix) {
                    Some(pre) => Some((core, pre)),
                    None => None,
                },
                Some(_) => None,
                None => Some((raw, empty)),
            },
            None => None,
        },
        None => None,
    }
}

/// Compose the original first-delimiter observations with the SemVer checks.
pub(crate) fn install_tag<'a,S:InstallTagSyntax>(syntax:&S, tag:&'a str, empty:S::Pre)
    -> (out:Option<(&'a str, S::Pre)>)
    ensures out == install_tag_spec(syntax,tag,empty),
{
    let version = syntax.prefix(tag)?;
    let version = match syntax.split(version, '+') {
        Some((raw, build)) => {
            if build.is_empty() || !syntax.build(build) { return None; }
            raw
        },
        None => version,
    };
    let (core, pre) = match syntax.split(version, '-') {
        Some((core, suffix)) => {
            if suffix.is_empty() { return None; }
            (core, syntax.pre(suffix)?)
        },
        None => (version, empty),
    };
    Some((core, pre))
}

pub(crate) trait InstallRow {
    type Asset;

    spec fn tag_spec(&self) -> Option<&str>;
    spec fn assets_spec(&self) -> Option<&[Self::Asset]>;
    spec fn asset_names(rows:&[Self::Asset]) -> Seq<Option<&str>>;

    fn tag(&self) -> (out:Option<&str>) ensures out == self.tag_spec();
    fn assets(&self) -> (out:Option<&[Self::Asset]>) ensures out == self.assets_spec();
    fn names(rows:&[Self::Asset]) -> (out:Vec<Option<&str>>)
        ensures out@ == Self::asset_names(rows);
}

#[verifier::prophetic]
pub(crate) open spec fn install_asset_result<'a,R,T,F>(
    row:&'a R, repo:&'a str, linux:&'a str, macos:&'a str, read:F, out:Result<(&'a str,T,T),String>,
) -> bool
    where R:InstallRow, F:Fn(&str,&'a str,&str,&'a [R::Asset],&[Option<&str>])->Result<T,String>,
{
    match (row.tag_spec(), row.assets_spec()) {
        (None, _) => out matches Err(e) && e@ == "missing release tag"@,
        (_, None) => out matches Err(e) && e@ == "missing release assets array"@,
        (Some(tag), Some(rows)) =>
            exists|names:&[Option<&str>]| names@ == R::asset_names(rows) && (
                (out matches Err(e) && read.ensures((repo,tag,linux,rows,names),Err(e)))
                || exists|first:T| #[trigger] read.ensures((repo,tag,linux,rows,names),Ok(first))
                    && match out {
                        Err(e) => read.ensures((repo,tag,macos,rows,names),Err(e)),
                        Ok((actual,l,m)) => actual == tag && l == first
                            && read.ensures((repo,tag,macos,rows,names),Ok(m)),
                    }
            ),
    }
}

/// The already-selected row supplies the tag and both asset observations.
pub(crate) fn resolve_assets<'a,R,T,F>(
    selected:Result<&'a R,String>, repo:&'a str, linux:&'a str, macos:&'a str, read:F,
) -> (out:Result<(&'a str,T,T),String>)
    where R:InstallRow, F:Fn(&str,&'a str,&str,&'a [R::Asset],&[Option<&str>])->Result<T,String>,
    requires
        forall|tag:&str, rows:&[R::Asset], names:&[Option<&str>]|
            selected matches Ok(row) && row.tag_spec() == Some(tag) && row.assets_spec() == Some(rows)
            && names@ == R::asset_names(rows)
            ==> #[trigger] read.requires((repo,tag,linux,rows,names)),
        forall|tag:&str, rows:&[R::Asset], names:&[Option<&str>], first:T|
            selected matches Ok(row) && row.tag_spec() == Some(tag) && row.assets_spec() == Some(rows)
            && names@ == R::asset_names(rows) && #[trigger] read.ensures((repo,tag,linux,rows,names),Ok(first))
            ==> #[trigger] read.requires((repo,tag,macos,rows,names)),
    ensures match selected {
        Err(error) => out == Err(error),
        Ok(row) => install_asset_result(row,repo,linux,macos,read,out),
    },
{
    let row = selected?;
    let Some(tag) = row.tag() else { return Err("missing release tag".to_string()); };
    let Some(rows) = row.assets() else { return Err("missing release assets array".to_string()); };
    let names = R::names(rows);
    let names = names.as_slice();
    let first = read(repo,tag,linux,rows,names);
    assert(read.ensures((repo,tag,linux,rows,names),first));
    let linux_asset = first?;
    let second = read(repo,tag,macos,rows,names);
    assert(read.ensures((repo,tag,macos,rows,names),second));
    Ok((tag,linux_asset,second?))
}

pub(crate) enum LoginToken<T> {
    Absent,
    Unavailable,
    Output(Option<i32>, T),
}

fn checked_token(token: Result<&str,&str>) -> (out:Result<Option<String>,String>)
    ensures match token {
        Err(error) => out matches Err(e) && e@ == error@,
        Ok(raw) => if raw.spec_bytes().len() > 0 && (forall|i:int| 0 <= i < raw.spec_bytes().len()
            ==> 33 <= #[trigger] raw.spec_bytes()[i] <= 126) {
            out matches Ok(Some(s)) && s@ == raw@
        } else { out matches Err(e) && e@ == "invalid GitHub authentication header"@ },
    },
{
    let raw = match token {
        Ok(raw) => raw,
        Err(error) => return Err(error.to_string()),
    };
    if !graphic_token(raw.as_bytes()) {
        return Err("invalid GitHub authentication header".to_string());
    }
    Ok(Some(raw.to_string()))
}

#[verifier::prophetic]
pub(crate) open spec fn credential_result<V,B,U,G,D,H>(
    env:U, gh:G, explicit:D, stdout:H, out:Result<Option<String>,String>
) -> bool
    where U:Fn(&'static str)->Option<V>, G:FnOnce()->LoginToken<B>,
        D:FnOnce(V)->Result<Option<String>,String>, H:FnOnce(B)->Result<Option<String>,String>,
{
    (exists|v:V| #[trigger] env.ensures(("GITHUB_TOKEN",),Some(v)) && explicit.ensures((v,),out))
    || (env.ensures(("GITHUB_TOKEN",),None) &&
        ((exists|v:V| #[trigger] env.ensures(("GH_TOKEN",),Some(v)) && explicit.ensures((v,),out))
        || (env.ensures(("GH_TOKEN",),None) && (
            (gh.ensures((),LoginToken::<B>::Absent) && out == Ok(None))
            || (gh.ensures((),LoginToken::<B>::Unavailable)
                && (out matches Err(e) && e@ == "could not run gh auth token"@))
            || (exists|code:Option<i32>, bytes:B| #[trigger] gh.ensures((),LoginToken::Output(code,bytes))
                && if code == Some(1) { out == Ok(None) }
                else if code == Some(0) { stdout.ensures((bytes,),out) }
                else { out matches Err(e) && e@ == "gh auth token failed"@ })
        ))))
}

/// The first nonempty environment value is authoritative even when invalid.
pub(crate) fn page_credentials<V,B,U,G,D,H>(env:U, gh:G, explicit:D, stdout:H)
    -> (out:Result<Option<String>,String>)
    where U:Fn(&'static str)->Option<V>, G:FnOnce()->LoginToken<B>,
        D:FnOnce(V)->Result<Option<String>,String>, H:FnOnce(B)->Result<Option<String>,String>,
    requires
        env.requires(("GITHUB_TOKEN",)),
        env.ensures(("GITHUB_TOKEN",),None) ==> env.requires(("GH_TOKEN",)),
        forall|v:V| #[trigger] env.ensures(("GITHUB_TOKEN",),Some(v)) ==> explicit.requires((v,)),
        forall|v:V| env.ensures(("GITHUB_TOKEN",),None) && #[trigger] env.ensures(("GH_TOKEN",),Some(v))
            ==> explicit.requires((v,)),
        env.ensures(("GITHUB_TOKEN",),None) && env.ensures(("GH_TOKEN",),None) ==> gh.requires(()),
        forall|bytes:B| #[trigger] gh.ensures((),LoginToken::Output(Some(0),bytes))
            ==> stdout.requires((bytes,)),
    ensures credential_result(env,gh,explicit,stdout,out),
{
    let first = env("GITHUB_TOKEN");
    assert(env.ensures(("GITHUB_TOKEN",),first));
    if let Some(value) = first { return explicit(value); }
    let second = env("GH_TOKEN");
    assert(env.ensures(("GH_TOKEN",),second));
    if let Some(value) = second { return explicit(value); }
    let login = gh();
    assert(gh.ensures((),login));
    match login {
        LoginToken::Absent | LoginToken::Output(Some(1),_) => Ok(None),
        LoginToken::Unavailable => Err("could not run gh auth token".to_string()),
        LoginToken::Output(Some(0),value) => stdout(value),
        LoginToken::Output(_,_) => Err("gh auth token failed".to_string()),
    }
}

/// Once curl has spawned, keep the write result and always observe its exit.
pub(crate) fn finish_page_curl<E,W>(wrote:Result<(),E>, wait:W)
    -> (out:Result<i32,E>)
    where W:FnOnce()->Result<(Option<i32>,Option<i32>),E>,
    requires wait.requires(()),
        forall|code:Option<i32>,signal:Option<i32>| #[trigger] wait.ensures((),Ok((code,signal)))
            ==> template_build::valid_exit(code,signal),
    ensures
        (out matches Err(e) && wait.ensures((),Err(e))) ||
        exists|code:Option<i32>,signal:Option<i32>| #[trigger] wait.ensures((),Ok((code,signal)))
            && out == if code == Some(0) && wrote is Err {
                Err(wrote.unwrap_err())
            } else if code is None && signal is None { Ok(2) }
            else { Ok(template_build::build_exit(code,signal)) },
{
    let waited = wait();
    assert(wait.ensures((),waited));
    let (code,signal) = waited?;
    if code == Some(0) { wrote?; }
    if code.is_none() && signal.is_none() { return Ok(2); }
    Ok(template_build::build_status(code,signal))
}

pub fn merged_pr_head(head: &str, checked: &str, first: &str, second: &str) -> (ok: bool)
    ensures ok == (head@ == checked@ && head@ == second@ && first@ != second@),
{
    same_text(head, checked) && same_text(head, second) && !same_text(first, second)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::delivery::{
    ConsumerAcceptance, JobEvidence, consumer_acceptance, landed_run,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::io::Read;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    repository: String,
    workflow: String,
    branch: String,
    sha: String,
    run: Value,
    landing: Option<Landing>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Acceptance {
    sha: String,
    required_jobs: Vec<String>,
    step: String,
    jobs: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e15a43c690a4ac160edbece204da8a9bec5d1f11cc8efeb677391d2ccc34bdde Deserialize the input stream into the requested type.
fn read<T: serde::de::DeserializeOwned>(mut input: impl Read) -> Result<T, String> {
    let mut bytes = Vec::new();
    let read = input
        .read_to_end(&mut bytes)
        .map(|_| bytes)
        .map_err(|e| e.to_string());
    decode_input(read, |bytes| crate::codec::decode(&bytes))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Landing {
    id: u64,
    attempt: u64,
    event: String,
    jobs: Vec<Value>,
    #[serde(flatten)]
    source: LandingSource,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum LandingSource {
    CodeQl {
        codeql_run: u64,
        codeql_attempt: u64,
    },
    PullCheck {
        pr_check_run: u64,
        pr_check_attempt: u64,
        pr_check: Value,
        pull_request: Value,
        commit: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
impl Landing {
    // verus-boundary 6767fbbdd43ae815606d32e4e859a69be601f0b546187f2a3d10a0033ed632f8 Decode workflow, pull request and job observations for the checked run predicates.
    fn verify(
        &self,
        run: &Value,
        repository: &str,
        workflow: &str,
        branch: &str,
        selected: &str,
    ) -> Result<(), String> {
        use crate::verified_recipe::delivery::{number_fields, text_fields, valid_release_oid};
        let wrapper = run["head_sha"].as_str().ok_or("missing wrapper SHA")?;
        let check_path = format!(".github/workflows/{workflow}");
        let (upstream, upstream_attempt, title, path) = match &self.source {
            LandingSource::CodeQl {
                codeql_run,
                codeql_attempt,
            } => (
                *codeql_run,
                *codeql_attempt,
                format!("CodeQL {codeql_run}/{codeql_attempt}"),
                check_path.as_str(),
            ),
            LandingSource::PullCheck {
                pr_check_run,
                pr_check_attempt,
                pr_check,
                pull_request,
                commit,
            } => {
                if self.event != "workflow_run"
                    || !number_fields(&[
                        (pr_check["id"].as_u64(), *pr_check_run),
                        (pr_check["run_attempt"].as_u64(), *pr_check_attempt),
                    ])
                {
                    return Err("different PR check attempt or wrapper event".into());
                }
                verify_pull_check(
                    pr_check,
                    pull_request,
                    commit,
                    repository,
                    &check_path,
                    branch,
                    selected,
                )?;
                (
                    *pr_check_run,
                    *pr_check_attempt,
                    format!("PR check {pr_check_run}/{pr_check_attempt}"),
                    ".github/workflows/dependency-landing.yml",
                )
            }
        };
        if !landing_event(
            branch,
            &self.event,
            self.id,
            self.attempt,
            upstream,
            upstream_attempt,
        ) || !valid_release_oid(wrapper.as_bytes())
            || !valid_release_oid(selected.as_bytes())
            || !number_fields(&[
                (run["id"].as_u64(), self.id),
                (run["run_attempt"].as_u64(), self.attempt),
            ])
            || !text_fields(&[
                (run["repository"]["full_name"].as_str(), repository),
                (run["head_repository"]["full_name"].as_str(), repository),
                (run["path"].as_str(), path),
                (run["head_branch"].as_str(), branch),
                (run["display_title"].as_str(), &title),
                (run["event"].as_str(), &self.event),
                (run["status"].as_str(), "completed"),
                (run["conclusion"].as_str(), "success"),
            ])
        {
            return Err("different or incomplete dependency landing run".into());
        }
        let check = format!("Check landed {selected}");
        for (name, step) in [
            ("Select landed dependency", "Select the landed commit"),
            (check.as_str(), "Check the landed commit"),
        ] {
            let mut rows = self
                .jobs
                .iter()
                .filter(|job| job["name"].as_str() == Some(name));
            let job = rows
                .next()
                .ok_or_else(|| format!("missing landing job {name}"))?;
            if rows.next().is_some()
                || job["status"] != "completed"
                || !number_fields(&[
                    (job["run_id"].as_u64(), self.id),
                    (job["run_attempt"].as_u64(), self.attempt),
                ])
                || !job_evidence(job).exercised(name, wrapper, step)
            {
                return Err(format!(
                    "ambiguous or unsuccessful landing job {name} in selected attempt"
                ));
            }
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2eeac58daf52ff8f81fa3522d6472dab7471685e73c1964bccab7db7450ed253 Decode workflow, pull request and job observations for the checked run predicates.
fn verify_pull_check(
    check: &Value,
    pr: &Value,
    commit: &Value,
    repository: &str,
    path: &str,
    branch: &str,
    selected: &str,
) -> Result<(), String> {
    use crate::verified_recipe::delivery::{positive, text_fields, valid_release_oid};
    let head = pr["head"]["sha"].as_str().ok_or("missing PR head")?;
    let checked = check["head_sha"].as_str().ok_or("missing PR check head")?;
    let topic = pr["head"]["ref"].as_str().ok_or("missing PR branch")?;
    let parents = commit["parents"]
        .as_array()
        .ok_or("missing merge parents")?;
    let [first, second] = parents.as_slice() else {
        return Err("dependency merge must have two parents".into());
    };
    let first = first["sha"].as_str().ok_or("missing first parent")?;
    let second = second["sha"].as_str().ok_or("missing second parent")?;
    if !valid_release_oid(first.as_bytes())
        || !valid_release_oid(second.as_bytes())
        || !merged_pr_head(head, checked, first, second)
        || !positive(pr["number"].as_u64())
        || !positive(check["run_number"].as_u64())
        || pr["merged"].as_bool() != Some(true)
        || pr["merged_at"].as_str().is_none_or(str::is_empty)
        || !topic.starts_with("dependabot/")
        || !text_fields(&[
            (check["event"].as_str(), "pull_request"),
            (check["status"].as_str(), "completed"),
            (check["conclusion"].as_str(), "success"),
            (check["path"].as_str(), path),
            (check["repository"]["full_name"].as_str(), repository),
            (check["head_repository"]["full_name"].as_str(), repository),
            (check["head_branch"].as_str(), topic),
            (pr["head"]["repo"]["full_name"].as_str(), repository),
            (pr["base"]["repo"]["full_name"].as_str(), repository),
            (pr["base"]["ref"].as_str(), branch),
            (pr["user"]["login"].as_str(), "dependabot[bot]"),
            (pr["merged_by"]["login"].as_str(), "github-actions[bot]"),
            (
                pr["auto_merge"]["enabled_by"]["login"].as_str(),
                "github-actions[bot]",
            ),
            (pr["merge_commit_sha"].as_str(), selected),
            (commit["sha"].as_str(), selected),
        ])
    {
        return Err("PR check does not bind the selected dependency merge".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6420f99bbdeaba06548ffcde32af66e8b9c12fea758e6a7793bd37c1acf783f5 Decode workflow evidence and supply the native job reader for consumer acceptance.
pub fn check(input: impl Read) -> Result<(), String> {
    let request: Request = read(input)?;
    verify_check(
        &request.run,
        &request.repository,
        &request.workflow,
        &request.branch,
        &request.sha,
        request.landing.as_ref(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ddc93bd2222d71b7769351094d0202aa768515ef981adeb41991d3ee52025087 Decode workflow, pull request and job observations for the checked run predicates.
fn verify_check(
    run: &Value,
    repository: &str,
    workflow: &str,
    branch: &str,
    sha: &str,
    landing: Option<&Landing>,
) -> Result<(), String> {
    if let Some(binding) = landing {
        return binding.verify(run, repository, workflow, branch, sha);
    }
    let fields = [
        run["repository"]["full_name"].as_str(),
        run["head_repository"]["full_name"].as_str(),
        run["path"].as_str(),
        run["head_branch"].as_str(),
        run["head_sha"].as_str(),
        run["event"].as_str(),
        run["status"].as_str(),
        run["conclusion"].as_str(),
    ];
    let workflow_path = format!(".github/workflows/{workflow}");
    if landed_run(&fields, repository, &workflow_path, branch, sha) {
        Ok(())
    } else {
        Err(format!(
            "unexpected GitHub run for {} on {} at {}",
            workflow_path, branch, sha
        ))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 080eb41ecc057a1a589d2bfc6363335001da08c203e0e3c8816ca03bf7ab5a7b Decode workflow evidence and supply the native job reader for consumer acceptance.
fn row_names(rows: &[Value]) -> Vec<Option<&str>> {
    rows.iter().map(|row| row["name"].as_str()).collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 88694fb547b8f0be077b5612c0c2e7bd1be57f05d0223c4ab3b8d76310f50f52 Decode workflow evidence and supply the native job reader for consumer acceptance.
fn job_evidence(job: &Value) -> JobEvidence<'_> {
    let steps: Vec<_> = job["steps"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|step| (step["name"].as_str(), step["conclusion"].as_str()))
        .collect();
    JobEvidence {
        name: job["name"].as_str(),
        conclusion: job["conclusion"].as_str(),
        head: job["head_sha"].as_str(),
        steps,
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d2f224062cc3f784c70b62d465aa1a6e5774a88bf3705f3b247fc89005acf44c Decode workflow evidence and supply the native job reader for consumer acceptance.
pub fn acceptance(input: impl Read) -> Result<(), String> {
    let request: Acceptance = read(input)?;
    let required: Vec<_> = request.required_jobs.iter().map(String::as_str).collect();
    let names = row_names(&request.jobs);
    match consumer_acceptance(&required, &names, &request.sha, &request.step, |i| {
        job_evidence(&request.jobs[i])
    }) {
        ConsumerAcceptance::Accepted => Ok(()),
        ConsumerAcceptance::Undeclared => Err("missing consumer acceptance obligations".into()),
        ConsumerAcceptance::Missing(i) => {
            Err(format!("missing successful consumer on {}", required[i]))
        }
        ConsumerAcceptance::Unexercised(i) => {
            Err(format!("missing exercised product on {}", required[i]))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VersionPlan {
    floor: String,
    latest: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f2ffbce36c388fbb72dbde97bf6c72608d3de0c58d27b1af5571b7f9372fc95d Decode release versions, call the version policy and format its result.
fn components(core: &str) -> Result<[&[u8]; 3], String> {
    let parts: Vec<_> = core.split('.').collect();
    if !crate::verified_recipe::delivery::version_numbers(&parts) {
        return Err(format!("invalid release version {core}"));
    }
    Ok([
        parts[0].as_bytes(),
        parts[1].as_bytes(),
        parts[2].as_bytes(),
    ])
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 376658da00f869c7ce3a6332197e30e111624367bd4b08ea0e2d26d892505c17 Decode release versions, call the version policy and format its result.
pub fn next_version(input: impl Read) -> Result<String, String> {
    let request: VersionPlan = read(input)?;
    next_version_from(request.floor, request.latest.as_deref())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9c823a2d9e7f5669010d5e8072cc5faf4e1d1d1dea67f5a332a823fa1f80b7e1 Decode version and release rows for the version order and asset checks.
pub(crate) fn next_version_from(
    floor_text: String,
    latest: Option<&str>,
) -> Result<String, String> {
    use crate::verified_recipe::version_order;
    let floor = components(&floor_text)?;
    let Some(version) = latest else {
        return Ok(floor_text);
    };
    let latest = components(version)?;
    if version_order::above(floor, latest) {
        return Ok(floor_text);
    }
    let digits = version_order::increment(latest[2]);
    let patch = std::str::from_utf8(&digits).map_err(|e| e.to_string())?;
    let (prefix, _) = version.rsplit_once('.').ok_or("invalid release version")?;
    Ok(format!("{prefix}.{patch}"))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Release {
    tag: String,
    draft: bool,
    prerelease: bool,
    assets: std::collections::BTreeMap<String, Option<String>>,
    release: Value,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 43f7c85c8fbc2c4ef8929ce0986561dc8b02d0015e145040685fe1e2ea403630 Decode version and release rows for the version order and asset checks.
pub fn release(input: impl Read) -> Result<(), String> {
    use crate::verified_recipe::delivery::{boolean_fields, release_assets, text_fields};
    let request: Release = read(input)?;
    let release = request.release;
    if !text_fields(&[(release["tag_name"].as_str(), &request.tag)])
        || !boolean_fields(&[
            (release["draft"].as_bool(), request.draft),
            (release["prerelease"].as_bool(), request.prerelease),
        ])
    {
        return Err("unexpected release tag, draft or prerelease status".into());
    }
    let mut actual: Vec<_> = release["assets"]
        .as_array()
        .ok_or("missing release assets array")?
        .iter()
        .map(crate::publication::observed_asset)
        .collect();
    actual.sort_unstable_by_key(|row| row.0);
    let expected = request
        .assets
        .iter()
        .map(|(name, pin)| {
            let digest = pin
                .as_deref()
                .map(|s| s.strip_prefix("sha256:").ok_or("expected a sha256 pin"))
                .transpose()?;
            Ok((name.as_str(), digest))
        })
        .collect::<Result<Vec<_>, String>>()?;
    if release_assets(&expected, &actual) {
        Ok(())
    } else {
        Err("release assets differ in names, upload state or checksums".into())
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ReleaseRow {
    tag_name: String,
    draft: bool,
    prerelease: bool,
    published_at: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 61f5bcec31e8bb7abccf8b2f51b2bc86eed58bd323b5b87eef2369fbd7e95ebe Decode release versions, call the version policy and format its result.
pub fn latest_stable(input: impl Read) -> Result<Option<String>, String> {
    let rows = read(input)?;
    latest_stable_rows(&rows)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 119ac2da21b820aa203d12775ff850dbbe9687adbd380b40bff82124a1f258b2 Decode version and release rows for the version order and asset checks.
pub(crate) fn latest_stable_rows(input: &serde_json::Value) -> Result<Option<String>, String> {
    use serde::Deserialize;
    let rows = Vec::<ReleaseRow>::deserialize(input).map_err(|e| e.to_string())?;
    Ok(latest_stable_from(rows.iter().map(|row| {
        (
            row.tag_name.as_str(),
            row.draft,
            row.prerelease,
            row.published_at.as_deref(),
        )
    }))
    .map(str::to_owned))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cdfd847a1047d9137da3073f277b8d13c5dcff9fc30a5ae4100807a461b444e8 Decode release versions, call the version policy and format its result.
pub(crate) fn latest_stable_from<'a>(
    rows: impl Iterator<Item = (&'a str, bool, bool, Option<&'a str>)>,
) -> Option<&'a str> {
    use crate::verified_recipe::version_order;
    let (tags, keys): (Vec<_>, Vec<_>) = rows
        .map(|(tag, draft, prerelease, date)| {
            let parts: Vec<_> = tag.strip_prefix('v').unwrap_or("").split('.').collect();
            (
                tag,
                version_order::stable_key(tag, &parts, draft, prerelease, date.unwrap_or("")),
            )
        })
        .unzip();
    version_order::latest_stable(&keys).map(|index| tags[index])
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InstallAssets {
    #[serde(rename = "linux-x64")]
    linux: String,
    #[serde(rename = "macos-arm64")]
    macos: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InstallRequest {
    repository: String,
    selector: String,
    assets: InstallAssets,
    releases: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
/// Core numbers reuse the release planner's unbounded decimal ordering. The
/// SemVer library validates and compares prerelease identifiers and metadata.
struct InstallVersion<'a> {
    core: [&'a [u8]; 3],
    pre: semver::Prerelease,
}

#[cfg(not(verus_keep_ghost))]
struct SemverSyntax;

#[cfg(not(verus_keep_ghost))]
impl InstallTagSyntax for SemverSyntax {
    type Pre = semver::Prerelease;

    // verus-boundary fc53dc46df54b923d0142a5a86333f1c6f658fdb00c916fb429883f68ad6d1d8 Observe the standard version prefix.
    fn prefix<'a>(&self, tag: &'a str) -> Option<&'a str> {
        tag.strip_prefix('v')
    }

    // verus-boundary 2d038cc457c362d1e4d2ba231b395542c441f44e7bfc545031dac9ca46326581 Observe the first delimiter of the original version.
    fn split<'a>(&self, text: &'a str, delimiter: char) -> Option<(&'a str, &'a str)> {
        text.split_once(delimiter)
    }

    // verus-boundary 1447aa9b02636884bc4041ce0c6fb60f63b9bd11d6f0e1c6016951718c2a217e Use SemVer's metadata parser.
    fn build(&self, text: &str) -> bool {
        semver::BuildMetadata::new(text).is_ok()
    }

    // verus-boundary 46812efde941a11985ea4646625918431e2833e8b33a11dc2fefeed4d4de019a Use SemVer's prerelease parser.
    fn pre(&self, text: &str) -> Option<Self::Pre> {
        semver::Prerelease::new(text).ok()
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> InstallVersion<'a> {
    // verus-boundary 42ac7b9d039741b1b95af631e18ee97c9c780ccf93dd784f939ed36348beb494 Decode release versions, call the version policy and format its result.
    fn from_tag(tag: &'a str) -> Option<Self> {
        let (core, pre) = install_tag(&SemverSyntax, tag, semver::Prerelease::EMPTY)?;
        Some(Self {
            core: components(core).ok()?,
            pre,
        })
    }

    // verus-boundary 2d2f6f42e621c4b51288883451f3c2f4c6fcd6bdf3316033612ca24be177daa4 Decode release versions, call the version policy and format its result.
    fn compare(&self, other: &Self) -> std::cmp::Ordering {
        use crate::verified_recipe::version_order::above;
        use std::cmp::Ordering;
        if above(self.core, other.core) {
            Ordering::Greater
        } else if above(other.core, self.core) {
            Ordering::Less
        } else {
            self.pre.cmp(&other.pre)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8819789ed75a9248e217b025df1df045e9580da7dde9a00720ca3b83dc979ebd Supply the release rows and asset names to the verified installer selection.
fn install_release<'a>(selector: &str, releases: &'a [Value]) -> Result<&'a Value, String> {
    use crate::verified_recipe::{roadmap::published, version_order::install_channel};
    let preview = match selector {
        "stable" => false,
        "preview" => true,
        tag => {
            let rows: Vec<_> = releases
                .iter()
                .map(|r| {
                    (
                        r["draft"].as_bool(),
                        r["published_at"].as_str(),
                        r["tag_name"].as_str(),
                    )
                })
                .collect();
            return crate::verified_recipe::version_order::exact_install(&rows, tag)
                .map(|index| &releases[index])
                .ok_or_else(|| format!("no published release with exact tag {tag}"));
        }
    };
    let public =
        releases.iter().filter(
            |r| match (r["draft"].as_bool(), r["published_at"].as_str()) {
                (Some(draft), Some(date)) => published(draft, date),
                _ => false,
            },
        );
    public
        .filter_map(|row| {
            let tag = row["tag_name"].as_str()?;
            let version = InstallVersion::from_tag(tag)?;
            if !install_channel(
                preview,
                row["prerelease"].as_bool()?,
                !version.pre.is_empty(),
            ) {
                return None;
            }
            Some((version, row["published_at"].as_str()?, tag, row))
        })
        .max_by(|(a, a_date, a_tag, _), (b, b_date, b_tag, _)| {
            crate::verified_recipe::version_order::install_precedence(
                preview,
                a_date.cmp(b_date),
                a.compare(b),
                a_tag.cmp(b_tag),
            )
        })
        .map(|(_, _, _, r)| r)
        .ok_or_else(|| format!("no published {selector} release"))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct InstallAsset<'a> {
    url: &'a str,
    checksum: &'a str,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d8da141322f5d3440366bed8226e2676adfbf6839be591f0aa555174b187823e Supply the release rows and asset names to the verified installer selection.
fn install_asset<'a>(
    repository: &str,
    tag: &str,
    name: &str,
    assets: &'a [Value],
    names: &[Option<&str>],
) -> Result<InstallAsset<'a>, String> {
    use crate::verified_recipe::delivery::{NamedAsset, installation_asset, uploaded_download};
    let asset = match installation_asset(names, name) {
        NamedAsset::Found(index) => &assets[index],
        NamedAsset::Missing => return Err(format!("{tag}: missing asset {name}")),
        NamedAsset::Duplicate => return Err(format!("{tag}: duplicate asset {name}")),
    };
    let expected = format!("https://github.com/{repository}/releases/download/{tag}/{name}");
    let url = asset["browser_download_url"]
        .as_str()
        .ok_or_else(|| format!("{tag}: missing download URL for {name}"))?;
    let checksum = asset["digest"]
        .as_str()
        .ok_or_else(|| format!("{tag}: missing SHA-256 for {name}"))?;
    if !uploaded_download(
        asset["state"].as_str(),
        Some(url),
        &expected,
        checksum.strip_prefix("sha256:"),
    ) {
        return Err(format!("{tag}: invalid uploaded URL or SHA-256 for {name}"));
    }
    Ok(InstallAsset { url, checksum })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct InstallPlatforms<'a> {
    #[serde(rename = "linux-x64")]
    linux: InstallAsset<'a>,
    #[serde(rename = "macos-arm64")]
    macos: InstallAsset<'a>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct SelectedInstall<'a> {
    tag: &'a str,
    version: &'a str,
    platforms: InstallPlatforms<'a>,
}

#[cfg(not(verus_keep_ghost))]
impl InstallRow for Value {
    type Asset = Value;

    // verus-boundary ae5d3ab6724d9ddd9afe0af1ed188f03655c93e85095cfe4d335f6d21973e2b6 Observe the selected release tag.
    fn tag(&self) -> Option<&str> {
        self["tag_name"].as_str()
    }

    // verus-boundary b309d468088fd7638235643ef9d899e6f1afd5a4b1ceb292897132646899a42b Observe the selected release asset array.
    fn assets(&self) -> Option<&[Value]> {
        self["assets"].as_array().map(Vec::as_slice)
    }

    // verus-boundary 8dca31ec9f208206f8940f8398479e879a294fc403949ed69f05ced09e443678 Observe names of the selected array in provider order.
    fn names(rows: &[Value]) -> Vec<Option<&str>> {
        row_names(rows)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cdb9327757d387235056b2747195b26b5ea4b602a043b5c7198d984113bf2518 Render the resolved platforms from the selected release row.
fn resolve_request(request: &InstallRequest) -> Result<SelectedInstall<'_>, String> {
    let (tag, linux, macos) = resolve_assets(
        install_release(&request.selector, &request.releases),
        &request.repository,
        &request.assets.linux,
        &request.assets.macos,
        install_asset,
    )?;
    Ok(SelectedInstall {
        tag,
        version: tag.strip_prefix('v').unwrap_or(tag),
        platforms: InstallPlatforms { linux, macos },
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4bee491cebe58b80f29f48ba6c59c85bad1769366750fa227f71419a9143a55a Deserialize the installer request and render resolved release data.
pub fn resolve_install(input: impl Read) -> Result<Value, String> {
    let request: InstallRequest = read(input)?;
    serde_json::to_value(resolve_request(&request)?).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
/// Read curl's final response block. GitHub's release endpoint uses Link
/// entries of the form <url>; rel="next", with comma-separated entries.
// verus-boundary 2047ff54f799fd28cba3d9df84a28cbd6a7a9f1b898bd78cc0edd49a479def15 Parse the last HTTP header block and feed Link relations to next_release_page.
pub fn release_page_state(headers: &str) -> Result<bool, String> {
    let start = headers.rfind("\nHTTP/").map_or(0, |i| i + 1);
    let mut lines = headers[start..].lines();
    let mut status = lines.next().unwrap_or_default().split_ascii_whitespace();
    if !matches!(
        status.next(),
        Some("HTTP/1.0" | "HTTP/1.1" | "HTTP/2" | "HTTP/3")
    ) || status.next() != Some("200")
    {
        return Err("expected HTTP 200 for the GitHub release page".into());
    }
    let mut relations = Vec::new();
    loop {
        let line = lines.next().ok_or("incomplete GitHub response headers")?;
        if line.is_empty() {
            break;
        }
        let (field, value) = line
            .split_once(':')
            .ok_or("invalid GitHub response field")?;
        if !field.eq_ignore_ascii_case("Link") {
            continue;
        }
        // GitHub emits <target>; rel="name" entries. Consume each complete
        // target first: a comma or semicolon may occur inside a URI.
        let mut entry = value.trim();
        loop {
            let (target, tail) = entry
                .strip_prefix('<')
                .and_then(|rest| rest.split_once('>'))
                .ok_or("invalid GitHub Link target")?;
            if target.is_empty() {
                return Err("empty GitHub Link target".into());
            }
            let (param, rest) = match tail.split_once(',') {
                Some((param, rest)) => (param, Some(rest.trim_start())),
                None => (tail, None),
            };
            let relation = param
                .trim()
                .strip_prefix(';')
                .map(str::trim)
                .and_then(|param| param.strip_prefix("rel=\""))
                .and_then(|value| value.strip_suffix('"'))
                .filter(|name| {
                    !name.is_empty() && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-')
                })
                .ok_or("invalid GitHub Link relation")?;
            relations.push(relation);
            match rest {
                Some(next_entry) => entry = next_entry,
                None => break,
            }
        }
    }
    if lines.next().is_some() {
        return Err("unexpected data following GitHub response headers".into());
    }
    Ok(crate::verified_recipe::version_order::next_release_page(
        &relations,
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 52bac2d3585a6ec8139b64a710fb2205f2b7b92db24a2d5c0f50277980dd8bbd Decode the install request and render the platform-specific mise recipe.
pub fn resolve_mise_tool(
    command: &str,
    repository: &str,
    selector: &str,
    linux: &str,
    macos: &str,
    pages: &[String],
) -> Result<String, String> {
    render_install_tool(command, repository, selector, linux, macos, pages, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 404bdd97d8fbd901e83657b641bab3f3ac5974b50264546ae184cabe1ccf0be9 Decode the install request and render the platform-specific mise recipe.
pub fn render_install_tool(
    command: &str,
    repository: &str,
    selector: &str,
    linux: &str,
    macos: &str,
    pages: &[String],
    fresh_request: bool,
) -> Result<String, String> {
    if pages.is_empty() {
        return Err("expected at least one GitHub Release page".into());
    }
    if !crate::verified_recipe::delivery::name(command.as_bytes()) {
        return Err("invalid mise command name".into());
    }
    let mut releases = Vec::new();
    for page in pages {
        let file = std::fs::File::open(page).map_err(|e| format!("{page}: {e}"))?;
        releases.extend(read::<Vec<Value>>(file)?);
    }
    let request = InstallRequest {
        repository: repository.into(),
        selector: selector.into(),
        assets: InstallAssets {
            linux: linux.into(),
            macos: macos.into(),
        },
        releases,
    };
    let install = resolve_request(&request)?;
    // JSON basic string literals are also TOML basic strings for these GitHub fields.
    let quote = |s: &str| Value::String(s.to_owned()).to_string();
    let key = quote(&format!("http:{command}"));
    let mut toml = format!(
        "[tools.{key}]\nversion = {}\nbin = {}\n",
        quote(install.version),
        quote(command)
    );
    if fresh_request {
        toml.push_str("headers = { \"Cache-Control\" = \"no-cache\" }\n");
    }
    toml.push_str(&format!("[tools.{key}.platforms]\n"));
    for (platform, asset) in [
        ("linux-x64", install.platforms.linux),
        ("macos-arm64", install.platforms.macos),
    ] {
        toml.push_str(&format!(
            "{platform} = {{ url = {}, checksum = {} }}\n",
            quote(&if fresh_request {
                format!("{}?download={{{{ now() | date(format='%s') }}}}", asset.url)
            } else {
                asset.url.to_owned()
            }),
            quote(asset.checksum)
        ));
    }
    Ok(toml)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Promotion {
    #[serde(rename = "version-policy")]
    VersionPolicy {
        config: Value,
    },
    Tag {
        tag: String,
        refs: Vec<Value>,
    },
    Event {
        repository: String,
        event_name: String,
        event: Value,
    },
    Contains {
        comparison: Value,
    },
    Candidate {
        comparison: Value,
    },
    Explicit {
        tag: String,
        release: Value,
    },
    Adopted {
        checked_main: Option<String>,
        selected: String,
        tag: String,
        version: String,
        repository: String,
        workflow: String,
        origin: Value,
        landing: Option<Landing>,
        development: Value,
        main: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 06f81f6b78ddd43af97bf0958eb795cb1f438255afa6f5811a15f259cc8ef274 Translate the typed promotion request to the event, version, tag and adoption predicates.
pub fn promotion(input: impl Read) -> Result<Value, String> {
    use crate::verified_recipe::delivery as policy;
    match read(input)? {
        Promotion::VersionPolicy { config } => {
            let field = config.get("version_policy");
            match policy::version_policy(
                config["kind"].as_str(),
                field.is_some(),
                field.and_then(Value::as_str),
            ) {
                policy::VersionPolicy::Explicit => Ok(Value::Bool(false)),
                policy::VersionPolicy::NextPatch => Ok(Value::Bool(true)),
                policy::VersionPolicy::Unknown => Err("unsupported version policy".into()),
                policy::VersionPolicy::WrongProduct => {
                    Err("next_patch requires a Copier source product".into())
                }
            }
        }
        Promotion::Tag { tag, refs } => {
            let names: Vec<_> = refs.iter().map(|row| row["ref"].as_str()).collect();
            Ok(Value::Bool(
                policy::last_job_named(&names, &format!("refs/tags/{tag}")).is_some(),
            ))
        }
        Promotion::Event {
            repository,
            event_name,
            event,
        } => {
            use policy::ReleaseEvent;
            let route = policy::release_event(
                &repository,
                event["repository"]["full_name"].as_str(),
                &event_name,
                event["workflow_run"]["head_branch"].as_str(),
                event["ref"].as_str(),
            );
            Ok(Value::String(
                match route {
                    ReleaseEvent::Dev => "dev",
                    ReleaseEvent::Main => "main",
                    ReleaseEvent::Dispatch => "dispatch",
                    ReleaseEvent::WrongRepository => return Err("wrong event repository".into()),
                    ReleaseEvent::WrongBranch => return Err("unsupported release branch".into()),
                    ReleaseEvent::WrongEvent => return Err("dispatch from dev".into()),
                }
                .into(),
            ))
        }
        Promotion::Contains { comparison } => {
            if !policy::includes_base(comparison["status"].as_str()) {
                return Err("branch does not contain the selected commit".into());
            }
            Ok(Value::Null)
        }
        Promotion::Candidate { comparison } => {
            policy::covered_candidate(comparison["status"].as_str())
                .map(Value::Bool)
                .ok_or_else(|| "candidate diverges from stable or has an unknown ancestry".into())
        }
        Promotion::Explicit { tag, release } => policy::explicit_stable(
            release["tag_name"].as_str(),
            &tag,
            release["draft"].as_bool(),
            release["prerelease"].as_bool(),
            release["published_at"].as_str(),
        )
        .map(Value::Bool)
        .ok_or_else(|| "different or incomplete stable release".into()),
        Promotion::Adopted {
            checked_main,
            selected,
            tag,
            version,
            repository,
            workflow,
            origin,
            landing,
            development,
            main,
        } => {
            verify_check(
                &origin,
                &repository,
                &workflow,
                "dev",
                &selected,
                landing.as_ref(),
            )?;
            let (core, serial) = tag
                .strip_prefix('v')
                .and_then(|s| s.split_once("-alpha."))
                .ok_or("adopted tag is not a preview")?;
            if !policy::adopted_preview(
                checked_main.as_deref(),
                &selected,
                core,
                &version,
                serial.as_bytes(),
                match landing.as_ref().map(|binding| &binding.source) {
                    Some(LandingSource::PullCheck { pr_check, .. }) => {
                        pr_check["run_number"].as_u64()
                    }
                    _ => origin["run_number"].as_u64(),
                },
            ) {
                return Err("main differs from the adopted preview or tag differs from the verified dev run".into());
            }
            if !policy::includes_base(development["status"].as_str())
                || !policy::includes_base(main["status"].as_str())
            {
                return Err("preview is outside development or main cannot fast-forward".into());
            }
            Ok(Value::Null)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum ConsumerPin {
    Copier {
        repository: String,
        version: String,
        rolling: bool,
        answers: Value,
    },
    Binary {
        repository: String,
        version: String,
        binary: String,
        tool: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a4ba6a6d2c62ca96a786f9f6718085b8f69cc76d32928d63de6db98e7ed6516 Decode the consumer pin request and supply version and checksum evidence.
fn check_pin_version(value: &str, planned: &str, rolling: bool) -> Result<(), String> {
    let (core, serial) = match value.split_once("-alpha.") {
        Some((core, serial)) => (core, Some(serial)),
        None => (value, None),
    };
    let parts: Vec<_> = core.split('.').collect();
    if crate::verified_recipe::delivery::consumer_series(rolling, core, &parts, planned, serial) {
        Ok(())
    } else {
        Err("consumer has not adopted this preview series".into())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ea4d5e2b56da34ea1d910802d1a68b7f19af21d6af9cc0ff2c785fac9a0b6862 Decode the consumer pin request and supply version and checksum evidence.
pub fn consumer_pin(input: impl Read) -> Result<Value, String> {
    use crate::verified_recipe::delivery::{installed_download, text_fields};
    match read(input)? {
        ConsumerPin::Copier {
            repository,
            version,
            rolling,
            answers,
        } => {
            let source = answers["_src_path"].as_str();
            let urls = [
                format!("gh:{repository}"),
                format!("https://github.com/{repository}"),
                format!("https://github.com/{repository}.git"),
            ];
            if !urls.iter().any(|url| text_fields(&[(source, url)])) {
                return Err("consumer uses another template".into());
            }
            let tag = answers["_commit"].as_str().ok_or("missing template tag")?;
            check_pin_version(
                tag.strip_prefix('v').ok_or("expected a v-prefixed tag")?,
                &version,
                rolling,
            )?;
            Ok(serde_json::json!([tag, null]))
        }
        ConsumerPin::Binary {
            repository,
            version,
            binary,
            tool,
        } => {
            let pin = tool["version"].as_str().ok_or("missing binary version")?;
            check_pin_version(pin, &version, false)?;
            if !text_fields(&[(tool["bin"].as_str(), &binary)]) {
                return Err("wrong installed executable".into());
            }
            let mut checksums = std::collections::BTreeMap::new();
            for (platform, suffix) in [
                ("linux-x64", "linux-x86_64"),
                ("macos-arm64", "macos-aarch64"),
            ] {
                let asset = format!("{binary}-{suffix}");
                let expected =
                    format!("https://github.com/{repository}/releases/download/v{pin}/{asset}");
                let platform = &tool["platforms"][platform];
                let checksum = platform["checksum"]
                    .as_str()
                    .ok_or("missing platform checksum")?;
                if !installed_download(
                    platform["url"].as_str(),
                    &expected,
                    checksum.strip_prefix("sha256:"),
                ) {
                    return Err(format!("consumer URL or checksum differs for {asset}"));
                }
                checksums.insert(asset, checksum);
            }
            Ok(serde_json::json!([format!("v{pin}"), checksums]))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OriginRequest {
    repository: String,
    binary: String,
    source: String,
    workflow: String,
    check_id: u64,
    check_attempt: u64,
    check: Value,
    run_id: u64,
    current_attempt: u64,
    workflow_sha: String,
    macos: PlatformOrigin,
    linux: PlatformOrigin,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PlatformOrigin {
    selected_run: u64,
    attempt: u64,
    artifact_id: u64,
    archive: String,
    file: String,
    downloaded: String,
    run: Value,
    jobs: Vec<Value>,
    artifact: Value,
}

#[cfg(not(verus_keep_ghost))]
impl OriginRequest {
    // verus-boundary f05a3f4772ee37b0929a2af111651356a4c3921d44115d3090fbc3bbd1906251 Project the chosen receipt, workflow, last job and original upload for build_origin and serialize its result.
    fn platform(&self, platform: &str, row: &PlatformOrigin) -> Result<(String, Value), String> {
        let run = &row.run;
        let run_texts = [
            (
                run["repository"]["full_name"].as_str(),
                self.repository.as_str(),
            ),
            (
                run["head_repository"]["full_name"].as_str(),
                self.repository.as_str(),
            ),
            (run["path"].as_str(), ".github/workflows/release.yml"),
            (run["head_branch"].as_str(), "dev"),
            (run["head_sha"].as_str(), self.workflow_sha.as_str()),
            (run["event"].as_str(), "workflow_run"),
        ];
        let a = &row.artifact;
        let archive = row.archive.strip_prefix("sha256:").unwrap_or(&row.archive);
        let digest = format!("sha256:{archive}");
        let artifact_name = format!("{platform}-{}-{}", self.source, row.attempt);
        let name = format!("Build {platform}");
        let filename = format!("{}-{platform}", self.binary);
        let receipt = BuildReceipt {
            run: self.run_id,
            selected: row.selected_run,
            attempt: row.attempt,
            current: self.current_attempt,
            artifact: row.artifact_id,
            head: &self.workflow_sha,
            archive,
            file: &row.file,
            downloaded: &row.downloaded,
        };
        let upload = Upload {
            id: a["id"].as_u64(),
            expired: a["expired"].as_bool(),
            size: a["size_in_bytes"].as_u64(),
            run: a["workflow_run"]["id"].as_u64(),
            texts: &[
                (a["name"].as_str(), &artifact_name),
                (a["workflow_run"]["head_sha"].as_str(), &self.workflow_sha),
                (a["digest"].as_str(), &digest),
            ],
        };
        let index = build_origin(
            &receipt,
            run["id"].as_u64(),
            run["run_attempt"].as_u64(),
            &run_texts,
            run["event"].as_str(),
            run["head_sha"].as_str().map(str::as_bytes),
            &row_names(&row.jobs),
            &name,
            |i| {
                let job = &row.jobs[i];
                BuildJob {
                    id: job["id"].as_u64(),
                    run: job["run_id"].as_u64(),
                    attempt: job["run_attempt"].as_u64(),
                    evidence: job_evidence(job),
                }
            },
            &upload,
        )
        .map_err(|error| match error {
            OriginError::Selection => format!("invalid producing run or attempt for {platform}"),
            OriginError::Workflow => "different release workflow or producing attempt".into(),
            OriginError::Missing => format!("missing product build on {platform}"),
            OriginError::Job => {
                format!("missing successful product build or upload for {platform}")
            }
            OriginError::Artifact => format!("different original build artifact for {platform}"),
            OriginError::Download => format!("downloaded bytes differ from build for {filename}"),
        })?;
        let job = &row.jobs[index];
        let record = serde_json::json!({"run": self.run_id, "attempt": row.attempt, "job": job["id"],
              "artifact": row.artifact_id, "archive_sha256": a["digest"], "file_sha256": row.downloaded});
        Ok((filename, record))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a64defd5b5208e66f4f1af49a958c01ee5ddacb45096eea822989560ade4f250 Project GitHub jobs and refs into the origin and reference predicates.
pub fn binary_origins(input: impl Read) -> Result<Value, String> {
    let request: OriginRequest = read(input)?;
    verify_check(
        &request.check,
        &request.repository,
        &request.workflow,
        "dev",
        &request.source,
        None,
    )?;
    let builds = origin_pair(
        request.check_id,
        request.check_attempt,
        request.check["id"].as_u64(),
        request.check["run_attempt"].as_u64(),
        || request.platform("macos-aarch64", &request.macos),
        || request.platform("linux-x86_64", &request.linux),
    )?
    .into_iter()
    .collect::<serde_json::Map<_, _>>();
    Ok(serde_json::json!({"source":request.source,
        "check":{"run":request.check_id,"attempt":request.check_attempt},"builds":builds}))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Publication {
    Draft {
        verify: bool,
        origins: bool,
        expected: String,
        release: Value,
    },
    Main {
        source: String,
        reference: Value,
    },
    Ref {
        name: String,
        source: String,
        reference: Value,
    },
    Checksums {
        expected: Vec<String>,
        lines: Vec<String>,
    },
    Notes {
        expected: String,
        release: Value,
    },
    State {
        tag: String,
        source: String,
        prerelease: bool,
        assets: std::collections::BTreeMap<String, String>,
        reference: Value,
        release: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eec16693951ea433b99ec82466877ba4553a0ef3dd8c169fc63e5d2c2cce0841 Project GitHub jobs and refs into the origin and reference predicates.
fn ref_status(reference: &Value, name: &str, source: &str) -> u8 {
    crate::verified_recipe::delivery::selected_ref(
        !reference.is_null(),
        reference["ref"].as_str(),
        name,
        reference["object"]["type"].as_str(),
        reference["object"]["sha"].as_str(),
        source,
    )
}

#[cfg(not(verus_keep_ghost))]
impl crate::verified_recipe::delivery::PendingAssets
    for std::collections::BTreeMap<String, String>
{
    // verus-boundary a8aff40a5421bb63d67213b5bb3c447ff0b592506521d351862e956c94d1828f Implement PendingAssets removal using the native map.
    fn take(&mut self, name: &str) -> Option<String> {
        self.remove(name)
    }
}

#[cfg(not(verus_keep_ghost))]
impl crate::verified_recipe::delivery::PublicationInventory
    for std::collections::BTreeMap<String, String>
{
    // verus-boundary ec2f6249e0138cc3951cd3b2e2089f1fbd78e9013aefa5e54a23de4c25c84672 Read the number of entries left in the native asset map after removal.
    fn remaining(&self) -> usize {
        self.len()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 363887c8758a33a94c384d124b72a39c7df824535d9fb06d809c1b27b2eef9a2 Parse the checksum file for the verified line comparison.
pub(crate) fn verify_manifest_lines(
    mut expected: Vec<String>,
    mut lines: Vec<String>,
) -> Result<(), String> {
    expected.sort_unstable();
    lines.sort_unstable();
    let expected: Vec<_> = expected.iter().map(String::as_str).collect();
    let actual: Vec<_> = lines.iter().map(String::as_str).collect();
    if crate::verified_recipe::delivery::checksum_lines(&expected, &actual) {
        Ok(())
    } else {
        Err("asset checksums differ from SHA256SUMS".into())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 036067d626f1176aa2271f25770de4fb36a32a3cc74444d3e9944f76148ce04d Decode publication fields and digest rows in provider order and serialize verified decisions and missing names.
pub fn publication(input: impl Read) -> Result<Value, String> {
    use crate::verified_recipe::delivery as policy;
    use serde_json::json;
    match read(input)? {
        Publication::Draft {
            verify,
            origins,
            expected,
            release,
        } => {
            use policy::DraftNotes;
            match policy::draft_notes(verify, origins, release["body"].as_str(), &expected) {
                DraftNotes::Keep => Ok(Value::Bool(false)),
                DraftNotes::Replace => Ok(Value::Bool(true)),
                DraftNotes::Refuse => Err("different build origins on draft".into()),
            }
        }
        Publication::Main { source, reference } => {
            use policy::MainRef;
            match policy::main_ref(
                reference["ref"].as_str(),
                reference["object"]["type"].as_str(),
                reference["object"]["sha"].as_str(),
                &source,
            ) {
                MainRef::Current => Ok(Value::Bool(false)),
                MainRef::FastForward => Ok(Value::Bool(true)),
                MainRef::Invalid => Err("invalid main reference before publication".into()),
            }
        }
        Publication::Ref {
            name,
            source,
            reference,
        } => {
            if ref_status(&reference, &name, &source) != 1 {
                return Err(format!(
                    "reference {name} does not identify the selected commit"
                ));
            }
            Ok(Value::Null)
        }
        Publication::Notes { expected, release } => Ok(Value::Bool(policy::text_fields(&[(
            release["body"].as_str(),
            &expected,
        )]))),
        Publication::Checksums { expected, lines } => {
            if expected.len() != 2 {
                return Err("asset checksums differ from SHA256SUMS".into());
            }
            verify_manifest_lines(expected, lines)?;
            Ok(Value::Null)
        }
        Publication::State {
            tag,
            source,
            prerelease,
            assets,
            reference,
            release,
        } => {
            let version = tag.strip_prefix('v').ok_or("expected a v-prefixed tag")?;
            let (core, serial) = version
                .split_once("-alpha.")
                .map_or((version, None), |(core, serial)| (core, Some(serial)));
            let parts: Vec<_> = core.split('.').collect();
            let pins: Vec<_> = assets.values().map(String::as_str).collect();
            policy::publication_request(prerelease, core, &parts, serial, &pins)?;
            let reference = ref_status(&reference, &format!("refs/tags/{tag}"), &source);
            let rows = release["assets"].as_array().map(|items| {
                items
                    .iter()
                    .map(crate::publication::observed_asset)
                    .collect::<Vec<_>>()
            });
            let existing = (!release.is_null()).then(|| policy::ExistingRelease {
                id: release["id"].as_u64(),
                tag: release["tag_name"].as_str(),
                preview: release["prerelease"].as_bool(),
                draft: release["draft"].as_bool(),
                target: release["target_commitish"].as_str(),
                assets: rows.as_deref(),
            });
            let mut missing = assets;
            let (action, create_tag) = policy::decide_publication(
                &mut missing,
                &tag,
                prerelease,
                &source,
                reference,
                existing,
            )
            .map_err(|failure| {
                use policy::{PublicationAssetError, PublicationFailure};
                match failure {
                    PublicationFailure::Identity => {
                        "existing release identity or channel differs".to_owned()
                    }
                    PublicationFailure::NoAssets => "missing release assets array".to_owned(),
                    PublicationFailure::Conflict => {
                        "release or tag conflicts with the selected publication".to_owned()
                    }
                    PublicationFailure::Asset((i, cause)) => match cause {
                        PublicationAssetError::MissingName => "missing asset name".to_owned(),
                        PublicationAssetError::UnexpectedName => {
                            "unexpected or duplicate existing asset".to_owned()
                        }
                        PublicationAssetError::DifferentBytes => format!(
                            "existing release asset differs from selected bytes: {}",
                            rows.as_ref().unwrap()[i].0.unwrap()
                        ),
                    },
                }
            })?;
            Ok(
                json!({"action":action, "create_tag":create_tag, "missing":missing.keys().collect::<Vec<_>>()}),
            )
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<E, F: FnMut(u64) -> Result<bool, E>> InstallPageReader<E> for F {
    // verus-boundary 0ac8213249df7a8f1ec11979c2f2f360b3aa2d882f9892353e4237ef89ce8a4a Implement the install page reader against the supplied response source.
    fn read(&mut self, page: u64) -> Result<bool, E> {
        self(page)
    }
}

/// Only the public GitHub API is used for installation. Do not use GH_HOST or
/// forward gh diagnostics, since either stream might contain credential material.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3f6121268ae3d059c7a0d280eec68974be5c707d34b8202584ef5eababd03f4d Supply native environment, process and UTF-8 observations to page_credentials.
pub fn install_page_token(
    env: impl Fn(&str) -> Option<std::ffi::OsString>,
    run: impl FnOnce(std::process::Command) -> std::io::Result<std::process::Output>,
) -> Result<Option<String>, String> {
    page_credentials(
        |key| env(key).filter(|v| !v.is_empty()),
        || observe_login(run),
        |value: std::ffi::OsString| {
            checked_token(value.to_str().ok_or("invalid GitHub token encoding"))
        },
        |bytes: Vec<u8>| checked_token(gh_token_text(&bytes)),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a8e59194c4fc0d377af5ebc8539d80beedb1ed10ed4f79cc129f5a1f3e37c8e Observe the public-host command exit and stdout with discarded stderr.
fn observe_login(
    run: impl FnOnce(std::process::Command) -> std::io::Result<std::process::Output>,
) -> LoginToken<Vec<u8>> {
    use std::{
        io::ErrorKind,
        process::{Command, Stdio},
    };
    let mut gh = Command::new("gh");
    gh.args(["auth", "token", "--hostname", "github.com"])
        .stdin(Stdio::null())
        .stderr(Stdio::null());
    match run(gh) {
        Err(e) if e.kind() == ErrorKind::NotFound => LoginToken::Absent,
        Err(_) => LoginToken::Unavailable,
        Ok(output) => LoginToken::Output(output.status.code(), output.stdout),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2123b83f6f554f9467b4450f94e81a50be643497a866a501003aa06084cfb4e8 Decode stdout and observe at most one terminal CRLF or LF.
fn gh_token_text(bytes: &[u8]) -> Result<&str, &'static str> {
    let token = std::str::from_utf8(bytes).map_err(|_| "invalid gh token encoding")?;
    Ok(token
        .strip_suffix("\r\n")
        .or_else(|| token.strip_suffix('\n'))
        .unwrap_or(token))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f640f9d89ea373e69d60eb29f4ea2d720091ed92f6b997c8048aba5a97917fd4 Decode the last HTTP status and rate-limit header for page_failure.
pub fn install_page_error(raw: &str) -> Option<&'static str> {
    use crate::verified_recipe::release_document::split;
    let start = raw.rfind("\nHTTP/").map_or(0, |i| i + 1);
    let (status, headers, _) = split(raw[start..].as_bytes()).ok()?;
    let limited = headers
        .get("x-ratelimit-remaining")
        .is_some_and(|v| v == "0");
    page_failure(status, limited)
}

/// Collect the original response files in a fresh directory in the caller's private
/// installation scratch. Only a complete, successfully parsed series is published.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 71610551cdfdb319226b5d251e3506608bbe975b82f6652e91b1e87472a2dac3 Execute curl and publish the downloaded files after collect_install_pages completes.
pub fn download_install_pages(
    repository: &str,
    directory: &std::path::Path,
    token: impl FnOnce() -> Result<Option<String>, String>,
    mut run_curl: impl FnMut(std::process::Command, &[u8]) -> Result<i32, String>,
) -> Result<i32, String> {
    use crate::verified_recipe::delivery::name;
    use std::{fs, io::ErrorKind, process::Command};

    let (owner, project) = repository
        .split_once('/')
        .ok_or("invalid GitHub repository")?;
    if !name(owner.as_bytes()) || !name(project.as_bytes()) {
        return Err("invalid GitHub repository".into());
    }
    match fs::symlink_metadata(directory) {
        Err(error) if error.kind() == ErrorKind::NotFound => (),
        Err(error) => return Err(error.to_string()),
        Ok(_) => {
            return Err(format!(
                "page directory already exists: {}",
                directory.display()
            ));
        }
    }
    let parent = directory
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(std::path::Path::new("."));
    let stage = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let mut authorization = String::new();
    if let Some(value) = token()? {
        authorization = format!("Authorization: Bearer {value}\n");
    }
    enum Failure {
        Transport(i32),
        Invalid(String),
    }
    let mut read = |page: u64| -> Result<bool, Failure> {
        let stem = format!("{page:020}");
        let headers = stage.path().join(format!("{stem}.headers"));
        let body = stage.path().join(format!("{stem}.json"));
        let mut curl = Command::new("curl");
        curl.env_remove("GITHUB_TOKEN").env_remove("GH_TOKEN");
        curl.args([
            "--disable",
            "--proto",
            "=https",
            "--fail",
            "--silent",
            "--show-error",
        ]);
        if !authorization.is_empty() {
            curl.args(["-H", "@-"]);
        }
        curl.arg("-D")
            .arg(&headers)
            .arg("-o")
            .arg(&body)
            .arg(format!(
                "https://api.github.com/repos/{repository}/releases?per_page=100&page={page}"
            ));
        let status = run_curl(curl, authorization.as_bytes()).map_err(Failure::Invalid)?;
        if status != 0 {
            if status == 22 {
                if let Some(message) = fs::read_to_string(&headers)
                    .ok()
                    .and_then(|raw| install_page_error(&raw))
                {
                    eprintln!("{message}");
                }
            }
            eprintln!("Failed to read releases for {repository} (page {page}).");
            return Err(Failure::Transport(status));
        }
        let raw = fs::read_to_string(&headers)
            .map_err(|e| Failure::Invalid(format!("{}: {e}", headers.display())))?;
        let more = release_page_state(&raw).map_err(Failure::Invalid)?;
        if !body.is_file() {
            return Err(Failure::Invalid(format!(
                "missing release page {}",
                body.display()
            )));
        }
        Ok(more)
    };
    match collect_install_pages(&mut read) {
        PageEnd::Failed(Failure::Transport(status)) => return Ok(status),
        PageEnd::Failed(Failure::Invalid(error)) => return Err(error),
        PageEnd::Exhausted => return Err("release page number overflow".into()),
        PageEnd::Complete => fs::rename(stage.path(), directory).map_err(|e| e.to_string())?,
    }
    Ok(0)
}

/// Pass the optional authentication header on stdin. Always join curl so its
/// transport failure takes precedence when the child exited before reading it.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c2ddfed8ea2d8134e433a872b27c7856fbd68399b589018efcf084161d12fd3d Run curl with the supplied native stdin and capture its status.
pub fn run_page_curl(mut command: std::process::Command, input: &[u8]) -> Result<i32, String> {
    use std::{io::Write, os::unix::process::ExitStatusExt, process::Stdio};
    let mut child = command
        .stdin(if input.is_empty() {
            Stdio::null()
        } else {
            Stdio::piped()
        })
        .spawn()
        .map_err(|e| format!("curl: {e}"))?;
    let wrote = child
        .stdin
        .take()
        .map(|mut pipe| pipe.write_all(input))
        .unwrap_or(Ok(()));
    finish_page_curl(wrote, || {
        let status = child.wait()?;
        Ok((status.code(), status.signal()))
    })
    .map_err(|e| e.to_string())
}
