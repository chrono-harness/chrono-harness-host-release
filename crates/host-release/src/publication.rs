//! GitHub 发布状态机。命令边界可替换；同一版本只续传相同资产。
#[cfg(verus_keep_ghost)]
use super::{delivery as policy, same_text, workflow_identity as identity};
#[cfg(not(verus_keep_ghost))]
use crate::identity;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{delivery as policy, same_text};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
#[derive(Clone, Copy)]
pub(crate) enum CommandProfile { Component, Landing, Template, QuietTemplate }

pub(crate) fn command_seconds(profile: CommandProfile) -> (seconds: u64)
    ensures seconds == match profile {
        CommandProfile::Component => 60u64,
        CommandProfile::Landing => 30u64,
        _ => 45u64,
    },
{
    match profile {
        CommandProfile::Component => 60,
        CommandProfile::Landing => 30,
        _ => 45,
    }
}

pub(crate) fn template_profile(quiet: bool) -> (profile: CommandProfile)
    ensures if quiet { profile is QuietTemplate } else { profile is Template },
{
    if quiet { CommandProfile::QuietTemplate } else { CommandProfile::Template }
}

pub(crate) enum CommandMode { Direct, Timed { seconds: u64, quiet: bool } }

pub(crate) fn command_mode(profile: CommandProfile, args: &[String]) -> (mode: CommandMode)
    ensures match profile {
        CommandProfile::Component => mode matches CommandMode::Timed { seconds: 60, quiet: false },
        CommandProfile::Landing => mode matches CommandMode::Timed { seconds: 30, quiet: false },
        _ => if exists|i:int| 0 <= i < args.len() && (#[trigger] args@[i])@ == "--include"@ {
            mode matches CommandMode::Timed { seconds: 45, quiet }
                && quiet == (profile is QuietTemplate)
        } else {
            mode is Direct
        },
    },
{
    if matches!(profile, CommandProfile::Template | CommandProfile::QuietTemplate) {
        let mut i = 0;
        while i < args.len()
            invariant
                i <= args.len(),
                forall|j:int| 0 <= j < i ==> (#[trigger] args@[j])@ != "--include"@,
            decreases args.len() - i,
        {
            if same_text(args[i].as_str(), "--include") {
                return CommandMode::Timed { seconds: command_seconds(profile), quiet: matches!(profile, CommandProfile::QuietTemplate) };
            }
            i += 1;
        }
        CommandMode::Direct
    } else {
        CommandMode::Timed { seconds: command_seconds(profile), quiet: false }
    }
}

/// A child with no observed exit must be joined before the result is returned.
pub(crate) fn finish_child<T, E, R>(first: Result<Option<T>, E>, reap: R) -> (out: Result<Option<T>, E>)
    where R: FnOnce() -> Result<(), E>,
    requires !(first matches Ok(Some(_))) ==> reap.requires(()),
    ensures if first matches Ok(Some(_)) { out == first } else {
        (out == first && reap.ensures((), Ok(())))
            || (out matches Err(error) && reap.ensures((), Err(error)))
    },
{
    if !matches!(first, Ok(Some(_))) {
        let finished = reap();
        assert(reap.ensures((), finished));
        finished?;
    }
    Ok(first?)
}

/// The command is already joined when its capture is read. Keep a signalled
/// child's result distinct from a successful capture.
pub(crate) fn read_child<T, E, F>(exit: Option<i32>, read: F) -> (out: Result<(i32, T), E>)
    where F: FnOnce() -> Result<T, E>,
    requires read.requires(()),
    ensures match out {
        Ok((code, bytes)) => code == exit.unwrap_or(-1i32) && read.ensures((), Ok(bytes)),
        Err(error) => read.ensures((), Err(error)),
    },
{
    let code = exit.unwrap_or(-1);
    let output = read();
    assert(read.ensures((), output));
    Ok((code, output?))
}

pub(crate) fn prepare_request_body<T, P, E, W>(body: Option<T>, write: W) -> (out: Result<Option<P>, E>)
    where W: FnOnce(T) -> Result<P, E>,
    requires body is Some ==> write.requires((body.unwrap(),)),
    ensures match body {
        None => out == Ok(None),
        Some(value) => match out {
            Ok(Some(path)) => write.ensures((value,), Ok(path)),
            Err(reason) => write.ensures((value,), Err(reason)),
            Ok(None) => false,
        },
    },
{
    match body {
        None => Ok(None),
        Some(value) => Ok(Some(write(value)?)),
    }
}

pub(crate) open spec fn legal_name(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && bytes != seq![46u8] && bytes != seq![46u8,46]
        && forall|i:int| 0 <= i < bytes.len() ==> policy::name_byte(#[trigger] bytes[i])
}

pub(crate) open spec fn valid_scope(repository: Option<(&str,&str)>, workflow: u64,
    workflow_path: bool, branch: &str, stable: &str) -> bool
{
    repository matches Some((owner,repo))
        && legal_name(owner.spec_bytes()) && legal_name(repo.spec_bytes())
        && workflow > 0 && workflow_path && branch@.len() > 0
        && legal_name(stable.spec_bytes()) && branch@ != stable@
}

pub(crate) fn config_scope(repository: Option<(&str,&str)>, workflow: u64,
    workflow_path: bool, branch: &str, stable: &str) -> (valid: bool)
    ensures valid == valid_scope(repository, workflow, workflow_path, branch, stable),
{
    let Some((owner, repo)) = repository else { return false; };
    policy::name(owner.as_bytes()) && policy::name(repo.as_bytes()) && workflow != 0
        && workflow_path && !branch.is_empty() && policy::name(stable.as_bytes())
        && !same_text(branch, stable)
}

/// Check the admitted declaration before passing its original path to the lexical check.
pub(crate) fn declared_path<'a,D,P>(
    repository:Option<(&str,&str)>, workflow:u64, shape:bool,
    branch:&str, stable:&str, path:&'a str, invalid:D, check:P,
) -> (out:Result<(),String>)
    where D:FnOnce()->String, P:FnOnce(&'a str)->Result<(),String>,
    requires
        !valid_scope(repository,workflow,shape,branch,stable) ==> invalid.requires(()),
        valid_scope(repository,workflow,shape,branch,stable) ==> check.requires((path,)),
    ensures
        if valid_scope(repository,workflow,shape,branch,stable) { check.ensures((path,),out) }
        else { out matches Err(error) && invalid.ensures((),error) },
{
    if !config_scope(repository,workflow,shape,branch,stable) { return Err(invalid()); }
    check(path)
}

/// An absent journal consumes no record. The opened journal and original
/// event travel together through the append and sync observations.
pub(crate) fn append_ownership<'a,W,T,A,S>(writer:Option<W>, event:&'a T, append:A, sync:S)
    -> (out:Result<(),String>)
    where A:FnOnce(W,&'a T)->Result<W,String>, S:FnOnce(W)->Result<(),String>,
    requires
        writer matches Some(w) ==> append.requires((w,event)),
        forall|w:W,ready:W| writer == Some(w)
            && #[trigger] append.ensures((w,event),Ok(ready)) ==> sync.requires((ready,)),
    ensures match writer {
        None => out == Ok(()),
        Some(w) => (out matches Err(e) && append.ensures((w,event),Err(e)))
            || exists|ready:W| #[trigger] append.ensures((w,event),Ok(ready)) && sync.ensures((ready,),out),
    },
{
    let Some(w) = writer else { return Ok(()); };
    super::recipe::preview::write_then_finish(Ok(w),event,append,sync)
}

pub(crate) fn configured_ci<C, T, E, L, V>(
    valid: Result<C, E>, original: Option<(u64,u64)>, missing: E, load: L, verify: V,
) -> (out: Result<T,E>)
    where L: FnOnce(C,u64,u64) -> Result<T,E>, V: FnOnce(&T,u64,u64) -> Result<(),E>,
    requires valid is Ok && original is Some
            ==> load.requires((valid->Ok_0,original.unwrap().0,original.unwrap().1)),
        forall|run:T| valid is Ok && original is Some
            && #[trigger] load.ensures((valid->Ok_0,original.unwrap().0,original.unwrap().1),Ok(run))
            ==> verify.requires((&run,original.unwrap().0,original.unwrap().1)),
    ensures if valid is Err { out == Err(valid->Err_0) }
        else if original is None { out == Err(missing) }
        else {
            let (id, attempt) = original.unwrap();
            (out matches Err(error) && load.ensures((valid->Ok_0,id,attempt),Err(error)))
            || exists|run:T| #[trigger] load.ensures((valid->Ok_0,id,attempt),Ok(run)) &&
                match out {
                    Err(error) => verify.ensures((&run,id,attempt),Err(error)),
                    Ok(checked) => checked == run && verify.ensures((&run,id,attempt),Ok(())),
                }
        },
{
    let command = valid?;
    let Some((id, attempt)) = original else { return Err(missing); };
    let received = load(command,id,attempt);
    assert(load.ensures((command,id,attempt),received));
    let run = received?;
    assert(load.ensures((command,id,attempt),Ok(run)));
    let checked = verify(&run,id,attempt);
    assert(verify.ensures((&run,id,attempt),checked));
    checked?;
    Ok(run)
}

pub(crate) fn publication_header(tag: &str, observed: Option<&str>, id: Option<u64>,
    draft: Option<bool>) -> (out: Result<(u64,bool),&'static str>)
    ensures out == (if !policy::text_pair((observed,tag)) { Err("different release tag") }
        else if id is None || id.unwrap() == 0 { Err("invalid release ID") }
        else if draft is None { Err("invalid release visibility") }
        else { Ok((id.unwrap(),draft.unwrap())) }),
{
    if !policy::text_fields(&[(observed, tag)]) { return Err("different release tag"); }
    let Some(id) = id else { return Err("invalid release ID"); };
    if id == 0 { return Err("invalid release ID"); }
    let Some(draft) = draft else { return Err("invalid release visibility"); };
    Ok((id,draft))
}

pub(crate) fn digest_prefix(bytes: &[u8]) -> (found: bool)
    ensures found == (bytes.len() >= 7 && bytes@.take(7) == seq![115u8,104,97,50,53,54,58]),
{
    let prefix = [115u8,104,97,50,53,54,58];
    if bytes.len() < 7 { return false; }
    assert(prefix@ =~= seq![115u8,104,97,50,53,54,58]);
    let mut i = 0;
    while i < 7
        invariant bytes.len() >= 7, i <= 7, prefix@ == seq![115u8,104,97,50,53,54,58],
            forall|j:int| 0 <= j < i ==> #[trigger] bytes@[j] == prefix@[j],
        decreases 7 - i,
    {
        if bytes[i] != prefix[i] {
            assert(bytes@.take(7)[i as int] != prefix@[i as int]);
            assert(bytes@.take(7) != seq![115u8,104,97,50,53,54,58]);
            return false;
        }
        i += 1;
    }
    assert(bytes@.take(7) =~= prefix@);
    true
}

pub(crate) fn inspect_public<C,T,E,I,V>(
    source: Result<(C,T,u64,bool),E>, incomplete: E, inventory: I, tag: V,
) -> (out: Result<T,E>)
    where I: FnOnce(C,u64) -> Result<(C,usize),E>, V: FnOnce(C) -> Result<(),E>,
    requires
        source matches Ok((commands,_,id,false)) ==> inventory.requires((commands,id)),
        forall|next:C| #![trigger tag.requires((next,))]
            source matches Ok((commands,_,id,false)) && inventory.ensures((commands,id),Ok((next,0usize)))
            ==> tag.requires((next,)),
    ensures match source {
        Err(error) => out == Err(error),
        Ok((commands,release,id,draft)) => if draft { out == Err(incomplete) }
            else { (out matches Err(error) && inventory.ensures((commands,id),Err(error)))
                || exists|next:C,n:usize| #[trigger] inventory.ensures((commands,id),Ok((next,n))) &&
                    if n != 0 { out == Err(incomplete) }
                    else { match out {
                        Err(error) => tag.ensures((next,),Err(error)),
                        Ok(document) => document == release && tag.ensures((next,),Ok(())),
                    } }
            },
    },
{
    let (commands,release,id,draft) = source?;
    if draft { return Err(incomplete); }
    let read = inventory(commands,id);
    assert(inventory.ensures((commands,id),read));
    let (next,missing) = read?;
    assert(inventory.ensures((commands,id),Ok((next,missing))));
    if missing != 0 { return Err(incomplete); }
    let checked = tag(next);
    assert(tag.ensures((next,),checked));
    checked?;
    Ok(release)
}

pub(crate) fn transfer_asset<F,S,E,R,D>(destination: Result<F,E>, transfer: R, failure: D)
    -> (out: Result<(),E>)
    where R: FnOnce(F) -> Result<(S,bool),E>, D: FnOnce(S) -> E,
    requires
        destination is Ok ==> transfer.requires((destination->Ok_0,)),
        forall|status:S| destination is Ok && #[trigger] transfer.ensures((destination->Ok_0,),Ok((status,false)))
            ==> failure.requires((status,)),
    ensures match destination {
        Err(error) => out == Err(error),
        Ok(file) => (out matches Err(error) && transfer.ensures((file,),Err(error)))
            || exists|status:S, success:bool| #[trigger] transfer.ensures((file,),Ok((status,success))) &&
                if success { out == Ok(()) } else {
                    out matches Err(error) && failure.ensures((status,),error)
                },
    },
{
    let file = destination?;
    let received = transfer(file);
    assert(transfer.ensures((file,),received));
    let (status,success) = received?;
    assert(transfer.ensures((file,),Ok((status,success))));
    if success { Ok(()) } else { Err(failure(status)) }
}

pub(crate) fn asset_post_args(repo: &str, release: &str, name: &str, size: &str, path: &str)
    -> (args: [String; 10])
    ensures
        args@[0]@ == "api"@ && args@[1]@ == "--method"@ && args@[2]@ == "POST"@,
        args@[3]@ == "https://uploads.github.com/repos/"@ + repo@ + "/releases/"@ + release@ + "/assets?name="@ + name@,
        args@[4]@ == "-H"@ && args@[5]@ == "Content-Type: application/octet-stream"@,
        args@[6]@ == "-H"@ && args@[7]@ == "Content-Length: "@ + size@,
        args@[8]@ == "--input"@ && args@[9]@ == path@,
{
    let mut endpoint = "https://uploads.github.com/repos/".to_string();
    endpoint.push_str(repo);
    endpoint.push_str("/releases/");
    endpoint.push_str(release);
    endpoint.push_str("/assets?name=");
    endpoint.push_str(name);
    let mut length = "Content-Length: ".to_string();
    length.push_str(size);
    [
        "api".to_string(), "--method".to_string(), "POST".to_string(), endpoint,
        "-H".to_string(), "Content-Type: application/octet-stream".to_string(),
        "-H".to_string(), length, "--input".to_string(), path.to_string(),
    ]
}

fn line_break(character: char) -> (split: bool)
    ensures split == (10 <= character as u32 <= 13 || 28 <= character as u32 <= 30
        || character as u32 == 133 || character as u32 == 8232 || character as u32 == 8233),
{
    matches!(character, '\n' | '\r' | '\x0b' | '\x0c' | '\x1c' | '\x1d' | '\x1e'
        | '\u{85}' | '\u{2028}' | '\u{2029}')
}

pub(crate) type TagObject = (Option<String>, Option<String>);

/// A tag read advances both the command session and the object being checked.
/// The bound counts inspected objects. Even the last tag must be read first.
#[verifier::prophetic]
pub(crate) open spec fn tag_result<C,E,R,F>(session:C, object:TagObject, left:nat,
    read:R, reject:F, out:Result<String,E>) -> bool
    where R:Fn(C,String)->Result<(C,TagObject),E>, F:FnOnce(&'static str)->E,
    decreases left,
{
    if left == 0 {
        out matches Err(e) && reject.ensures(("release tag nesting exceeds supported bound",),e)
    } else if !(object.0 matches Some(id) && (exists|s:&str| s@ == id@ && policy::release_oid(s.spec_bytes()))) {
        out matches Err(e) && reject.ensures(("invalid tag object identity",),e)
    } else if object.1 matches Some(kind) && kind@ == "commit"@ {
        out == Ok(object.0.unwrap())
    } else if object.1 matches Some(kind) && kind@ == "tag"@ {
        let oid = object.0.unwrap();
        (out matches Err(e) && read.ensures((session,oid),Err(e)))
            || exists|next:C, target:TagObject| #[trigger] read.ensures((session,oid),Ok((next,target)))
                && tag_result(next,target,(left-1) as nat,read,reject,out)
    } else {
        out matches Err(e) && reject.ensures(("release tag points at another source",),e)
    }
}

fn follow_tag<C,E,R,F>(session:C, object:TagObject, left:usize, read:R, reject:F)
    -> (out:Result<String,E>)
    where R:Fn(C,String)->Result<(C,TagObject),E>, F:FnOnce(&'static str)->E,
    requires forall|c:C, oid:String| read.requires((c,oid)),
        forall|reason:&'static str| reject.requires((reason,)),
    ensures tag_result(session,object,left as nat,read,reject,out),
    decreases left,
{
    if left == 0 { return Err(reject("release tag nesting exceeds supported bound")); }
    let oid = match object.0 {
        Some(id) if policy::valid_release_oid(id.as_str().as_bytes()) => id,
        _ => return Err(reject("invalid tag object identity")),
    };
    match object.1 {
        Some(kind) if same_text(kind.as_str(),"commit") => Ok(oid),
        Some(kind) if same_text(kind.as_str(),"tag") => {
            let observed = read(session,oid);
            assert(read.ensures((session,oid),observed));
            let (next,target) = observed?;
            assert(read.ensures((session,oid),Ok((next,target))));
            follow_tag(next,target,left-1,read,reject)
        },
        _ => Err(reject("release tag points at another source")),
    }
}

pub(crate) fn release_commit<C,E,R,F>(session:C, object:TagObject, read:R, reject:F)
    -> (out:Result<String,E>)
    where R:Fn(C,String)->Result<(C,TagObject),E>, F:FnOnce(&'static str)->E,
    requires forall|c:C, oid:String| read.requires((c,oid)),
        forall|reason:&'static str| reject.requires((reason,)),
    ensures tag_result(session,object,4,read,reject,out),
{
    follow_tag(session,object,4,read,reject)
}

/// Only an absence already authorized by the API policy can skip resolution.
pub(crate) fn check_reference<T,R>(reference:Result<Option<T>,String>, source:&str, resolve:R)
    -> (out:Result<(),String>)
    where R:FnOnce(T)->Result<String,String>,
    requires forall|t:T| reference == Ok(Some(t)) ==> resolve.requires((t,)),
    ensures match reference {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(()),
        Ok(Some(t)) => (out matches Err(e) && resolve.ensures((t,),Err(e)))
            || exists|commit:String| #[trigger] resolve.ensures((t,),Ok(commit))
                && if commit@ == source@ { out == Ok(()) }
                    else { out matches Err(e) && e@ == "E_RELEASE_PUBLICATION: release tag points at another source"@ },
    },
{
    let Some(record) = reference? else { return Ok(()); };
    let observed = resolve(record);
    assert(resolve.ensures((record,),observed));
    let commit = observed?;
    assert(resolve.ensures((record,),Ok(commit)));
    if same_text(commit.as_str(),source) { Ok(()) }
    else { Err("E_RELEASE_PUBLICATION: release tag points at another source".to_string()) }
}

/// Only a new annotated object for this tag and commit can back a new ref.
fn annotation_oid<'a>(sha: Option<&'a str>, tag: Option<&str>, expected: &str,
    kind: Option<&str>, target: Option<&str>, commit: &str)
    -> (out: Result<&'a str, &'static str>)
    ensures out == match sha {
        Some(id) if policy::release_oid(id.spec_bytes()) =>
            if policy::text_pair((tag,expected)) && policy::text_pair((kind,"commit"))
                && policy::text_pair((target,commit)) { Ok(id) }
            else { Err("annotated tag response differs from the requested target") },
        _ => Err("invalid annotated tag OID"),
    },
{
    let id = match sha {
        Some(id) if policy::valid_release_oid(id.as_bytes()) => id,
        _ => return Err("invalid annotated tag OID"),
    };
    let fields = [(tag,expected),(kind,"commit"),(target,commit)];
    if policy::text_fields(&fields) { Ok(id) }
    else { Err("annotated tag response differs from the requested target") }
}

/// Existing tags require readback, never a new ownership event.
fn claim_or_verify<C,E,V,N>(commands:C, lookup:Result<bool,E>, verify:V, create:N)
    -> (out:Result<(),E>)
    where V: FnOnce(C)->Result<(),E>, N: FnOnce(C)->Result<(),E>,
    requires lookup == Ok(true) ==> verify.requires((commands,)),
        lookup == Ok(false) ==> create.requires((commands,)),
    ensures match lookup {
        Err(e) => out == Err(e),
        Ok(true) => verify.ensures((commands,),out),
        Ok(false) => create.ensures((commands,),out),
    },
{
    if lookup? { verify(commands) } else { create(commands) }
}

spec fn confirmed_reference(fields: [Option<&str>;3], reference: &str, object: &str) -> bool {
    policy::text_pair((fields@[0],reference)) && policy::text_pair((fields@[1],"tag"))
        && policy::text_pair((fields@[2],object))
}

/// Creation and both cleanup observations must refer to the same annotated tag.
fn matches_reference(fields: [Option<&str>;3], reference: &str, object: &str) -> (matched: bool)
    ensures matched == confirmed_reference(fields, reference, object),
{
    policy::text_fields(&[(fields[0],reference),(fields[1],"tag"),(fields[2],object)])
}

/// A successful readback after a failed request permits use, but cannot prove creation.
fn record_reference<C,R,V>(session:C, created: Result<[Option<&str>;3],String>, reference:&str, object:&str,
    record:R, verify:V) -> (out:Result<(),String>)
    where R:FnOnce(C)->Result<(),String>, V:FnOnce(C)->Result<(),String>,
    requires created is Err ==> verify.requires((session,)),
        created is Ok && confirmed_reference(created->Ok_0,reference,object) ==> record.requires((session,)),
    ensures match created {
        Ok(fields) => if confirmed_reference(fields,reference,object) { record.ensures((session,),out) }
            else { out matches Err(e) && e@ == "E_RELEASE_PUBLICATION: tag creation response differs from the requested ref"@ },
        Err(original) => match out {
            Ok(()) => verify.ensures((session,),out),
            Err(e) => e == original && exists|ignored:String| verify.ensures((session,),Err(ignored)),
        },
    },
{
    match created {
        Err(original) => {
            let observed = verify(session);
            assert(verify.ensures((session,),observed));
            match observed {
                Ok(_) => observed,
                Err(_cause) => { assert(verify.ensures((session,),Err(_cause))); Err(original) },
            }
        },
        Ok(fields) => {
            if matches_reference(fields, reference, object) { record(session) }
            else { Err("E_RELEASE_PUBLICATION: tag creation response differs from the requested ref".to_string()) }
        },
    }
}

pub enum OwnershipStep { Request, Draft, Tag, Refuse }

pub fn ownership_step(event: &str, requested: bool, release: Option<u64>, has_ref: bool,
    id: Option<u64>, supplied_ref: bool, valid_ref: bool) -> (step: OwnershipStep)
    ensures
        (step is Request) == (event@ == "draft-create-requested"@ && !requested
            && release.is_none() && !has_ref && id.is_none() && !supplied_ref),
        (step is Draft) == (event@ == "draft-created"@ && requested && release.is_none()
            && !has_ref && id.is_some() && id.unwrap() > 0 && !supplied_ref),
        (step is Tag) == (event@ == "tag-created"@ && requested && release.is_some()
            && release == id && !has_ref && supplied_ref && valid_ref),
{
    if has_ref { return OwnershipStep::Refuse; }
    if !requested && release.is_none() && id.is_none() && !supplied_ref
        && same_text(event, "draft-create-requested") { OwnershipStep::Request }
    else if requested && release.is_none() && id.is_some() && id.unwrap() > 0
        && !supplied_ref && same_text(event, "draft-created") { OwnershipStep::Draft }
    else if requested && release.is_some() && release == id && supplied_ref && valid_ref
        && same_text(event, "tag-created") { OwnershipStep::Tag }
    else { OwnershipStep::Refuse }
}

pub fn cleanup_scope(repository: bool, target: bool, named: bool, suffix: bool, different: bool)
    -> (ok: bool)
    ensures ok == (repository && target && named && suffix && !different),
{ repository && target && named && suffix && !different }

fn creation_scope(repository: &str, repo: &str, target: &str, oid: &str,
    tag: &[u8], prefix: &[u8]) -> (ok: bool)
    ensures ok == (repository@ == repo@ && target@ == oid@
        && identity::segment(tag@, 0, prefix@) && tag.len() > prefix.len() + 1
        && tag@[prefix.len() as int] == 45 && tag@ != seq![46u8,46]
        && forall|i: int| 0 <= i < tag.len() ==> policy::name_byte(#[trigger] tag[i])),
{
    let suffix = identity::matches_at(tag, 0, prefix)
        && tag.len() - prefix.len() > 1 && tag[prefix.len()] == b'-';
    // The comparison with the first tag is made during replay.
    cleanup_scope(same_text(repository,repo), same_text(target,oid), policy::name(tag), suffix, false)
}

// Bind every decoded line to earlier receipts before it can authorize cleanup.
struct Creation {
    event: String,
    tag: String,
    scoped: bool,
    release_id: Option<u64>,
    ref_oid: Option<String>,
    valid_ref: bool,
}

struct Ownership {
    tag: String,
    release: u64,
    ref_oid: Option<String>,
}

spec fn valid_history(rows: Seq<Creation>) -> bool {
    &&& rows.len() <= 3
    &&& rows.len() >= 1 ==> (rows[0].scoped && rows[0].event@ == "draft-create-requested"@
        && rows[0].release_id.is_none() && rows[0].ref_oid.is_none())
    &&& rows.len() >= 2 ==> (rows[1].scoped && rows[1].tag@ == rows[0].tag@
        && rows[1].event@ == "draft-created"@ && rows[1].ref_oid.is_none()
        && rows[1].release_id.is_some() && rows[1].release_id.unwrap() > 0)
    &&& rows.len() == 3 ==> (rows[2].scoped && rows[2].tag@ == rows[0].tag@
        && rows[2].event@ == "tag-created"@ && rows[2].release_id == rows[1].release_id
        && rows[2].ref_oid.is_some() && rows[2].valid_ref)
}

#[verifier::prophetic]
spec fn decoded_prefix<F: Fn(usize) -> Result<Creation,String>>(read: F, rows: Seq<Creation>) -> bool {
    valid_history(rows) && forall|i: int| 0 <= i < rows.len() ==>
        #[trigger] read.ensures((i as usize,), Ok(rows[i]))
}

/// Never grant ownership from a valid prefix followed by a bad record.
fn replay_ownership<F: Fn(usize) -> Result<Creation,String>>(count: usize, read: F)
    -> (out: Result<Option<Ownership>,String>)
    requires forall|i: usize| i < count ==> read.requires((i,)),
    ensures
        out.is_ok() ==> exists|rows: Seq<Creation>| #[trigger] decoded_prefix(read, rows)
            && rows.len() == count && match out.unwrap() {
                None => count < 2,
                Some(owner) => 2 <= count <= 3 && owner.tag == rows[0].tag
                    && Some(owner.release) == rows[1].release_id
                    && owner.ref_oid == (if count == 3 { rows[2].ref_oid } else { None }),
            },
        out.is_err() ==> exists|rows: Seq<Creation>| #[trigger] decoded_prefix(read, rows)
            && rows.len() < count && (read.ensures((rows.len() as usize,), Err(out->Err_0))
                || exists|bad: Creation| read.ensures((rows.len() as usize,), Ok(bad))
                    && !valid_history(rows.push(bad))
                    && out->Err_0@ == (if !bad.scoped || (rows.len() > 0 && bad.tag@ != rows[0].tag@) {
                        "E_RELEASE_PUBLICATION: creation event is outside the requested cleanup scope"@
                    } else { "E_RELEASE_PUBLICATION: invalid creation event sequence"@ })),
{
    let mut tag: Option<String> = None;
    let mut release = None;
    let mut ref_oid: Option<String> = None;
    let mut i = 0usize;
    let ghost mut rows = Seq::<Creation>::empty();
    while i < count
        invariant
            i <= count, rows.len() == i, decoded_prefix(read, rows),
            tag == (if i == 0 { None } else { Some(rows[0].tag) }),
            release == (if i < 2 { None } else { rows[1].release_id }),
            ref_oid == (if i < 3 { None } else { rows[2].ref_oid }),
            forall|j: usize| j < count ==> read.requires((j,)),
        decreases count - i,
    {
        let observed = read(i);
        assert(read.ensures((i,),observed));
        let row = match observed {
            Err(e) => {
                let failed: Result<Option<Ownership>,String> = Err(e);
                assert(read.ensures((rows.len() as usize,), Err(failed->Err_0)));
                return failed;
            },
            Ok(value) => value,
        };
        let same_tag = match &tag { Some(t) => same_text(t.as_str(),row.tag.as_str()), None => true };
        if !row.scoped || !same_tag {
            assert(!valid_history(rows.push(row)));
            return Err("E_RELEASE_PUBLICATION: creation event is outside the requested cleanup scope".to_string());
        }
        let ghost next = rows.push(row);
        match ownership_step(row.event.as_str(), tag.is_some(), release, ref_oid.is_some(),
            row.release_id, row.ref_oid.is_some(), row.valid_ref) {
            OwnershipStep::Request => tag = Some(row.tag),
            OwnershipStep::Draft => release = row.release_id,
            OwnershipStep::Tag => ref_oid = row.ref_oid,
            OwnershipStep::Refuse => {
                assert(!valid_history(next));
                return Err("E_RELEASE_PUBLICATION: invalid creation event sequence".to_string());
            },
        }
        proof {
            assert(valid_history(next));
            assert forall|j: int| 0 <= j < next.len() implies
                #[trigger] read.ensures((j as usize,), Ok(next[j])) by {
                if j < i { assert(read.ensures((j as usize,), Ok(rows[j]))); }
            }
            rows = next;
        }
        i += 1;
    }
    match release {
        None => Ok(None),
        Some(id) => Ok(Some(Ownership { tag: tag.unwrap(), release: id, ref_oid })),
    }
}

pub fn asset_admitted(name: bool, digest: bool, size: u64) -> (ok: bool)
    ensures ok == (name && digest && size > 0),
{ name && digest && size != 0 }

pub fn may_reuse_draft(declared: bool, same: bool) -> (ok: bool)
    ensures ok == (declared ==> same),
{ !declared || same }

pub fn upload_confirmed(exit: i32, recovered: bool) -> (ok: bool)
    ensures ok == (exit == 0 || recovered),
{ exit == 0 || recovered }

pub fn release_confirmed(readback: bool, inventory: bool) -> (ok: bool)
    ensures ok == (readback && inventory),
{ readback && inventory }

pub fn publication_attempt(run: u64, attempt: u64) -> (valid: bool)
    ensures valid == (run > 0 && attempt > 0),
{
    run > 0 && attempt > 0
}
/// Inventory lookup is bounded to one page. Empty or truncated sets cannot authorize a release.
pub fn publication_request(build_only: bool, valid_tag: bool, assets: usize) -> (ok: bool)
    ensures ok == (!build_only && valid_tag && 1 <= assets < 100),
{ !build_only && valid_tag && assets > 0 && assets < 100 }

pub fn validator_request(count: usize, command: bool, placeholders: usize, repo: bool,
    tag: bool, target: bool) -> (ok: bool)
    ensures ok == (1 <= count < 100 && command && placeholders == 1 && repo && tag && target),
{ publication_request(false, tag, count) && command && placeholders == 1 && repo && target }

pub fn draft_target(observed: Option<&str>, oid: &str, requested: &str, branch_output: bool)
    -> (ok: bool)
    ensures ok == (match observed {
        None => false,
        Some(value) => value@ == oid@ || (!branch_output && value@ == requested@),
    }),
{
    match observed {
        Some(value) => same_text(value, oid) || (!branch_output && same_text(value, requested)),
        None => false,
    }
}

pub fn asset_bytes(digest: &str, size: u64, expected_digest: &str, expected_size: u64) -> (ok: bool)
    ensures ok == (digest@ == expected_digest@ && size == expected_size),
{ size == expected_size && same_text(digest, expected_digest) }

/// A concurrent publication is allowed. A new draft or changed draft cannot inherit validation.
pub fn stable_validation(id: u64, observed: u64, draft: bool, still_draft: bool,
    same_body: bool, same_target: bool) -> (ok: bool)
    ensures ok == (id == observed && (!still_draft || (draft && same_body && same_target))),
{
    if id != observed { return false; }
    if still_draft { draft && same_target && same_body } else { true }
}

pub fn public_readback(expected: u64, observed: u64, reply_draft: Option<bool>,
    observed_draft: Option<bool>) -> (valid: bool)
    ensures valid == (expected == observed && reply_draft == Some(false) && observed_draft == Some(false)),
{ expected == observed && policy::boolean_fields(&[(reply_draft, false), (observed_draft, false)]) }

/// A validated, complete inventory may be reused when public or published when still a draft.
pub fn asset_visibility_action(draft: bool, complete: bool, validated: bool, same_inventory: bool) -> (action: u8)
    ensures (action == 1) == (draft && complete && validated && same_inventory),
            (action == 2) == (!draft && complete && validated && same_inventory),
            (action == 0) == (!complete || !validated || !same_inventory),
{
    if !complete || !validated || !same_inventory { 0 }
    else if draft { 1 } else { 2 }
}

pub fn update_draft<T, E, F>(draft: Option<bool>, missing: usize, current: T, incomplete: E,
    upload: F) -> (out: Result<T, E>)
    where F: FnOnce() -> Result<T, E>,
    requires draft == Some(true) ==> upload.requires(()),
    ensures
        draft == Some(true) ==> upload.ensures((), out),
        draft == Some(false) && missing == 0 ==> out == Ok(current),
        draft.is_none() || (draft == Some(false) && missing > 0) ==> out == Err(incomplete),
{
    match policy::draft_state(draft, missing) {
        0 => Ok(current),
        1 => upload(),
        _ => Err(incomplete),
    }
}

pub(crate) struct ReleaseHeader<'a> {
    pub tag: Option<&'a str>,
    pub target: Option<&'a str>,
    pub prerelease: Option<bool>,
    pub draft: Option<bool>,
    pub id: Option<u64>,
}

/// Both drafts and public records need a matching identity before their ID can be used.
pub(crate) fn release_header_id(row: ReleaseHeader<'_>, version: &str, source: &str,
    channel: &identity::Channel) -> (out: Result<(u64, bool), &'static str>)
    ensures
        out == if !policy::text_pair((row.tag, version)) || !policy::text_pair((row.target, source))
            || row.prerelease != Some(channel is Preview) || row.draft is None {
            Err("existing release has another source, tag or channel")
        } else if policy::positive_spec(row.id) {
            Ok((row.id.unwrap(), row.draft.unwrap()))
        } else {
            Err("missing release ID")
        },
{
    let preview = matches!(channel, identity::Channel::Preview);
    let Some(draft) = row.draft else {
        return Err("existing release has another source, tag or channel");
    };
    if !policy::text_fields(&[(row.tag, version), (row.target, source)])
        || !policy::boolean_fields(&[(row.prerelease, preview)])
    {
        return Err("existing release has another source, tag or channel");
    }
    match row.id {
        Some(id) if policy::positive(row.id) => Ok((id, draft)),
        _ => Err("missing release ID"),
    }
}

/// Ask for the exact prior tag. Only a matching public record may supply
/// the producer link, and even a draft must pass the header check first.
pub(crate) fn previous_record<'a, T, R, H>(repository: &'a str, tag: &'a str, read: R, inspect: H)
    -> (out: Result<Option<T>, String>)
    where R: FnOnce(&'static str, &'a str, &'a str, Option<T>, bool) -> Result<Option<T>, String>,
          H: FnOnce(&T) -> (Result<u64, String>, Option<bool>),
    requires
        read.requires(("GET", repository, tag, None, true)),
        forall|record: T| #[trigger] read.ensures(("GET", repository, tag, None, true), Ok(Some(record)))
            ==> inspect.requires((&record,)),
    ensures
        (out matches Err(e) && read.ensures(("GET", repository, tag, None, true), Err(e)))
        || (out == Ok(None) && read.ensures(("GET", repository, tag, None, true), Ok(None)))
        || exists|record: T, header: Result<u64, String>, draft: Option<bool>|
            #[trigger] read.ensures(("GET", repository, tag, None, true), Ok(Some(record)))
            && #[trigger] inspect.ensures((&record,), (header, draft))
            && match header {
                Err(e) => out == Err(e),
                Ok(_) => out == if draft == Some(false) { Ok(Some(record)) } else { Ok(None) },
            },
{
    let answer = read("GET", repository, tag, None, true);
    assert(read.ensures(("GET", repository, tag, None, true), answer));
    let Some(record) = answer? else { return Ok(None); };
    let observation = inspect(&record);
    assert(inspect.ensures((&record,), observation));
    let (header, draft) = observation;
    header?;
    if draft == Some(false) { Ok(Some(record)) } else { Ok(None) }
}

/// Keep a missing JSON path distinct from an explicit null release.
pub(crate) struct ReleaseLookup {
    pub has_errors: bool,
    pub selected: Option<(bool, Option<u64>)>, // is_null, databaseId
}

pub(crate) open spec fn lookup_result(reply: Option<ReleaseLookup>)
    -> Result<Option<u64>, &'static str>
{
    match reply {
        None => Err("E_RELEASE_PUBLICATION: missing release lookup"),
        Some(row) if row.has_errors =>
            Err("E_RELEASE_PUBLICATION: GitHub reported errors looking up the release"),
        Some(row) => match row.selected {
            None => Err("E_RELEASE_PUBLICATION: incomplete release lookup"),
            Some((true, _)) => Ok(None),
            Some((false, id)) => if policy::positive_spec(id) { Ok(id) }
                else { Err("E_RELEASE_PUBLICATION: invalid release database ID") },
        },
    }
}

pub(crate) fn lookup_id(reply: Option<ReleaseLookup>) -> (out: Result<Option<u64>, &'static str>)
    ensures out == lookup_result(reply),
{
    let Some(row) = reply else { return Err("E_RELEASE_PUBLICATION: missing release lookup"); };
    if row.has_errors {
        return Err("E_RELEASE_PUBLICATION: GitHub reported errors looking up the release");
    }
    match row.selected {
        None => Err("E_RELEASE_PUBLICATION: incomplete release lookup"),
        Some((true, _)) => Ok(None),
        Some((false, id)) if policy::positive(id) => Ok(id),
        _ => Err("E_RELEASE_PUBLICATION: invalid release database ID"),
    }
}

/// A pending draft may be invisible to a public tag GET. Query the exact tag
/// once, then return only the REST record for the selected database ID.
pub(crate) fn pending_record<'a, C, T, Q, R>(
    session: C, parts: Option<(&'a str, &'a str)>, tag: &'a str, query: Q, read: R,
) -> (out: Result<Option<T>, String>)
    where Q: FnOnce(C, &'a str, &'a str, &'a str) -> Result<(C, Option<ReleaseLookup>), String>,
          R: FnOnce(C, u64) -> Result<(T, Option<u64>), String>,
    requires
        parts is Some ==> query.requires((session, parts.unwrap().0, parts.unwrap().1, tag)),
        forall|next:C, reply:Option<ReleaseLookup>, id:u64| parts is Some
            && #[trigger] query.ensures((session, parts.unwrap().0, parts.unwrap().1, tag), Ok((next, reply)))
            && lookup_result(reply) == Ok(Some(id)) ==> #[trigger] read.requires((next, id)),
    ensures match parts {
        None => out matches Err(e) && e@ == "E_RELEASE_PUBLICATION: invalid repository"@,
        Some((owner, repo)) =>
            (out matches Err(e) && query.ensures((session, owner, repo, tag), Err(e)))
            || exists|next:C, reply:Option<ReleaseLookup>|
                #[trigger] query.ensures((session, owner, repo, tag), Ok((next, reply)))
                && match lookup_result(reply) {
                    Err(reason) => out matches Err(e) && e@ == reason@,
                    Ok(None) => out == Ok(None),
                    Ok(Some(id)) => (out matches Err(e) && read.ensures((next, id), Err(e)))
                        || exists|record:T, actual:Option<u64>|
                            #[trigger] read.ensures((next, id), Ok((record, actual)))
                            && if actual == Some(id) { out == Ok(Some(record)) }
                                else { out matches Err(e) && e@ == "E_RELEASE_PUBLICATION: release ID differs from lookup"@ },
                },
    },
{
    let Some((owner, repo)) = parts else {
        return Err("E_RELEASE_PUBLICATION: invalid repository".to_string());
    };
    let answer = query(session, owner, repo, tag);
    assert(query.ensures((session, owner, repo, tag), answer));
    let (next, reply) = answer?;
    assert(query.ensures((session, owner, repo, tag), Ok((next, reply))));
    let id = match lookup_id(reply) {
        Err(reason) => return Err(reason.to_string()),
        Ok(None) => return Ok(None),
        Ok(Some(id)) => id,
    };
    let observed = read(next, id);
    assert(read.ensures((next, id), observed));
    let (record, actual) = observed?;
    assert(read.ensures((next, id), Ok((record, actual))));
    if actual != Some(id) {
        return Err("E_RELEASE_PUBLICATION: release ID differs from lookup".to_string());
    }
    Ok(Some(record))
}

/// Only stable publication requires a branch observation. A failed check
/// must stop before even the pending-tag lookup.
pub(crate) fn pending_release<C, B, T, V, L>(session: C, stable: bool, branch: V, lookup: L)
    -> (out: Result<T, String>)
    where V: FnOnce(C) -> Result<(C, B), String>,
          L: FnOnce(C, Option<B>) -> Result<T, String>,
    requires
        stable ==> branch.requires((session,)),
        !stable ==> lookup.requires((session, None)),
        forall|next:C, record:B| stable && branch.ensures((session,), Ok((next, record)))
            ==> #[trigger] lookup.requires((next, Some(record))),
    ensures
        !stable ==> lookup.ensures((session, None), out),
        stable ==> (out matches Err(e) && branch.ensures((session,), Err(e)))
            || exists|next:C, record:B| #[trigger] branch.ensures((session,), Ok((next, record)))
                && lookup.ensures((next, Some(record)), out),
{
    if !stable { return lookup(session, None); }
    let observed = branch(session);
    assert(branch.ensures((session,), observed));
    let (next, record) = observed?;
    assert(branch.ensures((session,), Ok((next, record))));
    lookup(next, Some(record))
}

/// Public records bypass all draft writes. Only an absent record permits
/// creation, with draft=true and make_latest=false, after checking the tag.
pub(crate) fn select_draft<C, T, V, P>(session: C, existing: Option<(T, bool)>,
    preview: bool, verify: V, create: P) -> (out: Result<T, String>)
    where V: FnOnce(C, bool) -> Result<C, String>,
          P: FnOnce(C, bool, bool, &'static str) -> Result<T, String>,
    requires
        (existing is None || existing->Some_0.1) ==> verify.requires((session, true)),
        forall|c:C| existing is None && verify.ensures((session, true), Ok(c))
            ==> #[trigger] create.requires((c, true, preview, "false")),
    ensures match existing {
        Some((record, false)) => out == Ok(record),
        _ => (out matches Err(e) && verify.ensures((session, true), Err(e)))
            || exists|next:C| #[trigger] verify.ensures((session, true), Ok(next)) &&
                match existing {
                    Some((record, _)) => out == Ok(record),
                    None => create.ensures((next, true, preview, "false"), out),
                },
    },
{
    if let Some((record, false)) = existing { return Ok(record); }
    let checked = verify(session, true);
    assert(verify.ensures((session, true), checked));
    let next = checked?;
    assert(verify.ensures((session, true), Ok(next)));
    match existing {
        Some((record, _)) => Ok(record),
        None => create(next, true, preview, "false"),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn uploaded_prefix<'a, C, U>(first: C, names: &'a [String], upload: U,
    path: Seq<C>, count: nat, last: C) -> bool
    where U: Fn(C, &'a String) -> Result<(C, i32), String>,
{
    count <= names.len() && path.len() == count + 1 && path[0] == first
        && path[count as int] == last && forall|j: int| 0 <= j < count ==>
            #[trigger] upload.ensures((path[j], &names[j]), Ok((path[j+1], 0i32)))
}

/// Preserve the command session and the first failure. Even a successful
/// prefix cannot authorize publication of an unattempted suffix.
pub(crate) fn upload_missing<'a, C, U, E>(initial: C, names: &'a [String], upload: U, failed: E)
    -> (out: Result<C, String>)
    where U: Fn(C, &'a String) -> Result<(C, i32), String>,
          E: FnOnce(&'a String, i32) -> String,
    requires
        forall|c: C, i: int| 0 <= i < names.len() ==> upload.requires((c, &names[i])),
        forall|i: int, code: i32| 0 <= i < names.len() && code != 0
            ==> failed.requires((&names[i], code)),
    ensures
        out is Ok ==> exists|path: Seq<C>|
            #[trigger] uploaded_prefix(initial, names, upload, path, names@.len(), out->Ok_0),
        out is Err ==> exists|path: Seq<C>, i: nat, prev: C| i < names.len()
            && #[trigger] uploaded_prefix(initial, names, upload, path, i, prev)
            && (upload.ensures((prev, &names[i as int]), Err(out->Err_0))
                || exists|next: C, code: i32| code != 0
                    && #[trigger] upload.ensures((prev, &names[i as int]), Ok((next, code)))
                    && failed.ensures((&names[i as int], code), out->Err_0)),
{
    let mut session = initial;
    let mut i = 0usize;
    let ghost mut path = seq![initial];
    while i < names.len()
        invariant
            i <= names.len(), uploaded_prefix(initial, names, upload, path, i as nat, session),
            forall|c: C, j: int| 0 <= j < names.len() ==> upload.requires((c, &names[j])),
            forall|j: int, code: i32| 0 <= j < names.len() && code != 0
                ==> failed.requires((&names[j], code)),
        decreases names.len() - i,
    {
        let ghost prev = session;
        let observed = upload(session, &names[i]);
        assert(upload.ensures((prev, &names[i as int]), observed));
        let (next, code) = match observed {
            Err(e) => {
                assert(upload.ensures((prev, &names[i as int]), Err(e)));
                return Err(e);
            },
            Ok(pair) => pair,
        };
        assert(upload.ensures((prev, &names[i as int]), Ok((next, code))));
        if code != 0 {
            let reason = failed(&names[i], code);
            assert(failed.ensures((&names[i as int], code), reason));
            return Err(reason);
        }
        proof {
            let more = path.push(next);
            assert forall|j:int| 0 <= j <= i implies
                #[trigger] upload.ensures((more[j], &names[j]), Ok((more[j+1], 0i32))) by {
                if j < i {
                    assert(upload.ensures((path[j], &names[j]), Ok((path[j+1], 0i32))));
                }
            }
            path = more;
        }
        session = next;
        i += 1;
    }
    let result: Result<C, String> = Ok(session);
    assert(uploaded_prefix(initial, names, upload, path, names@.len(), result->Ok_0));
    assert(exists|p: Seq<C>| #[trigger] uploaded_prefix(initial, names, upload, p, names@.len(), result->Ok_0));
    result
}

pub(crate) open spec fn latest_flag(stable: bool) -> &'static str {
    if stable { "true" } else { "false" }
}

/// Both the fresh inventory and the PATCH must address the original ID.
/// A tag may still be absent before publication, but must not have moved.
pub(crate) fn finish_draft<C, T, R, V, P>(uploaded: Result<C, String>, id: u64,
    stable: bool, inventory: R, verify: V, patch: P) -> (out: Result<T, String>)
    where R: FnOnce(C, u64) -> Result<(C, usize), String>,
          V: FnOnce(C, bool) -> Result<C, String>,
          P: FnOnce(C, u64, bool, &'static str) -> Result<T, String>,
    requires
        uploaded is Ok ==> inventory.requires((uploaded->Ok_0, id)),
        forall|c:C| uploaded is Ok && inventory.ensures((uploaded->Ok_0, id), Ok((c,0usize)))
            ==> #[trigger] verify.requires((c, true)),
        forall|c:C| uploaded is Ok && (exists|before:C|
            inventory.ensures((uploaded->Ok_0, id), Ok((before,0usize)))
            && verify.ensures((before,true), Ok(c)))
            ==> #[trigger] patch.requires((c,id,false,latest_flag(stable))),
    ensures match uploaded {
        Err(e) => out == Err(e),
        Ok(first) => (out matches Err(e) && inventory.ensures((first,id), Err(e))) ||
            exists|c:C, n:usize| #[trigger] inventory.ensures((first,id), Ok((c,n))) &&
                if n > 0 { out is Err && out->Err_0@ == "E_RELEASE_PUBLICATION: draft upload incomplete"@ }
                else { (out matches Err(e) && verify.ensures((c,true), Err(e))) ||
                    exists|after:C| #[trigger] verify.ensures((c,true), Ok(after)) &&
                        patch.ensures((after,id,false,latest_flag(stable)), out) },
    },
{
    let first = uploaded?;
    let rows = inventory(first, id);
    assert(inventory.ensures((first,id), rows));
    let (session, remaining) = rows?;
    assert(inventory.ensures((first,id), Ok((session,remaining))));
    if remaining != 0 { return Err("E_RELEASE_PUBLICATION: draft upload incomplete".to_string()); }
    let checked = verify(session, true);
    assert(verify.ensures((session,true), checked));
    let ready = checked?;
    assert(verify.ensures((session,true), Ok(ready)));
    assert(exists|before:C| inventory.ensures((first, id), Ok((before,0usize)))
        && verify.ensures((before,true), Ok(ready)));
    assert(patch.requires((ready,id,false,latest_flag(stable))));
    let latest = if stable { "true" } else { "false" };
    let result = patch(ready, id, false, latest);
    assert(patch.ensures((ready,id,false,latest), result));
    result
}

/// Neither a PATCH reply nor reuse alone establishes a complete public release.
pub(crate) fn confirm_public<C, R, V>(session: C, id: u64, seen: u64,
    reply: Option<bool>, observed: Option<bool>, inventory: R, verify: V)
    -> (out: Result<(), String>)
    where R: FnOnce(C, u64) -> Result<(C, usize), String>,
          V: FnOnce(C, bool) -> Result<(), String>,
    requires
        id == seen && reply == Some(false) && observed == Some(false)
            ==> inventory.requires((session,id)),
        forall|c:C| id == seen && reply == Some(false) && observed == Some(false)
            && inventory.ensures((session,id), Ok((c,0usize))) ==> #[trigger] verify.requires((c,false)),
    ensures
        if id == seen && reply == Some(false) && observed == Some(false) {
            (out matches Err(e) && inventory.ensures((session,id), Err(e))) ||
            exists|c:C, n:usize| #[trigger] inventory.ensures((session,id), Ok((c,n))) &&
                if n == 0 { verify.ensures((c,false), out) }
                else { out is Err && out->Err_0@ == "E_RELEASE_PUBLICATION: public release verification failed"@ }
        } else { out is Err && out->Err_0@ == "E_RELEASE_PUBLICATION: public release verification failed"@ },
{
    if public_readback(id, seen, reply, observed) {
        let rows = inventory(session, id);
        assert(inventory.ensures((session,id), rows));
        let (after, missing) = rows?;
        assert(inventory.ensures((session,id), Ok((after,missing))));
        if missing == 0 { return verify(after, false); }
    }
    Err("E_RELEASE_PUBLICATION: public release verification failed".to_string())
}

/// The write callback requires a validated draft. Reusing public data never calls it.
pub fn publish_validated<E, F>(draft: bool, complete: bool, valid: bool, unchanged: bool,
    rejected: E, write: F) -> (out: Result<bool, E>)
    where F: FnOnce() -> Result<bool, E>,
    requires draft && complete && valid && unchanged ==> write.requires(()),
    ensures
        !complete || !valid || !unchanged ==> out == Err(rejected),
        !draft && complete && valid && unchanged ==> out == Ok(false),
        draft && complete && valid && unchanged ==> write.ensures((), out),
        out.is_ok() ==> complete && valid && unchanged,
        out == Ok(true) ==> draft,
{
    match asset_visibility_action(draft, complete, valid, unchanged) {
        1 => write(),
        2 => Ok(false),
        _ => Err(rejected),
    }
}

/// Only a direct reply can enter the ownership check. Rediscovery
/// permits use of the record but never confirms who created it.
pub(crate) fn asset_creation<T, E, R>(created: Result<Option<T>, E>, absent: E, lookup: R)
    -> (out: Result<(T, bool), E>)
    where R: FnOnce() -> Result<Option<T>, E>,
    requires !(created matches Ok(Some(_))) ==> lookup.requires(()),
    ensures match created {
        Ok(Some(record)) => out == Ok((record, true)),
        _ => match out {
            Ok((found, direct)) => !direct && lookup.ensures((), Ok(Some(found))),
            Err(e) => lookup.ensures((), Err(e)) || (lookup.ensures((), Ok(None)) &&
                e == match created { Err(original) => original, _ => absent }),
        },
    },
{
    let failed = match created {
        Ok(Some(record)) => return Ok((record, true)),
        Err(e) => e,
        Ok(None) => absent,
    };
    match lookup() {
        Ok(Some(found)) => Ok((found, false)),
        Ok(None) => Err(failed),
        Err(e) => Err(e),
    }
}

/// Resolve a single PATCH without issuing another write. Observing a
/// completed release after an ambiguous response grants reuse only.
pub(crate) fn asset_patch<E, R>(id: u64, reply: Result<Option<(u64, bool)>, E>, rejected: E, read: R)
    -> (out: Result<bool, E>)
    where R: FnOnce(u64) -> Option<(u64, bool)>,
    requires reply != Ok(Some((id, false))) ==> read.requires((id,)),
    ensures
        if reply == Ok(Some((id, false))) { out == Ok(true) }
        else { exists|found: Option<(u64, bool)>| #[trigger] read.ensures((id,), found)
            && if found == Some((id, false)) { out == Ok(false) }
               else { out == Err(match reply { Err(e) => e, _ => rejected }) }
        },
{
    let failed = match reply {
        Ok(Some((seen, false))) if seen == id => return Ok(true),
        Err(e) => e,
        _ => rejected,
    };
    let found = read(id);
    assert(read.ensures((id,), found));
    if matches!(found, Some((seen, false)) if seen == id) { return Ok(false); }
    Err(failed)
}

/// Validate the public record by tag before reading its inventory by ID.
/// Only a confirmed write needs the additional source ref check.
pub(crate) fn final_assets<C, E, R, V>(session: C, id: u64, record: (u64, bool),
    published: bool, rejected: E, inventory: R, verify: V) -> (out: Result<(), E>)
    where R: FnOnce(C, u64) -> Result<(C, bool), E>,
          V: FnOnce(C, bool) -> Result<(), E>,
    requires
        record == (id, false) ==> inventory.requires((session, id)),
        forall|c: C| published && record == (id, false)
            && inventory.ensures((session, id), Ok((c, true))) ==> #[trigger] verify.requires((c, false)),
    ensures
        if record != (id, false) { out == Err(rejected) }
        else {
            (out matches Err(e) && inventory.ensures((session, id), Err(e))) ||
            exists|c: C, same: bool| #[trigger] inventory.ensures((session, id), Ok((c, same))) &&
                if !same { out == Err(rejected) }
                else if published { verify.ensures((c, false), out) }
                else { out == Ok(()) }
        },
{
    let matches = record.0 == id && !record.1;
    if !matches { return Err(rejected); }
    let fresh = inventory(session, id);
    assert(inventory.ensures((session, id), fresh));
    let (next, same) = fresh?;
    assert(inventory.ensures((session, id), Ok((next, same))));
    if !release_confirmed(matches, same) { return Err(rejected); }
    if published { verify(next, false) } else { Ok(()) }
}

/// A create response identifies an owned draft only when it confirms the requested identity.
pub fn confirmed_draft_id(id: Option<u64>, draft: Option<bool>, same_tag: bool, same_target: bool) -> (owned: Option<u64>)
    ensures owned == (if draft == Some(true) && same_tag && same_target && id is Some && id.unwrap() > 0 { id } else { None }),
{
    match id {
        Some(value) if value > 0 && draft == Some(true) && same_tag && same_target => Some(value),
        _ => None,
    }
}

pub fn matches_cleanup_release(wanted: u64, observed: Option<u64>, same_tag: bool, same_target: bool) -> (owned: bool)
    ensures owned == (wanted > 0 && observed == Some(wanted) && same_tag && same_target),
{
    wanted > 0 && observed == Some(wanted) && same_tag && same_target
}

spec fn cleanup_name(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && bytes != seq![46u8] && bytes != seq![46u8,46]
        && forall|i: int| 0 <= i < bytes.len() ==> policy::name_byte(#[trigger] bytes[i])
}

fn valid_cleanup_request(prefix: &str, repository: Option<(&str,&str)>, oid: &str)
    -> (ok: bool)
    ensures ok == (cleanup_name(prefix.spec_bytes()) && policy::release_oid(oid.spec_bytes())
        && repository is Some && cleanup_name(repository.unwrap().0.spec_bytes())
        && cleanup_name(repository.unwrap().1.spec_bytes())),
{
    let Some((owner, repo)) = repository else { return false; };
    policy::name(prefix.as_bytes()) && policy::name(owner.as_bytes())
        && policy::name(repo.as_bytes()) && policy::valid_release_oid(oid.as_bytes())
}

/// A nonzero exit can still have removed the object. Observe it with the
/// same command session and identifier. Return the first failed operation.
fn delete_then_read<'a, C, D, R>(commands: C, resource: &'a str, delete: D, read: R)
    -> (out: Result<(i32, bool), String>)
    where D: FnOnce(C, &'a str) -> Result<(C, i32), String>,
          R: FnOnce(C, &'a str) -> Result<bool, String>,
    requires delete.requires((commands,resource)), forall|c:C| read.requires((c,resource)),
    ensures
        (out matches Err(e) && delete.ensures((commands,resource), Err(e))) ||
        exists|after: C, code: i32| #[trigger] delete.ensures((commands,resource), Ok((after,code)))
            && match out {
                Err(e) => read.ensures((after,resource), Err(e)),
                Ok((exit, present)) => exit == code && read.ensures((after,resource), Ok(present)),
            },
{
    let response = delete(commands, resource);
    assert(delete.ensures((commands,resource), response));
    let (after, code) = response?;
    let remaining = read(after, resource);
    assert(read.ensures((after,resource), remaining));
    Ok((code, remaining?))
}

/// A replacement under the same tag prevents even the lookup by release ID.
pub fn cleanup_candidate(id: u64, pending: Option<(u64, bool)>) -> (inspect: bool)
    ensures inspect == (id > 0 && (pending.is_none() || pending == Some((id, true)))),
{
    id > 0 && match pending {
        None => true,
        Some((seen, target)) => seen == id && target,
    }
}

pub enum Removal { Preserve, Gone, StillOwned(i32) }

/// None means the release is already absent. A different owner stops tag cleanup.
/// The callback returns the command status and the subsequent presence observation.
pub fn remove_release<E, F>(id: u64, record: Option<(Option<u64>, bool, bool)>, remove: F)
    -> (result: Result<Removal, E>)
    where F: FnOnce() -> Result<(i32, bool), E>,
    requires id > 0 && record == Some((Some(id), true, true)) ==> remove.requires(()),
    ensures
        record.is_none() ==> result == Ok(Removal::Gone),
        record.is_some() && !(id > 0 && record == Some((Some(id), true, true)))
            ==> result == Ok(Removal::Preserve),
        id > 0 && record == Some((Some(id), true, true)) ==> match result {
            Ok(Removal::Gone) => exists|code: i32| remove.ensures((), Ok((code, false))),
            Ok(Removal::StillOwned(code)) => remove.ensures((), Ok((code, true))),
            Ok(Removal::Preserve) => false,
            Err(err) => remove.ensures((), Err(err)),
        },
{
    match record {
        None => Ok(Removal::Gone),
        Some((observed, tag, target)) => {
            if !matches_cleanup_release(id, observed, tag, target) {
                return Ok(Removal::Preserve);
            }
            match remove() {
                Err(err) => Err(err),
                Ok((code, true)) => Ok(Removal::StillOwned(code)),
                Ok((code, false)) => {
                    assert(remove.ensures((), Ok((code, false))));
                    Ok(Removal::Gone)
                },
            }
        },
    }
}

/// A tag can only be considered once the original release is gone.
pub fn tag_after_release<'a>(release: Removal, reference: Option<&'a str>)
    -> (next: Result<Option<&'a str>, i32>)
    ensures next == match release {
        Removal::Preserve => Ok(None),
        Removal::StillOwned(code) => Err(code),
        Removal::Gone => Ok(reference),
    },
{
    match release {
        Removal::Preserve => Ok(None),
        Removal::StillOwned(code) => Err(code),
        Removal::Gone => Ok(reference),
    }
}

/// A new release can claim the tag between the delete and the ref lookup.
pub fn inspect_tag<E, F>(replacement: bool, lookup: F) -> (inspect: Result<bool, E>)
    where F: FnOnce() -> Result<bool, E>,
    requires !replacement ==> lookup.requires(()),
    ensures
        replacement ==> inspect == Ok(false),
        !replacement ==> lookup.ensures((), inspect),
        inspect == Ok(true) ==> !replacement,
{
    if replacement { Ok(false) } else { lookup() }
}

/// A leased delete is authorized by the tag object, including the original
/// release-specific message. Missing or wrongly typed fields cannot match.
pub fn remove_tag<E, F>(fields: &[Option<&str>; 5], oid: &str, tag: &str, commit: &str,
    message: &str, remove: F) -> (result: Result<Removal, E>)
    where F: FnOnce() -> Result<(i32, bool), E>,
    requires
        policy::text_pair((fields@[0], oid)) && policy::text_pair((fields@[1], tag))
        && policy::text_pair((fields@[2], "commit")) && policy::text_pair((fields@[3], commit))
        && policy::text_pair((fields@[4], message)) ==> remove.requires(()),
    ensures
        (result == Ok(Removal::Preserve)) == !(policy::text_pair((fields@[0], oid))
            && policy::text_pair((fields@[1], tag)) && policy::text_pair((fields@[2], "commit"))
            && policy::text_pair((fields@[3], commit)) && policy::text_pair((fields@[4], message))),
        result == Ok(Removal::Gone) ==> exists|code: i32| remove.ensures((), Ok((code, false))),
        match result {
            Ok(Removal::StillOwned(code)) => remove.ensures((), Ok((code, true))),
            Err(err) => remove.ensures((), Err(err)),
            _ => true,
        },
{
    if !policy::text_fields(&[(fields[0], oid), (fields[1], tag), (fields[2], "commit"),
        (fields[3], commit), (fields[4], message)]) {
        return Ok(Removal::Preserve);
    }
    match remove() {
        Err(err) => Err(err),
        Ok((code, true)) => Ok(Removal::StillOwned(code)),
        Ok((code, false)) => {
            assert(remove.ensures((), Ok((code, false))));
            Ok(Removal::Gone)
        },
    }
}

pub fn public_page_id(id: Option<u64>, draft: Option<bool>, observed_tag: Option<&str>, tag: &str) -> (selected: Option<u64>)
    ensures selected == match (id, observed_tag) {
        (Some(id), Some(observed)) if id > 0 && draft == Some(false) && observed@ == tag@ => Some(id),
        _ => None,
    },
{
    match (id, observed_tag) {
        (Some(id), Some(observed)) if id > 0 && draft == Some(false) && same_text(observed, tag) => Some(id),
        _ => None,
    }
}

/// Only preparation runs without a publication target. Keep the first error
/// from the workflow environment, even when an unknown step was supplied.
fn dispatch_qualification<C,P,T,L,R>(step:&str, context:C, prepare:P, target:T, cleanup:L, readback:R)
    -> (out:Result<i32,String>)
    where P:FnOnce(C)->Result<i32,String>, T:FnOnce()->Result<String,String>,
          L:FnOnce(C,String)->Result<i32,String>, R:FnOnce(C,String)->Result<i32,String>,
    requires
        prepare.requires((context,)), target.requires(()),
        forall|oid:String| cleanup.requires((context,oid)),
        forall|oid:String| readback.requires((context,oid)),
    ensures if step@ == "prepare"@ { prepare.ensures((context,),out) }
        else {
            (out matches Err(e) && target.ensures((),Err(e))) ||
            exists|oid:String| #[trigger] target.ensures((),Ok(oid)) &&
                if step@ == "cleanup"@ { cleanup.ensures((context,oid),out) }
                else if step@ == "readback"@ { readback.ensures((context,oid),out) }
                else { out matches Err(e) && e@ == "E_RELEASE_PUBLICATION: unknown qualification step"@ }
        },
{
    if same_text(step,"prepare") { return prepare(context); }
    let observed = target();
    assert(target.ensures((),observed));
    let oid = observed?;
    if same_text(step,"cleanup") { cleanup(context,oid) }
    else if same_text(step,"readback") { readback(context,oid) }
    else { Err("E_RELEASE_PUBLICATION: unknown qualification step".to_string()) }
}

/// Save command output even on a nonzero exit. A failed write has priority.
fn after_qualification_output<F>(saved:Result<(),String>, exit:i32, next:F)
    -> (out:Result<i32,String>)
    where F:FnOnce()->Result<i32,String>,
    requires saved is Ok && exit == 0 ==> next.requires(()),
    ensures match saved {
        Err(e) => out == Err(e),
        Ok(()) => if exit != 0 { out == Ok(exit) } else { next.ensures((),out) },
    },
{
    saved?;
    if exit != 0 { Ok(exit) } else { next() }
}

/// Neither the executable bit nor the workflow tag may be set on a mismatch.
fn activate_qualification<F>(identity:Result<(String,u64),String>, pin:&str, activate:F)
    -> (out:Result<i32,String>)
    where F:FnOnce()->Result<(),String>,
    requires activate.requires(()),
    ensures match identity {
        Err(e) => out == Err(e),
        Ok((actual,_)) => if actual@ != pin@ {
            out matches Err(e) && e@ == "E_RELEASE_PUBLICATION: downloaded qualification binary differs from SHA256"@
        } else {
            (out == Ok(0) && activate.ensures((),Ok(()))) ||
            (out matches Err(e) && activate.ensures((),Err(e)))
        },
    },
{
    let (digest, _) = identity?;
    if !same_text(digest.as_str(),pin) {
        return Err("E_RELEASE_PUBLICATION: downloaded qualification binary differs from SHA256".to_string());
    }
    let activated = activate();
    assert(activate.ensures((),activated));
    activated?;
    Ok(0)
}

fn qualification_owner(owned:&Ownership, tag:&str) -> (ok:bool)
    ensures ok == (owned.tag@ == tag@ && owned.ref_oid.is_some()),
{
    same_text(owned.tag.as_str(),tag) && owned.ref_oid.is_some()
}

/// Qualification reads the public release created by this workflow attempt.
pub fn qualification_release(owned: u64, actual: Option<u64>, draft: Option<bool>, observed_tag: Option<&str>, tag: &str) -> (valid: bool)
    ensures valid == (owned > 0 && actual == Some(owned) && draft == Some(false)
        && policy::text_pair((observed_tag, tag))),
{
    public_page_id(actual, draft, observed_tag, tag) == Some(owned)
}

pub enum PageChange { Current, Rename, Prepend }

pub fn public_page_change(name: Option<&str>, title: &str, has_intro_line: bool) -> (change: PageChange)
    ensures
        (change is Prepend) == !has_intro_line,
        (change is Current) == (has_intro_line && policy::text_pair((name, title))),
        (change is Rename) == (has_intro_line && !policy::text_pair((name, title))),
{
    if !has_intro_line {
        PageChange::Prepend
    } else if policy::text_fields(&[(name, title)]) {
        PageChange::Current
    } else {
        PageChange::Rename
    }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::identity::{Channel, Identity};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub repository: String,
    pub workflow_id: u64,
    pub workflow_path: String,
    pub branch: String,
    pub stable_branch: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Asset {
    pub path: String,
    pub sha256: String,
    pub size: u64,
}

#[cfg(not(verus_keep_ghost))]
pub struct Reply {
    pub exit: i32,
    pub stdout: Vec<u8>,
}

/// 生产实现保留 argv、原流及退出；测试只在这个执行边界模拟 gh。
#[cfg(not(verus_keep_ghost))]
pub trait Commands {
    fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String>;
    fn body(&mut self, value: &Value) -> Result<String, String>;
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 749ed3c8a3bccf711d99b6d970ea57d24454a47744703402786a26d131e22928 Format a publication error for the CLI.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_PUBLICATION: {message}")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eb3d04de0ca9cdcc1fd42dd0240e97d292edfbd7811b070af95702a432b561e4 Decode an asset name using the verified filename grammar.
fn name(s: &str) -> bool {
    policy::name(s.as_bytes())
}

#[cfg(not(verus_keep_ghost))]
impl Config {
    // verus-boundary b036aa92529407e7340009f6c3186fa6c6e7c11b9b97a1adfbe996d08b196da9 Decode repository, asset and workflow names through the verified name grammar.
    pub fn validate(&self) -> Result<(), String> {
        declared_path(
            self.repository.split_once('/'),
            self.workflow_id,
            self.workflow_path.starts_with(".github/workflows/")
                && self.workflow_path.ends_with(".yml"),
            &self.branch,
            &self.stable_branch,
            &self.workflow_path,
            || error("invalid repository or landing workflow declaration"),
            crate::files::relative_path,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0a32451c0b1273af3783ee2d8a8ce39c6bc0f13ea61242e65ec558abf434bdbb Execute a GitHub API request and decode the original response.
pub(crate) fn api(
    commands: &mut impl Commands,
    method: &str,
    endpoint: String,
    body: Option<Value>,
    absent: bool,
) -> Result<Option<Value>, String> {
    let prepared = prepare_request_body(body.as_ref(), |value| commands.body(value))?;
    api_with_body_path(commands, method, endpoint, prepared, absent)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 05e2d46e848443609e9b15b45bfd4c88d0edf9d2b415ab4801c0a3f775189bd1 Execute a GitHub API request and decode the original response.
fn api_with_body_path(
    commands: &mut impl Commands,
    method: &str,
    endpoint: String,
    body: Option<String>,
    absent: bool,
) -> Result<Option<Value>, String> {
    let reply = api_request(commands, method, &endpoint, body)?;
    let value: Value = crate::codec::json(&reply.stdout)?;
    match policy::api_outcome(
        reply.exit,
        value["status"].as_str(),
        value["message"].as_str(),
        absent,
    ) {
        0 => return Ok(Some(value)),
        1 => return Ok(None),
        _ => {}
    }
    Err(error(format!(
        "original GitHub API exited {}: {}",
        reply.exit, endpoint
    )))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b60a45ef1e303f07ee4df97cf8ac70e9287143aa25c1f0e87e400296930dcb47 Execute a GitHub API request and decode the original response.
fn api_request(
    commands: &mut impl Commands,
    method: &str,
    endpoint: &str,
    body: Option<String>,
) -> Result<Reply, String> {
    let mut args = vec![
        "api".into(),
        "--method".into(),
        method.into(),
        endpoint.into(),
    ];
    if let Some(path) = body {
        args.extend(["--input".into(), path]);
    }
    commands.execute("gh", &args)
}

/// 显式原件读取复用发布者的原退出／JSON 判法，不允许写入或接受缺失。
#[cfg(not(verus_keep_ghost))]
// verus-boundary d73108956505199e5123d90435f2261528ac11d7fe92e13b35bc675503a555dd Execute a GitHub API request and decode the original response.
pub(crate) fn read_api(commands: &mut impl Commands, endpoint: String) -> Result<Value, String> {
    api(commands, "GET", endpoint, None, false)?.ok_or_else(|| error("missing original API result"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2a0d58f45081490e449ea64a7933af6fee6d924bd58c1f0aaaebf99d55acbc66 Format the tag endpoint, call GitHub and project the checked header and draft flag into previous_record.
pub(crate) fn existing_preview(
    commands: &mut impl Commands,
    config: &Config,
    identity: &Identity,
) -> Result<Option<Value>, String> {
    previous_record(
        &config.repository,
        &identity.version,
        |method, repo, tag, body, absent| {
            api(
                commands,
                method,
                format!("repos/{repo}/releases/tags/{tag}"),
                body,
                absent,
            )
        },
        |value| match release_header(value, identity) {
            Ok((id, draft)) => (Ok(id), Some(draft)),
            Err(reason) => (Err(reason), None),
        },
    )
}

/// 安装消费者沿用发布 API 的缺失判法，只接受当前仓库、版本的两个 GET 查询。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b7326a84284004f3422c16a92923f13a896cd7873d27597c0f5c248d8972967 Read original command metadata and decode the HTTP response for api_outcome.
pub(crate) fn original_absence(
    process: &Value,
    stdout: &[u8],
    repository: &str,
    identity: &Identity,
) -> bool {
    if process["exit_code"] != 1 || identity.channel == Channel::Build || process["tool"] != "gh" {
        return false;
    }
    let Some(argv) = process["argv"].as_array() else {
        return false;
    };
    if argv.len() != 5 || argv[1] != "api" || argv[2] != "--method" || argv[3] != "GET" {
        return false;
    }
    let Some(executable) = argv[0].as_str() else {
        return false;
    };
    if !std::path::Path::new(executable).is_absolute()
        || process["observation"]["executable"] != executable
    {
        return false;
    }
    let endpoints = [
        format!("repos/{repository}/releases/tags/{}", identity.version),
        format!("repos/{repository}/git/ref/tags/{}", identity.version),
    ];
    if !endpoints
        .iter()
        .any(|endpoint| argv[4] == endpoint.as_str())
    {
        return false;
    }
    let Ok(value) = crate::codec::json(stdout) else {
        return false;
    };
    policy::api_outcome(1, value["status"].as_str(), value["message"].as_str(), true) == 1
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f6ef0ab09fb230f5dc15586ab7f5c27293461c9406dcc8e381caad781b2a91fc Fetch the GitHub check, run or branch and expose the recorded workflow fields.
pub fn verify_ci(
    config: &Config,
    identity: &Identity,
    commands: &mut impl Commands,
) -> Result<Value, String> {
    configured_ci(
        config.validate().map(|()| commands),
        identity
            .verified_ci
            .as_ref()
            .map(|ci| (ci.run_id, ci.attempt)),
        error("publication needs original CI identity"),
        |commands, id, attempt| {
            api(
                commands,
                "GET",
                format!(
                    "repos/{}/actions/runs/{id}/attempts/{attempt}",
                    config.repository
                ),
                None,
                false,
            )?
            .ok_or_else(|| "missing CI run".to_owned())
        },
        |run, id, attempt| verify_landing_run(config, run, &identity.source_commit, id, attempt),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 95f41151cdf4cb68c0f13688605b65c9f30b0c9f2aa9a825a37eeb2d880e555c Fetch the GitHub check, run or branch and expose the recorded workflow fields.
pub(crate) fn verify_landing_run(
    config: &Config,
    run: &Value,
    commit: &str,
    run_id: u64,
    attempt: u64,
) -> Result<(), String> {
    if !policy::number_fields(&[
        (run["id"].as_u64(), run_id),
        (run["run_attempt"].as_u64(), attempt),
        (run["workflow_id"].as_u64(), config.workflow_id),
    ]) || !policy::text_fields(&[
        (run["path"].as_str(), &config.workflow_path),
        (run["event"].as_str(), "push"),
        (run["head_branch"].as_str(), &config.branch),
        (run["head_sha"].as_str(), commit),
        (run["status"].as_str(), "completed"),
        (run["conclusion"].as_str(), "success"),
        (run["repository"]["full_name"].as_str(), &config.repository),
    ]) {
        return Err(error(
            "original landing CI does not qualify this fixed source",
        ));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b03730c906caabc1a0cf677b0fc2d7955a1e3c21288d1a76ed10075e7ee3a7d4 Fetch the GitHub check, run or branch and expose the recorded workflow fields.
fn verify_stable_branch(
    config: &Config,
    identity: &Identity,
    commands: &mut impl Commands,
) -> Result<Value, String> {
    let reference = api(
        commands,
        "GET",
        format!(
            "repos/{}/git/ref/heads/{}",
            config.repository, config.stable_branch
        ),
        None,
        false,
    )?
    .ok_or_else(|| error("missing stable branch"))?;
    if !policy::text_fields(&[
        (
            reference["ref"].as_str(),
            &format!("refs/heads/{}", config.stable_branch),
        ),
        (reference["object"]["type"].as_str(), "commit"),
        (reference["object"]["sha"].as_str(), &identity.source_commit),
    ]) {
        return Err(error("stable branch does not point at this fixed source"));
    }
    Ok(reference)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f3e390bf050dd347e85791599e31fdbf995f8ea92d80aecb7bac7760c6c967b Project typed fields from the same GitHub release response.
fn observe_release_header(release: &Value) -> ReleaseHeader<'_> {
    ReleaseHeader {
        tag: release["tag_name"].as_str(),
        target: release["target_commitish"].as_str(),
        prerelease: release["prerelease"].as_bool(),
        draft: release["draft"].as_bool(),
        id: release["id"].as_u64(),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9ff9d95b6974903a694547018552b9e203372df50323d8b591008d7c22e9b8be Project GitHub release fields and the requested identity into release_header_id.
fn release_header(release: &Value, identity: &Identity) -> Result<(u64, bool), String> {
    release_header_id(
        observe_release_header(release),
        &identity.version,
        &identity.source_commit,
        &identity.channel,
    )
    .map_err(error)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8677da3694f99f2b56e61b0a77fa02d86adb95c9acedc093d48edc7b879a73c3 Project optional GitHub asset fields into ObservedAsset.
pub(crate) fn observed_asset(asset: &Value) -> policy::ObservedAsset<'_> {
    (
        asset["name"].as_str(),
        asset["state"].as_str(),
        asset["digest"]
            .as_str()
            .filter(|s| digest_prefix(s.as_bytes()))
            .map(|s| &s[7..]),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e05bf3462c8cf65389315d6d43568b8ff25a4c95daa3772e085d488d681efc8b Read published metadata and asset fields for release_assets.
pub fn verify_release_readback(
    args: &[String],
    input: impl std::io::Read,
) -> Result<String, String> {
    let [name, pin, path] = args else {
        return Err(error("expected verify-release-readback NAME SHA256 PATH"));
    };
    if name.is_empty() || !policy::valid_digest(pin) {
        return Err(error("invalid expected asset identity"));
    }
    let asset: Value = serde_json::from_reader(input).map_err(error)?;
    let file = std::fs::File::open(path).map_err(error)?;
    let (sha256, size) = crate::files::copy_hashed(file, std::io::sink())?;
    if !policy::matches_asset_readback(
        name,
        pin,
        &sha256,
        size,
        observed_asset(&asset),
        asset["size"].as_u64(),
    ) {
        return Err(error(
            "Release asset readback differs from its pinned identity",
        ));
    }
    Ok(sha256)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bb2fab34d567ec91c05ef13fc4b1722b9c49b9d79f306a78b25d88e396dce9cb Deserialize expected and remote assets for consume_assets.
pub fn match_release_assets(input: impl std::io::Read) -> Result<Vec<String>, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Pin {
        name: String,
        size: u64,
        sha256: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Inventory {
        expected: Vec<Pin>,
        assets: Vec<Value>,
    }

    let inventory: Inventory = serde_json::from_reader(input).map_err(error)?;
    let mut assets = BTreeMap::new();
    for asset in &inventory.assets {
        let name = asset["name"]
            .as_str()
            .filter(|name| !name.is_empty())
            .ok_or_else(|| error("missing remote asset name"))?;
        if assets.insert(name, asset).is_some() {
            return Err(error(format!("duplicate remote asset: {name}")));
        }
    }
    let mut pins = BTreeMap::new();
    for pin in &inventory.expected {
        if pin.name.is_empty() || !policy::valid_digest(&pin.sha256) {
            return Err(error("invalid expected asset identity"));
        }
        if pins.insert(&pin.name, pin).is_some() {
            return Err(error(format!("duplicate expected asset: {}", pin.name)));
        }
    }
    Ok(pins
        .into_iter()
        .filter_map(|(name, pin)| {
            let asset = assets.get(name.as_str())?;
            policy::sized_uploaded_asset(
                name,
                &pin.sha256,
                pin.size,
                observed_asset(asset),
                asset["size"].as_u64(),
            )
            .then(|| name.clone())
        })
        .collect())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 86e879e194f64f62046395764478e66003cee702fe94d494f7079b929835afb3 Read the mutable release asset inventory from GitHub.
fn remote_assets(
    config: &Config,
    id: u64,
    assets: &BTreeMap<String, Asset>,
    commands: &mut impl Commands,
) -> Result<Vec<String>, String> {
    let observed = api(
        commands,
        "GET",
        format!(
            "repos/{}/releases/{id}/assets?per_page=100",
            config.repository
        ),
        None,
        false,
    )?
    .ok_or("missing assets")?;
    let mut remaining = assets
        .keys()
        .cloned()
        .collect::<std::collections::BTreeSet<_>>();
    for asset in observed
        .as_array()
        .ok_or_else(|| error("invalid remote assets"))?
    {
        let name = asset["name"]
            .as_str()
            .ok_or_else(|| error("missing remote asset name"))?;
        let expected = assets
            .get(name)
            .ok_or_else(|| error(format!("unexpected remote asset {name}")))?;
        if !remaining.remove(name)
            || !policy::sized_uploaded_asset(
                name,
                &expected.sha256,
                expected.size,
                observed_asset(asset),
                asset["size"].as_u64(),
            )
        {
            return Err(error(format!("remote asset identity conflicts: {name}")));
        }
    }
    Ok(remaining.into_iter().collect())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 60dd404b0e9c235433d0976b0e4644ac1d89b5f5694d5afbea9c0a673cab17cb Read the GitHub reference and supply the tag object resolver.
fn verify_tag(
    repository: &str,
    tag: &str,
    source: &str,
    commands: &mut impl Commands,
    allow_absent: bool,
) -> Result<(), String> {
    let reference = api(
        commands,
        "GET",
        format!("repos/{repository}/git/ref/tags/{tag}"),
        None,
        allow_absent,
    );
    check_reference(reference, source, |reference| {
        peel_tag(&reference["object"], |oid| {
            read_api(commands, format!("repos/{repository}/git/tags/{oid}"))
        })
    })
}

/// Resolve a lightweight or annotated release tag to its source commit.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 580690d425318f64f88629eb16677fa169fd669786c446cfeb8cabcfa5a9522c Project the API fields and supply the command reader and native error conversion.
pub(crate) fn peel_tag<E: From<String>>(
    reference: &Value,
    mut read_tag: impl FnMut(&str) -> Result<Value, E>,
) -> Result<String, E> {
    let fields = |object: &Value| {
        (
            object["sha"].as_str().map(str::to_owned),
            object["type"].as_str().map(str::to_owned),
        )
    };
    release_commit(
        &mut read_tag,
        fields(reference),
        |read, oid| {
            let object = fields(&read(&oid)?["object"]);
            Ok((read, object))
        },
        |reason| error(reason).into(),
    )
}

/// 对已公开版本只读复核；晋升不得续传或修补作为来源的测试版。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3da196b6d42e9a8b7d14521c8abb6945d9bdffb6af148dccc9494e1741f2d95c Fetch the released tag and record for the publication readback.
pub(crate) fn verify_published(
    config: &Config,
    identity: &Identity,
    assets: &BTreeMap<String, Asset>,
    commands: &mut impl Commands,
) -> Result<Value, String> {
    let ci = verify_ci(config, identity, commands)?;
    let release = read_api(
        commands,
        format!(
            "repos/{}/releases/tags/{}",
            config.repository, identity.version
        ),
    )?;
    let (id, draft) = release_header(&release, identity)?;
    let release = inspect_public(
        Ok((commands, release, id, draft)),
        error("origin must remain a complete public release"),
        |commands, id| {
            let missing = remote_assets(config, id, assets, commands)?.len();
            Ok((commands, missing))
        },
        |commands| {
            verify_tag(
                &config.repository,
                &identity.version,
                &identity.source_commit,
                commands,
                false,
            )
        },
    )?;
    Ok(json!({"release":release,"verified_ci":ci,"assets":assets}))
}

/// REST 按标签只能可靠读取公开版本。先按待发布标签定位，再按 ID 读取同一 Release。
#[cfg(not(verus_keep_ghost))]
// verus-boundary b3d78821ef468a8c6cafb9d6cf2880d919cbd69995673b2f8f94ea56d84099de Project the repository split and original GraphQL and REST fields for pending_record.
fn release_by_pending_tag(
    repository: &str,
    tag: &str,
    commands: &mut impl Commands,
) -> Result<Option<Value>, String> {
    pending_record(
        commands,
        repository.split_once('/'),
        tag,
        |session, owner, repo, tag| {
            let body = json!({
                "query": "query($owner:String!,$repo:String!,$tag:String!){repository(owner:$owner,name:$repo){release(tagName:$tag){databaseId}}}",
                "variables": {"owner":owner, "repo":repo, "tag":tag}
            });
            let reply = api(session, "POST", "graphql".into(), Some(body), false)?;
            let fields = reply.map(|value| ReleaseLookup {
                has_errors: value.get("errors").is_some(),
                selected: value
                    .pointer("/data/repository/release")
                    .map(|row| (row.is_null(), row["databaseId"].as_u64())),
            });
            Ok((session, fields))
        },
        |session, id| {
            let release = read_api(session, format!("repos/{repository}/releases/{id}"))?;
            let actual = release["id"].as_u64();
            Ok((release, actual))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 61c333da674f25dd59da7b196482517123c7067190c494ba8699e5b5518889ce Project GitHub records, asset paths and command results into pending_release, select_draft, update_draft, upload_missing, finish_draft and confirm_public.
pub fn publish(
    config: &Config,
    identity: &Identity,
    assets: &BTreeMap<String, Asset>,
    run: u64,
    attempt: u64,
    commands: &mut impl Commands,
) -> Result<Value, String> {
    config.validate()?;
    if !publication_attempt(run, attempt) {
        return Err(error("missing publication run or attempt"));
    }
    if !publication_request(
        identity.channel == Channel::Build,
        name(&identity.version),
        assets.len(),
    ) {
        return Err(error(
            "publication requires a delivery channel and bounded explicit assets",
        ));
    }
    for (name, asset) in assets {
        if !asset_admitted(
            self::name(name),
            policy::valid_digest(&asset.sha256),
            asset.size,
        ) {
            return Err(error("invalid explicit asset identity"));
        }
    }
    let ci = verify_ci(config, identity, commands)?;
    let stable = identity.channel == Channel::Stable;
    let (release_branch, existing) = pending_release(
        &mut *commands,
        stable,
        |session| {
            let branch = verify_stable_branch(config, identity, session)?;
            Ok((session, branch))
        },
        |session, branch| {
            let record = release_by_pending_tag(&config.repository, &identity.version, session)?;
            Ok((branch, record))
        },
    )?;
    let endpoint = format!(
        "repos/{}/releases/tags/{}",
        config.repository, identity.version
    );
    let release = select_draft(
        &mut *commands,
        existing.map(|record| {
            let draft = record["draft"] == true;
            (record, draft)
        }),
        identity.channel == Channel::Preview,
        |session, allow_absent| {
            verify_tag(
                &config.repository,
                &identity.version,
                &identity.source_commit,
                session,
                allow_absent,
            )?;
            Ok(session)
        },
        |session, draft, prerelease, latest| {
            api(
                session,
                "POST",
                format!("repos/{}/releases", config.repository),
                Some(json!({
                    "tag_name":identity.version, "target_commitish":identity.source_commit,
                    "name":identity.version, "body":format!("Source: {}\nLanding CI: {} attempt {}",identity.source_commit,ci["id"],ci["run_attempt"]),
                    "draft":draft, "prerelease":prerelease, "make_latest":latest
                })),
                false,
            )?
            .ok_or_else(|| "missing created draft".to_string())
        },
    )?;
    let (id, draft) = release_header(&release, identity)?;
    let missing = remote_assets(config, id, assets, commands)?;
    let release = update_draft(
        Some(draft),
        missing.len(),
        release,
        error("published version has missing assets; cannot repair a public version"),
        || {
            let uploaded = upload_missing(
                &mut *commands,
                &missing,
                |session, name| {
                    let reply = session.execute(
                        "gh",
                        &[
                            "release".into(),
                            "upload".into(),
                            identity.version.clone(),
                            assets[name].path.clone(),
                            "--repo".into(),
                            config.repository.clone(),
                        ],
                    )?;
                    Ok((session, reply.exit))
                },
                |name, code| error(format!("original asset upload exited {code}: {name}")),
            );
            finish_draft(
                uploaded,
                id,
                stable,
                |session, id| {
                    let remaining = remote_assets(config, id, assets, session)?;
                    Ok((session, remaining.len()))
                },
                |session, allow_absent| {
                    verify_tag(
                        &config.repository,
                        &identity.version,
                        &identity.source_commit,
                        session,
                        allow_absent,
                    )?;
                    Ok(session)
                },
                |session, id, draft, latest| {
                    let note = format!(
                        "Source: {}\nLanding CI: {} attempt {}\nRelease run: https://github.com/{}/actions/runs/{run}/attempts/{attempt}",
                        identity.source_commit, ci["id"], ci["run_attempt"], config.repository,
                    );
                    api(
                        session,
                        "PATCH",
                        format!("repos/{}/releases/{id}", config.repository),
                        Some(json!({"draft":draft, "body":note, "make_latest":latest})),
                        false,
                    )?
                    .ok_or_else(|| "missing published release".to_string())
                },
            )
        },
    )?;
    // 重新读取实际公开状态；PATCH 成功不能代替落地核验。
    let observed = api(commands, "GET", endpoint, None, false)?.ok_or("missing public release")?;
    let (observed_id, observed_draft) = release_header(&observed, identity)?;
    confirm_public(
        commands,
        id,
        observed_id,
        release["draft"].as_bool(),
        Some(observed_draft),
        |session, id| {
            let remaining = remote_assets(config, id, assets, session)?;
            Ok((session, remaining.len()))
        },
        |session, allow_absent| {
            verify_tag(
                &config.repository,
                &identity.version,
                &identity.source_commit,
                session,
                allow_absent,
            )
        },
    )?;
    Ok(json!({"release":observed,"verified_ci":ci,"release_branch":release_branch,"assets":assets}))
}

#[cfg(not(verus_keep_ghost))]
pub mod content {
    use super::*;
    use std::{
        collections::BTreeSet,
        fs,
        path::Path,
        process::{Command, Stdio},
    };

    pub trait AssetCommands: Commands {
        fn download(&mut self, endpoint: &str, destination: &Path) -> Result<(), String>;

        // verus-boundary bbadbd59f0a260073a5caacc666134b95719ffba14159be7e1232f0eb35916f5 Observe the native write on the opened ownership journal.
        fn append_event(&mut self, file: &mut fs::File, bytes: &[u8]) -> std::io::Result<()> {
            std::io::Write::write_all(file, bytes)
        }

        // verus-boundary 57df90e5672b2f280beecabde043503ffe71aa42c7b1b90c4e84ee2dcd4a6814 Observe native sync of the same ownership journal.
        fn sync_events(&mut self, file: &fs::File) -> std::io::Result<()> {
            file.sync_data()
        }
    }

    struct Github(tempfile::TempDir);

    pub struct TimedCommands {
        github: Github,
        profile: CommandProfile,
    }

    // verus-boundary c87e836b616aa7a464656bc96fe4bb39a14ef0fa2cf36b63b9bbc72c67b2bc44 Bind the command adapter to the native executable and timeout.
    pub fn component_commands() -> Result<TimedCommands, String> {
        Ok(TimedCommands {
            github: Github(tempfile::tempdir().map_err(error)?),
            profile: CommandProfile::Component,
        })
    }

    // verus-boundary 9156f6c0650145d1890866cbb90679bd93f6220b0fdc3f40594b333c573b9591 Bind the command adapter to the native executable and timeout.
    pub fn landing_commands() -> Result<impl Commands, String> {
        Ok(TimedCommands {
            github: Github(tempfile::tempdir().map_err(error)?),
            profile: CommandProfile::Landing,
        })
    }

    // verus-boundary 1ce2d6ef242edf3128e8fc265e03554ffe3b4301959d359d5e234f29ee8ed202 Bind the command adapter to the native executable and timeout.
    pub fn template_commands() -> Result<impl Commands, String> {
        template_commands_for(false)
    }

    // verus-boundary 2daa2c65f866f669a79579667fee1b0734f8953f2f3587a7d7aa98563f03a71f Bind the command adapter to the native executable and timeout.
    pub fn template_commands_for(quiet_http: bool) -> Result<impl Commands, String> {
        Ok(TimedCommands {
            github: Github(tempfile::tempdir().map_err(error)?),
            profile: template_profile(quiet_http),
        })
    }

    // verus-boundary 22e11f9422362254264fa9dfaf0812e0eb85c3dcf8e40f0656e70643c2372a19 Run the child process with its request body and capture exit and output.
    pub(crate) fn wait_for_child(
        child: &mut std::process::Child,
        timeout: std::time::Duration,
    ) -> std::io::Result<Option<std::process::ExitStatus>> {
        use wait_timeout::ChildExt;
        let result = child.wait_timeout(timeout);
        finish_child(result, || {
            let _ = child.kill();
            child.wait().map(drop)
        })
    }

    impl Commands for TimedCommands {
        // verus-boundary 88c726e0ad66b26779e90dfbe4cf4acb822907141c15ecad0c85c2800646734f Run the child process with its request body and capture exit and output.
        fn body(&mut self, value: &Value) -> Result<String, String> {
            self.github.body(value)
        }

        // verus-boundary ef7ece2b5db00da7a36709aa0c3eeb9806a154d0d70b6af2db520f4c81f96ca5 Run the child process with its request body and capture exit and output.
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            let CommandMode::Timed { seconds, quiet } = command_mode(self.profile, args) else {
                return self.github.execute(program, args);
            };
            use std::io::{Read, Seek};

            let mut capture = tempfile::tempfile_in(self.github.0.path()).map_err(error)?;
            let mut child = Command::new(program)
                .args(args)
                .stdin(Stdio::null())
                .stdout(capture.try_clone().map_err(error)?)
                .stderr(if quiet {
                    Stdio::null()
                } else {
                    Stdio::inherit()
                })
                .spawn()
                .map_err(error)?;
            let status = wait_for_child(&mut child, std::time::Duration::from_secs(seconds))
                .map_err(error)?
                .ok_or_else(|| {
                    error(format!(
                        "GitHub command timed out after {} seconds",
                        seconds
                    ))
                })?;
            let (exit, stdout) = read_child(status.code(), || {
                capture.rewind().map_err(error)?;
                let mut stdout = Vec::new();
                capture.read_to_end(&mut stdout).map_err(error)?;
                Ok::<_, String>(stdout)
            })?;
            Ok(Reply { exit, stdout })
        }
    }

    // verus-boundary cc65a829530bacae920b8981d8c9b8f994fc6873f9e8a39d1a41d9026b3e5f87 Bind the command adapter to the native executable and timeout.
    pub fn roadmap_commands() -> Result<impl Commands, String> {
        Ok(Github(tempfile::tempdir().map_err(error)?))
    }

    impl Commands for Github {
        // verus-boundary 04562b5646f88667f224b6b74a92e430126a3dc6a6f011e6c954aba518648b5b Run the child process with its request body and capture exit and output.
        fn execute(&mut self, program: &str, args: &[String]) -> Result<Reply, String> {
            let result = Command::new(program)
                .args(args)
                .stderr(Stdio::inherit())
                .output()
                .map_err(error)?;
            let (exit, stdout) =
                read_child(result.status.code(), || Ok::<_, String>(result.stdout))?;
            Ok(Reply { exit, stdout })
        }

        // verus-boundary afbfd1bab5265de0ee263c92d403e26869bbbc14535653b303d83dcc33099c17 Run the child process with its request body and capture exit and output.
        fn body(&mut self, value: &Value) -> Result<String, String> {
            let path = self.0.path().join("request.json");
            fs::write(&path, serde_json::to_vec(value).map_err(error)?).map_err(error)?;
            Ok(path.to_string_lossy().into_owned())
        }
    }

    impl AssetCommands for Github {
        // verus-boundary a5f871aa7859f77fee4c2cff57614018c9b1306c417a45a879bbbc14fdc1d171 Transfer binary asset data through the GitHub client.
        fn download(&mut self, endpoint: &str, destination: &Path) -> Result<(), String> {
            transfer_asset(
                fs::File::create_new(destination).map_err(error),
                |file| {
                    let status = Command::new("gh")
                        .args(["api", endpoint, "-H", "Accept: application/octet-stream"])
                        .stdout(file)
                        .status()
                        .map_err(error)?;
                    Ok((status, status.success()))
                },
                |status| error(format!("asset download failed: {status}")),
            )
        }
    }

    // verus-boundary 21f4ad0d8e9ac28e38b754407562cf6b60381d3977bdaae54f01cb6f1b881d23 Transfer binary asset data through the GitHub client.
    fn post_asset(
        commands: &mut impl Commands,
        repo: &str,
        release: u64,
        name: &str,
        size: u64,
        path: &str,
    ) -> Result<Reply, String> {
        commands.execute(
            "gh",
            &asset_post_args(repo, &release.to_string(), name, &size.to_string(), path),
        )
    }

    // verus-boundary a6410354e39102b771c8e3f65cae42797851c2580bce73f2fa9e6b8b4b89cdf2 Bind native arguments, environment and streams for the publication command.
    pub fn run_stage_asset(args: &[String]) -> Result<Value, String> {
        stage_asset(args, &mut Github(tempfile::tempdir().map_err(error)?))
    }

    // verus-boundary 394f1f9c329c247ddcb631a818196ce757a519519274ef58d45f2b782bf3b834 Stage a native asset and supply the actual uploaded identity for readback.
    pub fn stage_asset(args: &[String], commands: &mut impl Commands) -> Result<Value, String> {
        let [repo, release, asset, digest, path] = args else {
            return Err(error(
                "expected stage-release-asset REPOSITORY RELEASE_ID NAME SHA256 PATH",
            ));
        };
        let release = release.parse::<u64>().map_err(error)?;
        if release == 0
            || !repo
                .split_once('/')
                .is_some_and(|(owner, repo)| name(owner) && name(repo))
            || !name(asset)
            || !policy::valid_digest(digest)
        {
            return Err(error("invalid immutable asset request"));
        }
        let mut snapshot = tempfile::NamedTempFile::new().map_err(error)?;
        let (actual, size) =
            crate::files::copy_hashed(fs::File::open(path).map_err(error)?, &mut snapshot)?;
        if actual != *digest {
            return Err(error("local asset SHA-256 differs"));
        }
        let reply = post_asset(
            commands,
            repo,
            release,
            asset,
            size,
            snapshot
                .path()
                .to_str()
                .ok_or_else(|| error("non UTF-8 snapshot path"))?,
        )?;
        let confirm = |row: Value| {
            policy::confirmed_asset_id(
                asset,
                digest,
                size,
                observed_asset(&row),
                row["size"].as_u64(),
                row["id"].as_u64(),
            )
            .map(|_| row)
            .ok_or_else(|| error("immutable release asset identity differs"))
        };
        if reply.exit == 0 {
            if let Ok(row) = serde_json::from_slice(&reply.stdout) {
                return confirm(row);
            }
        }
        // A concurrent or interrupted POST may already have committed this exact asset.
        let reply = commands.execute(
            "gh",
            &[
                "api".into(),
                "--paginate".into(),
                "--slurp".into(),
                format!("repos/{repo}/releases/{release}/assets?per_page=100"),
            ],
        )?;
        if reply.exit != 0 {
            return Err(error(format!(
                "cannot reconcile release {release} asset {asset}"
            )));
        }
        let pages: Vec<Vec<Value>> = serde_json::from_slice(&reply.stdout).map_err(error)?;
        let mut matches = pages
            .into_iter()
            .flatten()
            .filter(|row| row["name"].as_str() == Some(asset));
        let row = matches
            .next()
            .ok_or_else(|| error("uploaded release asset missing"))?;
        if matches.next().is_some() {
            return Err(error("duplicate release asset name"));
        }
        confirm(row)
    }

    // verus-boundary 3a97b17d739e0b38220330cdad2f3186caea52d729f69721f5c6c28711f284c4 Bind native arguments, environment and streams for the publication command.
    pub fn run(args: &[String]) -> Result<String, String> {
        publish_assets(args, &mut Github(tempfile::tempdir().map_err(error)?))
    }

    // verus-boundary 2780ab73967147bf59e49520ddbda122f8a60f84562264aaecc4e971665daf95 Bind native arguments, environment and streams for the publication command.
    pub fn run_update_page(args: &[String]) -> Result<i32, String> {
        update_page(args, &mut Github(tempfile::tempdir().map_err(error)?))
    }

    // Match the line boundaries used by the former caller's str.splitlines().

    // verus-boundary 7756962806414f0975682f34b3002eda61e28e6dbaad279d5db69c4864110889 Read and update the GitHub page using public_page_id and public_page_change.
    fn update_page(args: &[String], commands: &mut impl Commands) -> Result<i32, String> {
        let [repo, tag, title, intro] = args else {
            return Err(error(
                "expected update-release-page REPOSITORY TAG TITLE INTRO_LINE",
            ));
        };
        if !repo
            .split_once('/')
            .is_some_and(|(owner, project)| name(owner) && name(project))
            || !name(tag)
            || intro.is_empty()
            || intro.contains(line_break)
        {
            return Err(error("invalid release page repository, tag or intro line"));
        }

        let endpoint = format!("repos/{repo}/releases");
        let reply = api_request(commands, "GET", &format!("{endpoint}/tags/{tag}"), None)?;
        if reply.exit != 0 {
            return Ok(reply.exit);
        }
        let release = crate::codec::json(&reply.stdout)?;
        let id = public_page_id(
            release["id"].as_u64(),
            release["draft"].as_bool(),
            release["tag_name"].as_str(),
            tag,
        )
        .ok_or_else(|| error(format!("Expected a public release with an ID for {tag}")))?;
        let body = match release.get("body") {
            Some(Value::String(body)) => body,
            Some(Value::Null) => "",
            _ => return Err(error("expected a release body string or null")),
        };
        let has_intro_line = body.split(line_break).any(|line| line == intro);
        let body = match public_page_change(release["name"].as_str(), title, has_intro_line) {
            PageChange::Current => return Ok(0),
            PageChange::Rename => body.to_owned(),
            PageChange::Prepend if body.is_empty() => intro.to_owned(),
            PageChange::Prepend => format!("{intro}\n\n{body}"),
        };
        let request =
            commands.body(&json!({"name": title, "body": body, "make_latest": "false"}))?;
        Ok(api_request(
            commands,
            "PATCH",
            &format!("{endpoint}/{id}"),
            Some(request),
        )?
        .exit)
    }

    #[derive(PartialEq, Eq)]
    struct Remote {
        id: u64,
        digest: String,
        size: u64,
    }

    // verus-boundary e4c41ee2152d613bce276ac32ade87399d08670d7f0f9afdfafbbf4197fab9a4 Fetch the remote asset inventory and decode each uploaded row.
    fn inventory(
        repo: &str,
        id: u64,
        expected: &BTreeMap<String, Asset>,
        commands: &mut impl Commands,
    ) -> Result<BTreeMap<String, Remote>, String> {
        let page = read_api(
            commands,
            format!("repos/{repo}/releases/{id}/assets?per_page=100"),
        )?;
        let mut entries = BTreeMap::new();
        let mut ids = BTreeSet::new();
        for row in page
            .as_array()
            .ok_or_else(|| error("invalid asset inventory"))?
        {
            let (n, state, digest) = observed_asset(row);
            let key = n
                .filter(|s| expected.contains_key(*s))
                .ok_or_else(|| error("unexpected remote asset"))?;
            let id = row["id"]
                .as_u64()
                .filter(|id| *id > 0 && ids.insert(*id))
                .ok_or_else(|| error("ambiguous asset ID"))?;
            let digest = digest
                .filter(|d| policy::valid_digest(d) && state == Some("uploaded"))
                .ok_or_else(|| error("invalid uploaded asset"))?;
            let size = row["size"]
                .as_u64()
                .ok_or_else(|| error("invalid asset size"))?;
            if entries
                .insert(
                    key.to_owned(),
                    Remote {
                        id,
                        digest: digest.into(),
                        size,
                    },
                )
                .is_some()
            {
                return Err(error("duplicate asset name"));
            }
        }
        Ok(entries)
    }

    // verus-boundary 5bffbbe72a5be864dc11dfb15798b8d6e95e694f9c527d91e3705d8c6bdec995 Decode the required tag, numeric ID and draft flag from a release response.
    fn header(record: &Value, tag: &str) -> Result<(u64, bool), String> {
        let fields = observe_release_header(record);
        publication_header(tag, fields.tag, fields.id, fields.draft).map_err(error)
    }

    // verus-boundary 035508b0853ead461d64932477b846c227a0988653573a3390aca4bd1e06172a Serialize an ownership observation to the event log.
    fn record_event<C: AssetCommands>(
        commands: &mut C,
        file: &mut Option<fs::File>,
        event: Value,
    ) -> Result<(), String> {
        append_ownership(
            file.as_mut().map(|file| (commands, file)),
            &event,
            |(commands, file), event| {
                let mut line = serde_json::to_vec(event).map_err(error)?;
                line.push(b'\n');
                commands.append_event(file, &line).map_err(error)?;
                Ok((commands, file))
            },
            |(commands, file)| commands.sync_events(file).map_err(error),
        )
    }

    // verus-boundary bd5c7bf528a2336bce15393561bfb8858eb2fe23b97d671ee6c2dcc1a468f5d4 Bind files, validator exit, GitHub headers, events and asset inventory to asset_creation, stable_validation, publish_validated, asset_patch and final_assets.
    pub fn publish_assets(
        args: &[String],
        commands: &mut impl AssetCommands,
    ) -> Result<String, String> {
        let usage = "usage: chrono-host-release publish-assets [--events PATH [--branch-target-output GITHUB_OUTPUT]] REPOSITORY TAG TARGET ASSET... -- VALIDATOR ... {dir} ...";
        let (events_path, args) = match args {
            [flag, path, rest @ ..] if flag == "--events" => (Some(path), rest),
            _ => (None, args),
        };
        let (branch_output, args) = match args {
            [flag, file, rest @ ..]
                if flag == "--branch-target-output" && events_path.is_some() =>
            {
                (Some(file), rest)
            }
            _ => (None, args),
        };
        let separator = args.iter().position(|v| v == "--").ok_or(usage)?;
        let [repo, tag, target, paths @ ..] = &args[..separator] else {
            return Err(usage.into());
        };
        let [validator, validator_args @ ..] = &args[separator + 1..] else {
            return Err(usage.into());
        };
        if !validator_request(
            paths.len(),
            !validator.is_empty(),
            validator_args
                .iter()
                .filter(|s| s.as_str() == "{dir}")
                .count(),
            repo.split_once('/')
                .is_some_and(|(owner, repo)| name(owner) && name(repo)),
            name(tag),
            target.split('/').all(name),
        ) {
            return Err(usage.into());
        }
        let mut assets = BTreeMap::new();
        for supplied in paths {
            let path = Path::new(supplied);
            let key = path
                .file_name()
                .and_then(|n| n.to_str())
                .filter(|n| name(n))
                .ok_or_else(|| error("invalid asset name"))?;
            let path = fs::canonicalize(path).map_err(error)?;
            if !path.is_file() {
                return Err(error("invalid asset file"));
            }
            let (sha256, size) = crate::files::file_identity(&path)?;
            if assets
                .insert(
                    key.to_owned(),
                    Asset {
                        path: path
                            .to_str()
                            .ok_or_else(|| error("non UTF-8 asset path"))?
                            .into(),
                        sha256,
                        size,
                    },
                )
                .is_some()
            {
                return Err(error("duplicate asset name"));
            }
        }
        let declaration = format!(
            "Asset names: {}",
            serde_json::to_string(&assets.keys().collect::<Vec<_>>()).map_err(error)?
        );
        let mut target_output = branch_output
            .map(|path| fs::OpenOptions::new().append(true).open(path))
            .transpose()
            .map_err(error)?;
        let mut events = events_path
            .map(fs::File::create_new)
            .transpose()
            .map_err(error)?;
        let existing = release_by_pending_tag(repo, tag, commands)?;
        let mut source = None;
        if existing.as_ref().is_none_or(|r| r["draft"] != false) {
            let commit = if target_output.is_some() {
                let branch = read_api(commands, format!("repos/{repo}/git/ref/heads/{target}"))?;
                if !policy::text_fields(&[
                    (branch["ref"].as_str(), &format!("refs/heads/{target}")),
                    (branch["object"]["type"].as_str(), "commit"),
                ]) {
                    return Err(error("branch response differs from the requested target"));
                }
                branch["object"].clone()
            } else {
                read_api(commands, format!("repos/{repo}/commits/{target}"))?
            };
            let oid = commit["sha"]
                .as_str()
                .filter(|s| policy::valid_release_oid(s.as_bytes()))
                .ok_or_else(|| error("unresolved release target"))?
                .to_owned();
            verify_tag(repo, tag, &oid, commands, true)?;
            if let Some(output) = target_output.as_mut() {
                use std::io::Write;
                writeln!(output, "target_commit={oid}").map_err(error)?;
                output.sync_data().map_err(error)?;
            }
            source = Some(oid);
        }
        let mut owned_draft = false;
        let release = match existing {
            Some(record) => record,
            None => {
                let oid = source
                    .as_deref()
                    .ok_or_else(|| error("missing creation target"))?;
                let request = commands.body(&json!({
                    "tag_name": tag, "name": tag, "body": declaration,
                    "target_commitish": oid, "draft": true, "make_latest": "false"
                }))?;
                record_event(
                    commands,
                    &mut events,
                    json!({
                        "event":"draft-create-requested","repository":repo,"tag":tag,"target_commit":oid
                    }),
                )?;
                let created = api_with_body_path(
                    commands,
                    "POST",
                    format!("repos/{repo}/releases"),
                    Some(request),
                    false,
                );
                let (record, direct) =
                    asset_creation(created, error("draft creation failed"), || {
                        release_by_pending_tag(repo, tag, commands)
                    })?;
                if direct {
                    let id = confirmed_draft_id(
                        record["id"].as_u64(),
                        record["draft"].as_bool(),
                        record["tag_name"].as_str() == Some(tag),
                        record["target_commitish"].as_str() == Some(oid),
                    )
                    .ok_or_else(|| {
                        error("creation response did not confirm the requested draft")
                    })?;
                    record_event(
                        commands,
                        &mut events,
                        json!({
                            "event":"draft-created","repository":repo,"tag":tag,"target_commit":oid,"release_id":id
                        }),
                    )?;
                    owned_draft = events.is_some();
                }
                record
            }
        };
        let (id, draft) = header(&release, tag)?;
        let release_api = format!("repos/{repo}/releases/{id}");
        let mut remote = inventory(repo, id, &assets, commands)?;
        if draft {
            if release["body"].as_str().is_some_and(|body| {
                !may_reuse_draft(body.starts_with("Asset names: "), body == declaration)
            }) {
                return Err(error("draft declares a different asset set"));
            }
            let oid = source
                .as_deref()
                .ok_or_else(|| error("missing draft target"))?;
            if !draft_target(
                release["target_commitish"].as_str(),
                oid,
                target,
                branch_output.is_some(),
            ) {
                return Err(error("different draft target"));
            }
            for (n, entry) in &remote {
                if !asset_bytes(&entry.digest, entry.size, &assets[n].sha256, assets[n].size) {
                    return Err(error(format!("conflicting draft asset: {n}")));
                }
            }
            for (n, asset) in &assets {
                if remote.contains_key(n) {
                    continue;
                }
                let reply = post_asset(commands, repo, id, n, asset.size, &asset.path)?;
                let recovered = reply.exit != 0
                    && inventory(repo, id, &assets, commands)?
                        .get(n)
                        .is_some_and(|row| {
                            asset_bytes(&row.digest, row.size, &asset.sha256, asset.size)
                        });
                if !upload_confirmed(reply.exit, recovered) {
                    return Err(error(format!("asset upload exited {}: {n}", reply.exit)));
                }
            }
            remote = inventory(repo, id, &assets, commands)?;
            if remote.iter().any(|(n, row)| {
                !asset_bytes(&row.digest, row.size, &assets[n].sha256, assets[n].size)
            }) {
                return Err(error("draft upload changed bytes"));
            }
        }
        if remote.len() != assets.len() {
            return Err(error("incomplete release inventory"));
        }
        let downloads = tempfile::tempdir().map_err(error)?;
        for (n, row) in &remote {
            let path = downloads.path().join(n);
            commands.download(&format!("repos/{repo}/releases/assets/{}", row.id), &path)?;
            let (digest, size) = crate::files::file_identity(&path)?;
            if !asset_bytes(&digest, size, &row.digest, row.size) {
                return Err(error(format!("download differs from release asset: {n}")));
            }
        }
        let dir = downloads
            .path()
            .to_str()
            .ok_or_else(|| error("non UTF-8 download directory"))?;
        let argv = validator_args
            .iter()
            .map(|arg| {
                if arg == "{dir}" {
                    dir.into()
                } else {
                    arg.clone()
                }
            })
            .collect::<Vec<_>>();
        let validated = commands.execute(validator, &argv)?.exit == 0;
        let current = read_api(commands, release_api.clone())?;
        let (current_id, still_draft) = header(&current, tag)?;
        if !stable_validation(
            id,
            current_id,
            draft,
            still_draft,
            current["body"] == release["body"],
            current["target_commitish"] == release["target_commitish"],
        ) {
            return Err(error("release identity changed during validation"));
        }
        let fresh = inventory(repo, id, &assets, commands)?;
        let published = publish_validated(
            still_draft,
            fresh.len() == assets.len(),
            validated,
            fresh == remote,
            error("release validator rejected downloads or inventory changed"),
            || {
                verify_tag(
                    repo,
                    tag,
                    source
                        .as_deref()
                        .ok_or_else(|| error("missing draft target"))?,
                    commands,
                    true,
                )?;
                if owned_draft {
                    claim_tag(
                        &mut events,
                        repo,
                        tag,
                        source
                            .as_deref()
                            .ok_or_else(|| error("missing tag target"))?,
                        id,
                        commands,
                    )?;
                }
                let result = api(
                    commands,
                    "PATCH",
                    release_api,
                    Some(json!({"draft":false,"make_latest":"false"})),
                    false,
                );
                asset_patch(
                    id,
                    result.map(|reply| reply.and_then(|r| header(&r, tag).ok())),
                    error("draft publication failed"),
                    |key| {
                        read_api(commands, format!("repos/{repo}/releases/{key}"))
                            .ok()
                            .and_then(|r| header(&r, tag).ok())
                    },
                )
            },
        )?;
        let public = read_api(commands, format!("repos/{repo}/releases/tags/{tag}"))?;
        final_assets(
            commands,
            id,
            header(&public, tag)?,
            published,
            error("public release verification failed"),
            |commands, key| {
                let unchanged = inventory(repo, key, &assets, commands)? == remote;
                Ok((commands, unchanged))
            },
            |commands, allow_absent| {
                verify_tag(
                    repo,
                    tag,
                    source
                        .as_deref()
                        .ok_or_else(|| error("missing publication target"))?,
                    commands,
                    allow_absent,
                )
            },
        )?;
        Ok(format!(
            "{} {tag}",
            if published { "published" } else { "reused" }
        ))
    }

    // verus-boundary 8a0a06400ade4b749e55c949d3169e713e984819d22c87faf7ed7bebd2d213e6 Supply GitHub fields and record_event to claim_or_verify, annotation_oid and record_reference.
    fn claim_tag(
        events: &mut Option<fs::File>,
        repo: &str,
        tag: &str,
        oid: &str,
        id: u64,
        commands: &mut impl AssetCommands,
    ) -> Result<(), String> {
        let reference = format!("refs/tags/{tag}");
        let endpoint = format!("repos/{repo}/git/ref/tags/{tag}");
        let existing = api(commands, "GET", endpoint, None, true).map(|row| row.is_some());
        claim_or_verify(
            commands,
            existing,
            |commands| verify_tag(repo, tag, oid, commands, false),
            |commands| {
                let object = api(
                    commands,
                    "POST",
                    format!("repos/{repo}/git/tags"),
                    Some(json!({
                        "tag":tag,"message":format!("Verified assets for GitHub release {id}"),
                        "object":oid,"type":"commit"
                    })),
                    false,
                )?
                .ok_or_else(|| error("missing annotated tag object"))?;
                let tag_oid = annotation_oid(
                    object["sha"].as_str(),
                    object["tag"].as_str(),
                    tag,
                    object["object"]["type"].as_str(),
                    object["object"]["sha"].as_str(),
                    oid,
                )
                .map_err(error)?;
                let created = api(
                    commands,
                    "POST",
                    format!("repos/{repo}/git/refs"),
                    Some(json!({"ref":reference,"sha":tag_oid})),
                    false,
                );
                let fields = match created {
                    Ok(Some(ref row)) => Ok([
                        row["ref"].as_str(),
                        row["object"]["type"].as_str(),
                        row["object"]["sha"].as_str(),
                    ]),
                    Ok(None) => Ok([None; 3]),
                    Err(original) => Err(original),
                };
                record_reference(
                    commands,
                    fields,
                    &reference,
                    tag_oid,
                    |commands| {
                        record_event(
                            commands,
                            events,
                            json!({"event":"tag-created","repository":repo,"tag":tag,"target_commit":oid,"release_id":id,"ref_oid":tag_oid}),
                        )
                    },
                    |commands| verify_tag(repo, tag, oid, commands, false),
                )
            },
        )
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Event {
        event: String,
        repository: String,
        tag: String,
        target_commit: String,
        release_id: Option<u64>,
        ref_oid: Option<String>,
    }
    // verus-boundary bbb4aa9a2726b6bdb5cef1229ec6a4ec6c926cef6171be38d4a36cf2703e95d2 Decode each requested JSON line and supply observed scope and OID validity to replay_ownership.
    fn read_ownership(
        path: &Path,
        repo: &str,
        prefix: &str,
        oid: &str,
    ) -> Result<Option<Ownership>, String> {
        let contents = match fs::read_to_string(path) {
            Ok(text) => text,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(error(err)),
        };
        // No valid journal can have a fourth row. Keep it to reject any suffix,
        // including malformed JSON, without parsing past the first error.
        let lines: Vec<_> = contents.lines().take(4).collect();
        replay_ownership(lines.len(), |i| {
            let row: Event = serde_json::from_str(lines[i]).map_err(error)?;
            let scoped = creation_scope(
                &row.repository,
                repo,
                &row.target_commit,
                oid,
                row.tag.as_bytes(),
                prefix.as_bytes(),
            );
            let valid_ref = row
                .ref_oid
                .as_ref()
                .is_some_and(|oid| policy::valid_release_oid(oid.as_bytes()));
            Ok(Creation {
                event: row.event,
                tag: row.tag,
                scoped,
                release_id: row.release_id,
                ref_oid: row.ref_oid,
                valid_ref,
            })
        })
    }

    /// Runs inside the temporary publication job. The workflow supplies the fixed
    /// asset and keeps the cleanup step eligible after a failed readback.
    // verus-boundary be050583cfe2aa17c9bddcfe1c47c44b1bf05b09a2fe8d50f81b8815d1bd2b2a Supply dispatch_qualification with environment, file, permission, command and GitHub observations for prepare, cleanup and readback.
    pub fn qualification_step(
        step: &str,
        work: &Path,
        env: &impl Fn(&str) -> Result<String, String>,
        commands: &mut impl Commands,
        output: &mut impl std::io::Write,
    ) -> Result<i32, String> {
        use std::io::Write;
        use std::os::unix::fs::PermissionsExt;

        let repo = env("GITHUB_REPOSITORY")?;
        let asset = env("ASSET")?;
        let prefix = env("PREFIX")?;
        if !name(&asset) || !name(&prefix) {
            return Err(error("invalid qualification asset or tag prefix"));
        }
        let payload = work.join("payload");
        let binary = payload.join(&asset);
        let ownership = work.join("ownership.jsonl");
        dispatch_qualification(
            step,
            (commands, output, repo, asset, prefix),
            |(commands, output, repo, asset, prefix)| {
                let version = env("VERSION")?;
                let expected = env("SHA256")?;
                let run = env("GITHUB_RUN_ID")?.parse::<u64>().map_err(error)?;
                let attempt = env("GITHUB_RUN_ATTEMPT")?.parse::<u64>().map_err(error)?;
                if !publication_attempt(run, attempt) || !policy::valid_digest(&expected) {
                    return Err(error("invalid qualification attempt or digest"));
                }
                fs::create_dir(&payload).map_err(error)?;
                let reply = commands.execute(
                    "gh",
                    &[
                        "release".into(),
                        "download".into(),
                        version,
                        "--repo".into(),
                        repo,
                        "--pattern".into(),
                        asset.clone(),
                        "--dir".into(),
                        payload.to_string_lossy().into_owned(),
                    ],
                )?;
                let saved = output.write_all(&reply.stdout).map_err(error);
                after_qualification_output(saved, reply.exit, || {
                    activate_qualification(crate::files::file_identity(&binary), &expected, || {
                        writeln!(output, "payload/{asset}: OK").map_err(error)?;
                        let mut permissions = fs::metadata(&binary).map_err(error)?.permissions();
                        permissions.set_mode(permissions.mode() | 0o111);
                        fs::set_permissions(&binary, permissions).map_err(error)?;
                        let mut github_env = fs::OpenOptions::new()
                            .append(true)
                            .open(env("GITHUB_ENV")?)
                            .map_err(error)?;
                        writeln!(github_env, "TAG={prefix}-{run}-{attempt}").map_err(error)
                    })
                })
            },
            || env("TARGET_COMMIT"),
            |(commands, output, repo, _, prefix), target| {
                let mut events = fs::File::open(&ownership).map_err(error)?;
                std::io::copy(&mut events, output).map_err(error)?;
                output.flush().map_err(error)?;
                let reply = commands.execute(
                    binary
                        .to_str()
                        .ok_or_else(|| error("non-UTF-8 binary path"))?,
                    &[
                        "cleanup-created-assets".into(),
                        ownership.to_string_lossy().into_owned(),
                        repo,
                        prefix,
                        target,
                    ],
                )?;
                output.write_all(&reply.stdout).map_err(error)?;
                Ok(reply.exit)
            },
            |(commands, output, repo, asset, prefix), target| {
                let tag = env("TAG")?;
                let pin = env("SHA256")?;
                let consumer = env("GITHUB_SHA")?;
                let owned = read_ownership(&ownership, &repo, &prefix, &target)?
                    .filter(|owned| qualification_owner(owned, &tag))
                    .ok_or_else(|| error("missing confirmed temporary release and tag"))?;
                let response = commands.execute(
                    "gh",
                    &[
                        "api".into(),
                        format!("repos/{repo}/releases/{}", owned.release),
                    ],
                )?;
                let saved = fs::write(work.join("release.json"), &response.stdout).map_err(error);
                after_qualification_output(saved, response.exit, || {
                    let release = crate::codec::json(&response.stdout)?;
                    if !qualification_release(
                        owned.release,
                        release["id"].as_u64(),
                        release["draft"].as_bool(),
                        release["tag_name"].as_str(),
                        &tag,
                    ) {
                        return Err(error(
                            "temporary public release identity differs from ownership",
                        ));
                    }
                    let rows = release["assets"]
                        .as_array()
                        .ok_or_else(|| error("missing release assets"))?;
                    let names: Vec<_> = rows.iter().map(|row| row["name"].as_str()).collect();
                    let row = match policy::installation_asset(&names, &asset) {
                        policy::NamedAsset::Found(index) => &rows[index],
                        policy::NamedAsset::Missing => {
                            return Err(error("missing qualification asset"));
                        }
                        policy::NamedAsset::Duplicate => {
                            return Err(error("duplicate qualification asset"));
                        }
                    };
                    let id = row["id"]
                        .as_u64()
                        .filter(|id| policy::positive(Some(*id)))
                        .ok_or_else(|| error("invalid qualification asset ID"))?;
                    let downloaded = work.join("downloaded");
                    let reply = commands.execute(
                        "gh",
                        &[
                            "api".into(),
                            "-H".into(),
                            "Accept: application/octet-stream".into(),
                            format!("repos/{repo}/releases/assets/{id}"),
                        ],
                    )?;
                    let saved = fs::write(&downloaded, &reply.stdout).map_err(error);
                    after_qualification_output(saved, reply.exit, || {
                        let digest = verify_release_readback(
                            &[asset, pin, downloaded.to_string_lossy().into_owned()],
                            row.to_string().as_bytes(),
                        )?;
                        writeln!(
                            output,
                            "downloaded: OK\nasset_id={id} sha256={digest} consumer={consumer}"
                        )
                        .map_err(error)?;
                        Ok(0)
                    })
                })
            },
        )
    }

    // verus-boundary d3a36a79c5df5bfb56f95abbc68d4e47422dc6f8a11f1caaf71a966719c7cd6e Bind native arguments, environment and streams for the publication command.
    pub fn run_qualification(step: &str) -> Result<i32, String> {
        qualification_step(
            step,
            Path::new("."),
            &|key| std::env::var(key).map_err(error),
            &mut Github(tempfile::tempdir().map_err(error)?),
            &mut std::io::stdout().lock(),
        )
    }

    // verus-boundary afbfb157f607ec289c72f6ff002567931220c4bcdd372dff2166a89890082346 Bind native arguments, environment and streams for the publication command.
    pub fn run_cleanup(args: &[String]) -> Result<(), String> {
        cleanup(args, &mut Github(tempfile::tempdir().map_err(error)?))
    }

    // verus-boundary 0d809fa8c4fc9734919d5765033345965219bc7372655b78fd59bb16d28c7ef5 Project arguments and API fields, initialize Git and bind both delete_then_read calls to the original release or leased reference.
    pub fn cleanup(args: &[String], commands: &mut impl Commands) -> Result<(), String> {
        let [path, repo, prefix, oid] = args else {
            return Err(error(
                "usage: cleanup-created-assets EVENTS REPOSITORY EXPECTED_TAG_PREFIX TARGET_COMMIT",
            ));
        };
        if !valid_cleanup_request(prefix, repo.split_once('/'), oid) {
            return Err(error("invalid cleanup scope"));
        }
        let Some(owned) = read_ownership(Path::new(path), repo, prefix, oid)? else {
            return Ok(());
        };
        let tag = &owned.tag;
        let id = owned.release;
        let pending = match release_by_pending_tag(repo, tag, commands)? {
            Some(row) => Some((
                header(&row, tag)?.0,
                row["target_commitish"] == oid.as_str(),
            )),
            None => None,
        };
        if !cleanup_candidate(id, pending) {
            return Ok(());
        }
        let endpoint = format!("repos/{repo}/releases/{id}");
        let observed = api(commands, "GET", endpoint.clone(), None, true)?;
        let record = observed.as_ref().map(|release| {
            (
                release["id"].as_u64(),
                release["tag_name"] == tag.as_str(),
                release["target_commitish"] == oid.as_str(),
            )
        });
        let outcome = remove_release(id, record, || -> Result<_, String> {
            delete_then_read(
                &mut *commands,
                &endpoint,
                |session, path| {
                    let deleted = api_request(session, "DELETE", path, None)?;
                    Ok((session, deleted.exit))
                },
                |session, path| Ok(api(session, "GET", path.to_owned(), None, true)?.is_some()),
            )
        })?;
        let ref_oid = match tag_after_release(outcome, owned.ref_oid.as_deref()) {
            Ok(Some(value)) => value,
            Ok(None) => return Ok(()),
            Err(exit) => {
                return Err(error(format!(
                    "release {id} still exists after deletion (exit {exit})"
                )));
            }
        };
        let replacement = release_by_pending_tag(repo, tag, commands)?.is_some();
        let ref_endpoint = format!("repos/{repo}/git/ref/tags/{tag}");
        let reference = format!("refs/tags/{tag}");
        let matches_owned = |row: &Value, expected: &str| {
            matches_reference(
                [
                    row["ref"].as_str(),
                    row["object"]["type"].as_str(),
                    row["object"]["sha"].as_str(),
                ],
                expected,
                ref_oid,
            )
        };
        if !inspect_tag(replacement, || -> Result<_, String> {
            Ok(api(commands, "GET", ref_endpoint.clone(), None, true)?
                .as_ref()
                .is_some_and(|row| matches_owned(row, &reference)))
        })? {
            return Ok(());
        }
        let obj = read_api(commands, format!("repos/{repo}/git/tags/{ref_oid}"))?;
        let fields = [
            obj["sha"].as_str(),
            obj["tag"].as_str(),
            obj["object"]["type"].as_str(),
            obj["object"]["sha"].as_str(),
            obj["message"].as_str().map(str::trim_end),
        ];
        let message = format!("Verified assets for GitHub release {id}");
        let result = remove_tag(
            &fields,
            ref_oid,
            tag,
            oid,
            &message,
            || -> Result<_, String> {
                let scratch = tempfile::tempdir().map_err(error)?;
                let scratch = scratch
                    .path()
                    .to_str()
                    .ok_or_else(|| error("non UTF-8 Git directory"))?
                    .to_owned();
                let status = commands.execute(
                    "git",
                    &[
                        "init".into(),
                        "--quiet".into(),
                        "--bare".into(),
                        scratch.clone(),
                    ],
                )?;
                if status.exit != 0 {
                    return Err(error("could not prepare Git ref cleanup"));
                }
                delete_then_read(
                    commands,
                    &reference,
                    |session, reference| {
                        let status = session.execute(
                            "git",
                            &[
                                "-C".into(),
                                scratch,
                                "-c".into(),
                                "credential.helper=".into(),
                                "-c".into(),
                                "credential.helper=!gh auth git-credential".into(),
                                "push".into(),
                                format!("--force-with-lease={reference}:{ref_oid}"),
                                format!("https://github.com/{repo}.git"),
                                format!(":{reference}"),
                            ],
                        )?;
                        Ok((session, status.exit))
                    },
                    |session, reference| {
                        Ok(api(session, "GET", ref_endpoint, None, true)?
                            .as_ref()
                            .is_some_and(|row| matches_owned(row, reference)))
                    },
                )
            },
        )?;
        match result {
            Removal::StillOwned(exit) => Err(error(format!(
                "owned tag still exists after compare-and-swap (exit {exit})"
            ))),
            Removal::Preserve | Removal::Gone => Ok(()),
        }
    }
}
