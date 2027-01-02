//! 本地发布驱动：固定 Git 源、独立检出、有限并发和原生阻塞完成通道。
#[cfg(verus_keep_ghost)]
use super::{delivery, same_content};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{delivery, same_content};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn local_path(value: Option<&str>) -> (out: Result<String,String>)
    ensures match value {
        Some(text) => out matches Ok(path) && path@ == text@,
        None => out matches Err(e) && e@ == "E_RELEASE_LOCAL: non UTF-8 local release path"@,
    },
{
    match value {
        Some(text) => Ok(text.to_string()),
        None => Err("E_RELEASE_LOCAL: non UTF-8 local release path".to_string()),
    }
}

pub(crate) enum ProcessResult { ChildFailure, RetentionFailure, Passed }

pub(crate) fn process_result(exit: i32, engine_failed: bool, retention_failed: bool)
    -> (result: ProcessResult)
    ensures
        (result is ChildFailure) == (exit != 0 || engine_failed),
        (result is RetentionFailure) == (exit == 0 && !engine_failed && retention_failed),
        (result is Passed) == (exit == 0 && !engine_failed && !retention_failed),
{
    if exit != 0 || engine_failed { ProcessResult::ChildFailure }
    else if retention_failed { ProcessResult::RetentionFailure }
    else { ProcessResult::Passed }
}

pub(crate) enum HandoffMember { Directory, File, Unsupported }

pub(crate) fn handoff_member(directory: bool, regular: bool) -> (out: HandoffMember)
    ensures
        (out is Directory) == directory,
        (out is File) == (!directory && regular),
        (out is Unsupported) == (!directory && !regular),
{
    if directory { HandoffMember::Directory }
    else if regular { HandoffMember::File }
    else { HandoffMember::Unsupported }
}

pub(crate) fn handoff_directory(directory: bool) -> (out: Result<(), String>)
    ensures if directory { out == Ok(()) }
        else { out matches Err(e) && e@ == "E_RELEASE_LOCAL: release handoff source is not a regular directory"@ },
{
    if directory { Ok(()) }
    else { Err("E_RELEASE_LOCAL: release handoff source is not a regular directory".to_string()) }
}

pub(crate) open spec fn original_matches(a:(String,u64), b:(String,u64)) -> bool {
    a.0@ == b.0@ && a.1 == b.1
}

/// Compare the observed copy first, then the target and source bytes, then
/// the original source mode. An earlier mismatch must stop further reads.
pub(crate) fn check_handoff<P:Copy,T,S,M>(expected: &(String,u64), actual: &(String,u64),
    target_path:P, source_path:P, mode:u32, target:T, source:S, source_mode:M)
    -> (out:Result<(),String>)
    where T:FnOnce(P)->Result<(String,u64),String>,
        S:FnOnce(P)->Result<(String,u64),String>, M:FnOnce(P)->Result<u32,String>,
    requires
        original_matches(*expected,*actual) ==> target.requires((target_path,)),
        forall|id:(String,u64)| original_matches(*expected,*actual)
            && #[trigger] target.ensures((target_path,),Ok(id)) && original_matches(*expected,id)
            ==> source.requires((source_path,)),
        forall|a:(String,u64),b:(String,u64)| original_matches(*expected,*actual)
            && #[trigger] target.ensures((target_path,),Ok(a)) && original_matches(*expected,a)
            && #[trigger] source.ensures((source_path,),Ok(b)) && original_matches(*expected,b)
            ==> source_mode.requires((source_path,)),
    ensures
        if !original_matches(*expected,*actual) {
            out matches Err(e) && e@ == "E_RELEASE_LOCAL: local release handoff changed during transport"@
        } else {
            (out matches Err(e) && target.ensures((target_path,),Err(e)))
            || exists|a:(String,u64)| #[trigger] target.ensures((target_path,),Ok(a))
                && if !original_matches(*expected,a) {
                    out matches Err(e) && e@ == "E_RELEASE_LOCAL: local release handoff changed during transport"@
                } else {
                    (out matches Err(e) && source.ensures((source_path,),Err(e)))
                    || exists|b:(String,u64)| #[trigger] source.ensures((source_path,),Ok(b))
                        && if !original_matches(*expected,b) {
                            out matches Err(e) && e@ == "E_RELEASE_LOCAL: local release handoff changed during transport"@
                        } else {
                            (out matches Err(e) && source_mode.ensures((source_path,),Err(e)))
                            || exists|now:u32| #[trigger] source_mode.ensures((source_path,),Ok(now))
                                && if now == mode { out == Ok(()) }
                                else { out matches Err(e) && e@ == "E_RELEASE_LOCAL: local release handoff changed during transport"@ }
                        }
                }
        },
{
    if !same_content(&actual.0,actual.1,&expected.0,expected.1) {
        return Err("E_RELEASE_LOCAL: local release handoff changed during transport".to_string());
    }
    let got_target = target(target_path);
    assert(target.ensures((target_path,),got_target));
    let a = got_target?;
    if !same_content(&a.0,a.1,&expected.0,expected.1) {
        return Err("E_RELEASE_LOCAL: local release handoff changed during transport".to_string());
    }
    let got_source = source(source_path);
    assert(source.ensures((source_path,),got_source));
    let b = got_source?;
    if !same_content(&b.0,b.1,&expected.0,expected.1) {
        return Err("E_RELEASE_LOCAL: local release handoff changed during transport".to_string());
    }
    let got_mode = source_mode(source_path);
    assert(source_mode.ensures((source_path,),got_mode));
    let now = got_mode?;
    if now != mode {
        Err("E_RELEASE_LOCAL: local release handoff changed during transport".to_string())
    } else {
        Ok(())
    }
}

/// Local commands have a platform-wide start and a per-command unit cap.
/// The exact platform endpoint gives a distinct error from an overrun.
pub(crate) fn local_budget(unit:u64, platform:u64, elapsed:u64, nanos:u32)
    -> (out:Result<super::execution::Budget,String>)
    requires nanos < 1000000000,
    ensures
        if elapsed * 1000000000int + nanos > platform * 1000000000int {
            out matches Err(e) && e@ == "E_RELEASE_LOCAL: registered local release platform span exceeded"@
        } else if unit == 0 || elapsed * 1000000000int + nanos == platform * 1000000000int {
            out matches Err(e) && e@ == "E_RELEASE_LOCAL: registered local release span exhausted"@
        } else {
            out matches Ok(b) && b.nanos < 1000000000 &&
                b.seconds * 1000000000int + b.nanos == (if unit * 1000000000int < platform * 1000000000int - elapsed * 1000000000int - nanos {
                    unit * 1000000000int
                } else { platform * 1000000000int - elapsed * 1000000000int - nanos })
                && b.ceiling == b.seconds + (if b.nanos > 0 { 1int } else { 0int })
        },
{
    if elapsed > platform || (elapsed == platform && nanos > 0) {
        return Err("E_RELEASE_LOCAL: registered local release platform span exceeded".to_string());
    }
    if elapsed == platform || unit == 0 {
        return Err("E_RELEASE_LOCAL: registered local release span exhausted".to_string());
    }
    let remaining = platform - elapsed;
    let (seconds, fraction) = if nanos == 0 { (remaining,0u32) } else { (remaining-1,1000000000u32-nanos) };
    let (seconds,nanos) = if unit <= seconds { (unit,0u32) } else { (seconds,fraction) };
    let ceiling = seconds + if nanos != 0 { 1 } else { 0 };
    Ok(super::execution::Budget { seconds,nanos,ceiling })
}

/// Preserve the descriptor exclusion ahead of the value observation.
pub(crate) fn local_environment<'a>(key:Option<&'a str>, value:Option<&'a str>, descriptors:&str)
    -> (out:Result<Option<(&'a str,&'a str)>,String>)
    ensures match key {
        None => out matches Err(e) && e@ == "E_RELEASE_LOCAL: non UTF-8 environment name"@,
        Some(k) => if k@ == descriptors@ { out == Ok(None) } else { match value {
            None => out matches Err(e) && e@ == "E_RELEASE_LOCAL: non UTF-8 environment value"@,
            Some(v) => out == Ok(Some((k,v))),
        }},
    },
{
    let Some(k) = key else {
        return Err("E_RELEASE_LOCAL: non UTF-8 environment name".to_string());
    };
    if str::eq(k,descriptors) { return Ok(None); }
    let Some(v) = value else {
        return Err("E_RELEASE_LOCAL: non UTF-8 environment value".to_string());
    };
    Ok(Some((k,v)))
}

/// Keep Local's budget and environment diagnostics ahead of empty argv,
/// then retain the two actual clock observations around the launched child.
pub(crate) fn launch_local<'a,E,T,V,S,R,F>(budget:Result<super::execution::Budget,String>,
    argv:&'a [String], environment:V, started:S, run:R, finished:F)
    -> (out:Result<(u128,T,u128),String>)
    where V:FnOnce()->Result<E,String>, S:FnOnce()->Result<u128,String>,
        R:FnOnce(&'a String,&'a [String],&super::execution::Budget,E)->Result<T,String>,
        F:FnOnce()->Result<u128,String>,
    requires
        budget is Ok ==> environment.requires(()),
        forall|env:E| budget is Ok && argv.len() > 0
            && #[trigger] environment.ensures((),Ok(env)) ==> started.requires(()),
        forall|env:E,tail:&'a [String]| budget is Ok && argv.len() > 0
            && environment.ensures((),Ok(env)) && tail@ == argv@.skip(1)
            ==> #[trigger] run.requires((&argv@[0],tail,&budget.unwrap(),env)),
        forall|env:E,tail:&'a [String],child:T| budget is Ok && argv.len() > 0
            && environment.ensures((),Ok(env)) && tail@ == argv@.skip(1)
            && #[trigger] run.ensures((&argv@[0],tail,&budget.unwrap(),env),Ok(child))
            ==> finished.requires(()),
    ensures match budget {
        Err(e) => out == Err(e),
        Ok(b) => (out matches Err(e) && environment.ensures((),Err(e)))
            || exists|env:E| #[trigger] environment.ensures((),Ok(env)) &&
                if argv.len() == 0 {
                    out matches Err(e) && e@ == "E_RELEASE_LOCAL: empty local release command"@
                } else {
                    (out matches Err(e) && started.ensures((),Err(e)))
                    || exists|from:u128, tail:&'a [String]| #[trigger] started.ensures((),Ok(from))
                        && #[trigger] tail@
                        == argv@.skip(1) && (
                            (out matches Err(e) && run.ensures((&argv@[0],tail,&b,env),Err(e)))
                            || exists|child:T| #[trigger] run.ensures((&argv@[0],tail,&b,env),Ok(child))
                                && match out {
                                    Err(e) => finished.ensures((),Err(e)),
                                    Ok((a,t,z)) => a == from && t == child && finished.ensures((),Ok(z)),
                                })
                },
    },
{
    let budget = budget?;
    let variables = environment()?;
    if argv.len() == 0 {
        return Err("E_RELEASE_LOCAL: empty local release command".to_string());
    }
    let from = started()?;
    let args = vstd::slice::slice_subrange(argv,1,argv.len());
    assert(args@ =~= argv@.skip(1));
    let child = run(&argv[0],args,&budget,variables)?;
    let to = finished()?;
    Ok((from,child,to))
}

/// A stream's write failure keeps the original bytes available. A successful
/// write must still yield its original relative path.
pub(crate) fn local_stream<P,W,T>(relative:Result<P,String>, write:W, text:T)
    -> (out:Result<Result<String,String>,String>)
    where W:FnOnce()->Result<(),String>, T:FnOnce(P)->Result<String,String>,
    requires
        relative is Ok ==> write.requires(()),
        relative is Ok && write.ensures((),Ok::<(),String>(())) ==> text.requires((relative.unwrap(),)),
    ensures match relative {
        Err(e) => out == Err(e),
        Ok(path) => (exists|e:String| #[trigger] write.ensures((),Err(e)) && out == Ok(Err(e)))
            || (write.ensures((),Ok::<(),String>(())) && match out {
                Err(e) => text.ensures((path,),Err(e)),
                Ok(Ok(name)) => text.ensures((path,),Ok(name)),
                Ok(Err(_)) => false,
            }),
    },
{
    let path = relative?;
    assert(relative == Ok(path));
    let written = write();
    assert(write.ensures((),written));
    match written {
        Ok(done) => {
            assert(written == Ok(done));
            assert(done == ());
            assert(write.ensures((),Ok(done)));
            let named = text(path);
            assert(text.ensures((path,),named));
            match named {
                Ok(name) => Ok(Ok(name)),
                Err(e) => Err(e),
            }
        },
        Err(e) => Ok(Err(e)),
    }
}

/// Stdout is retained before stderr. After both observations, record both
/// results and the ordered retention failures before returning the child result.
pub(crate) fn local_streams<'a,S,O>(stdout:&'a [u8],stderr:&'a [u8], observe:O)
    -> (out:Result<((S,S),Vec<String>),String>)
    where O:Fn(&'static str,&'a [u8])->Result<(S,Option<String>),String>,
    requires
        observe.requires(("stdout",stdout)),
        forall|a:S,f:Option<String>| #[trigger] observe.ensures(("stdout",stdout),Ok((a,f)))
                ==> observe.requires(("stderr",stderr)),
    ensures
        (out matches Err(e) && observe.ensures(("stdout",stdout),Err(e)))
        || exists|a:S,f:Option<String>| #[trigger] observe.ensures(("stdout",stdout),Ok((a,f)))
            && ((out matches Err(e) && observe.ensures(("stderr",stderr),Err(e)))
                || exists|b:S,g:Option<String>| #[trigger] observe.ensures(("stderr",stderr),Ok((b,g)))
                    && (out matches Ok(result) && result.0 == (a,b)
                    && result.1@ == (if f is Some { seq![f.unwrap()] } else { Seq::<String>::empty() })
                        + (if g is Some { seq![g.unwrap()] } else { Seq::<String>::empty() }))),
{
    let first = observe("stdout",stdout);
    assert(observe.ensures(("stdout",stdout),first));
    let (a,f) = first?;
    let second = observe("stderr",stderr);
    assert(observe.ensures(("stderr",stderr),second));
    let (b,g) = second?;
    let mut failures = Vec::new();
    if let Some(e) = f { failures.push(e); }
    if let Some(e) = g { failures.push(e); }
    Ok(((a,b),failures))
}

pub(crate) enum LocalProcessFailure<E> {
    Child(i32, Option<E>),
    Retention(Vec<String>),
}

pub(crate) fn complete_local<S,E,T,R>(retained:Result<((S,S),Vec<String>),String>,
    exit:i32, child:Option<E>, stdout:T, record:R)
    -> (out:Result<Result<T,LocalProcessFailure<E>>,String>)
    where R:FnOnce(S,S,&Vec<String>),
    requires retained is Ok ==> {
        let ((a,b),failures) = retained.unwrap();
        record.requires((a,b,&failures))
    },
    ensures match retained {
        Err(e) => out == Err(e),
        Ok(((a,b),failures)) => record.ensures((a,b,&failures),())
            && if exit != 0 || child is Some { out == Ok(Err(LocalProcessFailure::Child(exit,child))) }
            else if failures.len() != 0 { out == Ok(Err(LocalProcessFailure::Retention(failures))) }
            else { out == Ok(Ok(stdout)) },
    },
{
    let ((a,b),failures) = retained?;
    record(a,b,&failures);
    Ok(match process_result(exit,child.is_some(),!failures.is_empty()) {
        ProcessResult::ChildFailure => Err(LocalProcessFailure::Child(exit,child)),
        ProcessResult::RetentionFailure => Err(LocalProcessFailure::Retention(failures)),
        ProcessResult::Passed => Ok(stdout),
    })
}

pub fn worker_slot(index: usize, pending: usize, active: usize, limit: usize) -> (start: bool)
    ensures start == (index < pending && active < limit),
{ index < pending && active < limit }

pub fn accept_child(passed: bool, source: bool, lineage: bool) -> (ok: bool)
    ensures ok == (passed && source && lineage),
{ passed && source && lineage }

/// Parent directory errors stop creation. Only the exclusive final creation grants the output.
pub fn claim_output<E, F>(parents: Result<(), E>, final_directory: F) -> (result: Result<(), E>)
    where F: FnOnce() -> Result<(), E>,
    requires parents.is_ok() ==> final_directory.requires(()),
    ensures match parents {
        Err(error) => result == Err::<(), E>(error),
        Ok(()) => final_directory.ensures((), result),
    },
{
    match parents {
        Ok(()) => final_directory(),
        Err(error) => Err(error),
    }
}

/// Build both Git commands from the same checkout request. Keep the
/// destination independent and the commit pinned even for local clones.
pub(crate) fn checkout_args(git:String, root:String, clone:String, source:&str)
    -> (out:(Vec<String>,Vec<String>))
    ensures out.0.len() == 6, out.1.len() == 4,
        out.0@[0]@ == git@, out.0@[1]@ == "clone"@, out.0@[2]@ == "--no-hardlinks"@,
        out.0@[3]@ == "--no-checkout"@, out.0@[4]@ == root@, out.0@[5]@ == clone@,
        out.1@[0]@ == git@, out.1@[1]@ == "checkout"@,
        out.1@[2]@ == "--detach"@, out.1@[3]@ == source@,
{
    (vec![git.as_str().to_string(),"clone".to_string(),"--no-hardlinks".to_string(),
        "--no-checkout".to_string(),root,clone],
     vec![git,"checkout".to_string(),"--detach".to_string(),source.to_string()])
}

pub(crate) fn stage_handoff<'a,E,F>(name:&'a str, result:Option<&str>, copy:F)
    -> (out:Result<(),E>)
    where F:FnOnce(&'a str)->Result<(),E>,
    requires delivery::text_pair((result,"success")) ==> copy.requires((name,)),
    ensures if delivery::text_pair((result,"success")) { copy.ensures((name,),out) }
        else { out == Ok(()) },
{
    if delivery::text_fields(&[(result,"success")]) { copy(name) } else { Ok(()) }
}

pub(crate) fn child_environment<'a>(run:&'a str, job:&'a str, dependencies:&'a str)
    -> (out:[(&'a str,&'a str);5])
    ensures out[0] == ("CHRONO_RELEASE_LOCAL","1"),
        out[1] == ("CHRONO_RELEASE_RUN",run),
        out[2] == ("CHRONO_RELEASE_ATTEMPT","1"),
        out[3] == ("CHRONO_RELEASE_JOB",job),
        out[4] == ("CHRONO_RELEASE_DEPENDENCIES",dependencies),
{
    [("CHRONO_RELEASE_LOCAL","1"),("CHRONO_RELEASE_RUN",run),
     ("CHRONO_RELEASE_ATTEMPT","1"),("CHRONO_RELEASE_JOB",job),
     ("CHRONO_RELEASE_DEPENDENCIES",dependencies)]
}

/// Only collection writes dependency metadata. A failed write leaves
/// no executable request for the caller.
pub(crate) fn write_dependencies<E,F>(collect:bool, metadata:F) -> (out:Result<(),E>)
    where F:FnOnce()->Result<(),E>,
    requires collect ==> metadata.requires(()),
    ensures if collect { metadata.ensures((),out) } else { out == Ok(()) },
{
    if collect { metadata() } else { Ok(()) }
}

pub(crate) fn child_command(program:String, root:String, output:String, job:&str, collect:bool)
    -> (args:Vec<String>)
    ensures args.len() == (if collect { 4int } else { 5int }),
        args@[0]@ == program@ && args@[1]@ == root@ && args@[2]@ == output@,
        if collect { args@[3]@ == "--collect"@ }
        else { args@[3]@ == "--unit"@ && args@[4]@ == job@ },
{
    let mut args = vec![program,root,output];
    if collect {
        args.push("--collect".to_string());
    } else {
        args.push("--unit".to_string());
        args.push(job.to_string());
    }
    args
}

/// Exact lineage forbids additional fields as well as wrong or missing ones.
pub(crate) fn child_receipt(status:Option<&str>, commit:Option<&str>,
    fields:&[Option<&str>;4], count:Option<usize>, source:&str, run:&str, job:&str) -> (ok:bool)
    ensures ok == (delivery::text_pair((status,"passed")) && delivery::text_pair((commit,source))
        && count == Some(4usize) && delivery::text_pair((fields[0],"local"))
        && delivery::text_pair((fields[1],run)) && delivery::text_pair((fields[2],"1"))
        && delivery::text_pair((fields[3],job))),
{
    accept_child(delivery::text_fields(&[(status,"passed")]),delivery::text_fields(&[(commit,source)]),
        count == Some(4usize) && delivery::text_fields(&[
            (fields[0],"local"),(fields[1],run),(fields[2],"1"),(fields[3],job)]))
}

/// Keep the original failure and failed checkout together. Cleanup errors
/// supplement a successful result without changing the receipt it published.
pub(crate) fn finish_child<T,E,F,G>(outcome:Result<T,E>, remove:F, present:G)
    -> (out:Result<(T,Result<(),E>),(E,bool)>)
    where F:FnOnce()->Result<(),E>, G:FnOnce()->bool,
    requires outcome is Ok ==> remove.requires(()),
        outcome is Err ==> present.requires(()),
    ensures match out {
        Ok((value,cleanup)) => outcome == Ok(value) && remove.ensures((),cleanup),
        Err((error,retain)) => outcome == Err(error) && present.ensures((),retain),
    },
{
    match outcome {
        Ok(value) => Ok((value,remove())),
        Err(error) => Err((error,present())),
    }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, no_symlink_parents};
#[cfg(not(verus_keep_ghost))]
use crate::observed::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use crate::{
    execution::Environment,
    recipe::{Loaded, Scope},
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs::{self, OpenOptions},
    io::Write,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    sync::mpsc,
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9ee4eb6aad25af288be566aa724688692900a71f844419a87969598a1c18ce8d Format a local execution error.
fn error(value: impl std::fmt::Display) -> String {
    format!("E_RELEASE_LOCAL: {value}")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e5de7765698f835244c9af1e3edc0158151f56c3a6460823b04f30a2aed37825 Read text from the local process configuration.
fn text(path: &Path) -> Result<String, String> {
    local_path(path.to_str())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fe05d44c901d3eb90d70da264e640b8d432a1635c056440701168f7f7a8f9e34 Read the clock to timestamp local execution.
fn timestamp() -> Result<u128, String> {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|v| v.as_nanos())
        .map_err(error)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1abec28135d769d4f86203fc33828668e9a55b67c038340cd5936e4618af274e Persist the local execution report.
fn write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    super::execution::persist_file(
        path,
        path.parent(),
        |parent| fs::create_dir_all(parent).map_err(error),
        |path| {
            OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(path)
                .map_err(error)
        },
        |mut file| {
            file.write_all(bytes)
                .and_then(|()| file.flush())
                .map_err(error)
        },
    )
}

/// 只运输本次实际产生的普通文件；复制原字节、权限并核对原始摘要。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1d4de9c36e4b36f720f6944748e6a07748b933d461e6d36a746a7a0a2132671a Copy filesystem entries into the local handoff directory.
fn copy_tree(source: &Path, target: &Path) -> Result<(), String> {
    let metadata = fs::symlink_metadata(source).map_err(error)?;
    handoff_directory(metadata.is_dir())?;
    fs::create_dir(target).map_err(error)?;
    let mut entries = fs::read_dir(source)
        .map_err(error)?
        .collect::<Result<Vec<_>, _>>()
        .map_err(error)?;
    entries.sort_by_key(|entry| entry.file_name());
    crate::recipe::check_rows(&entries, |_, entry| {
        let source = entry.path();
        let target = target.join(entry.file_name());
        let metadata = fs::symlink_metadata(&source).map_err(error)?;
        match handoff_member(metadata.is_dir(), metadata.is_file()) {
            HandoffMember::Directory => copy_tree(&source, &target)?,
            HandoffMember::File => {
                let expected = file_identity(&source)?;
                let input = fs::File::open(&source).map_err(error)?;
                let mut output = OpenOptions::new()
                    .create_new(true)
                    .write(true)
                    .open(&target)
                    .map_err(error)?;
                let actual = crate::files::copy_hashed(input, &mut output)?;
                output.flush().map_err(error)?;
                fs::set_permissions(&target, metadata.permissions()).map_err(error)?;
                check_handoff(
                    &expected,
                    &actual,
                    &target,
                    &source,
                    metadata.permissions().mode(),
                    |path| file_identity(path),
                    |path| file_identity(path),
                    |path| Ok(fs::metadata(path).map_err(error)?.permissions().mode()),
                )?;
            }
            HandoffMember::Unsupported => {
                return Err(error(
                    "release handoff contains a link or non-regular member",
                ));
            }
        }
        Ok(())
    })
}

#[cfg(not(verus_keep_ghost))]
struct Driver<'a> {
    root: PathBuf,
    output: PathBuf,
    git: PathBuf,
    executable: PathBuf,
    environment: Environment,
    loaded: &'a Loaded,
    source: String,
    run_id: String,
    started: Instant,
}

#[cfg(not(verus_keep_ghost))]
impl Driver<'_> {
    // verus-boundary 462416a34c1bc3a6c90c5dc332f1ac74c3be01c8e3e1942e7117e02416019594 Launch the local child and record its streams and exit.
    fn process(
        &self,
        root: &Path,
        logs: &Path,
        records: &mut Vec<Value>,
        argv: Vec<String>,
        environment: &Environment,
    ) -> Result<Vec<u8>, String> {
        let elapsed = self.started.elapsed();
        let (started, (observed, timeout_ns, output_limit_bytes), finished) = launch_local(
            local_budget(
                self.loaded.recipe.limits.unit_seconds,
                self.loaded.recipe.limits.platform_seconds,
                elapsed.as_secs(),
                elapsed.subsec_nanos(),
            ),
            &argv,
            || {
                environment
                    .iter()
                    .filter_map(|(key, value)| {
                        local_environment(
                            key.to_str(),
                            value.to_str(),
                            crate::observed::DESCRIPTORS,
                        )
                        .map(|entry| entry.map(|(key, value)| (key.to_owned(), value.to_owned())))
                        .transpose()
                    })
                    .collect()
            },
            timestamp,
            |program, args, budget, env| {
                let timeout = Duration::new(budget.seconds, budget.nanos);
                let spec = CommandSpec {
                    program: program.clone(),
                    args: args.to_vec(),
                    env,
                    timeout_seconds: budget.ceiling,
                    output_limit_bytes: crate::observed::MAX_OUTPUT_BYTES,
                };
                let observed = crate::observed::run_process_observed_for(
                    root,
                    &spec,
                    &[],
                    &file_identity(Path::new(program))?.0,
                    timeout,
                )?;
                Ok((observed, timeout.as_nanos(), spec.output_limit_bytes))
            },
            timestamp,
        )?;
        let index = records.len();
        let mut record = json!({"argv":observed.argv,"cwd":observed.cwd,"pid":observed.child_pid,"launcher_pid":observed.launcher_pid,"executable":observed.executable,"sha256":observed.sha256,"environment_digest":observed.environment_digest,"started_ns":started,"finished_ns":finished,"exit_code":observed.exit_code,"failure":observed.failure,"timeout_ns":timeout_ns,"output_limit_bytes":output_limit_bytes});
        let retained = local_streams(
            &observed.stdout_bytes,
            &observed.stderr_bytes,
            |stream, bytes| {
                let path = logs.join(format!("{index}.{stream}"));
                let mut declaration =
                    json!({"size":bytes.len(),"sha256":crate::files::sha256(bytes)});
                let failure = match local_stream(
                    path.strip_prefix(&self.output).map_err(error),
                    || write(&path, bytes),
                    text,
                )? {
                    Ok(relative) => {
                        declaration["path"] = json!(relative);
                        None
                    }
                    Err(failure) => {
                        declaration["status"] = json!("unavailable");
                        declaration["bytes"] = json!(bytes);
                        Some(failure)
                    }
                };
                Ok((declaration, failure))
            },
        );
        match complete_local(
            retained,
            observed.exit_code,
            observed.failure,
            observed.stdout_bytes,
            |stdout, stderr, failures| {
                record["stdout"] = stdout;
                record["stderr"] = stderr;
                record["retention_failures"] = json!(failures);
                records.push(record);
            },
        )? {
            Err(LocalProcessFailure::Child(exit, failure)) => Err(error(format!(
                "original local release process failed: exit {}, {:?}",
                exit, failure
            ))),
            Err(LocalProcessFailure::Retention(failures)) => Err(error(failures.join("; "))),
            Ok(stdout) => Ok(stdout),
        }
    }

    // verus-boundary 6db38b24a3a47ca3ce00e446031674f43dcf21e9001173ac613e0bea0576d56f Supply paths and JSON fields for checkout_args, stage_handoff, child_environment, write_dependencies, child_command and child_receipt. Record processes and apply finish_child to the owned checkout.
    fn invoke(&self, id: &str, dependencies: Value, collect: bool) -> Value {
        let clone = self.output.join("roots").join(id);
        let logs = self.output.join("driver-processes").join(id);
        let handoff = self.output.join("units").join(id);
        let mut records = Vec::new();
        let outcome = (|| -> Result<Value, String> {
            fs::create_dir_all(clone.parent().ok_or_else(|| error("clone parent"))?)
                .map_err(error)?;
            let (copy, detach) = checkout_args(
                text(&self.git)?,
                text(&self.root)?,
                text(&clone)?,
                &self.source,
            );
            self.process(&self.root, &logs, &mut records, copy, &self.environment)?;
            self.process(&clone, &logs, &mut records, detach, &self.environment)?;
            let rows = dependencies
                .as_object()
                .ok_or_else(|| error("dependency outcomes are not an object"))?
                .iter()
                .collect::<Vec<_>>();
            crate::recipe::check_rows(&rows, |_, &(need, dependency)| {
                stage_handoff(need, dependency["result"].as_str(), |need| {
                    let destination =
                        no_symlink_parents(&clone, self.loaded.unit(need)?.handoff())?;
                    fs::create_dir_all(
                        destination
                            .parent()
                            .ok_or_else(|| error("handoff parent"))?,
                    )
                    .map_err(error)?;
                    copy_tree(&self.output.join("units").join(need), &destination)
                })
            })?;
            let mut environment = self.environment.clone();
            let serialized = dependencies.to_string();
            for (name, value) in child_environment(&self.run_id, id, &serialized) {
                environment.insert(name.into(), value.into());
            }
            write_dependencies(collect, || {
                write(
                    &no_symlink_parents(&clone, &self.loaded.recipe.collector.dependency_metadata)?,
                    serialized.as_bytes(),
                )
            })?;
            let argv = child_command(
                text(&self.executable)?,
                text(&clone)?,
                text(&handoff)?,
                id,
                collect,
            );
            self.process(&clone, &logs, &mut records, argv, &environment)?;
            let raw = fs::read(handoff.join("receipt.json")).map_err(error)?;
            let receipt = crate::codec::json(&raw)?;
            let lineage = &receipt["lineage"];
            if !child_receipt(
                receipt["status"].as_str(),
                receipt["context"]["source_commit"].as_str(),
                &[
                    lineage["kind"].as_str(),
                    lineage["run_id"].as_str(),
                    lineage["attempt"].as_str(),
                    lineage["job"].as_str(),
                ],
                lineage.as_object().map(|fields| fields.len()),
                &self.source,
                &self.run_id,
                id,
            ) {
                return Err(error(
                    "local child has no matching passing original receipt",
                ));
            }
            Ok(json!({"artifact_id":crate::files::sha256(&raw),"run_id":self.run_id,"attempt":"1"}))
        })();
        match finish_child(
            outcome,
            || fs::remove_dir_all(&clone).map_err(|e| e.to_string()),
            || clone.exists(),
        ) {
            Ok((outputs, cleanup)) => {
                let mut result = json!({"result":"success","outputs":outputs,"processes":records});
                if let Err(failure) = cleanup {
                    result["cleanup_error"] = json!(failure);
                }
                result
            }
            Err((failure, retain)) => {
                let mut result =
                    json!({"result":"failure","outputs":{},"processes":records,"error":failure});
                if retain {
                    result["retained_root"] = json!(clone);
                }
                result
            }
        }
    }

    // verus-boundary 434b08e1731770b9eb70e9a2625cbbea609b86b2650404574588e7a1b1d86833 Wait on native worker handles and launch eligible units within worker_slot.
    fn units(&self, outcomes: &mut BTreeMap<String, Value>) -> Result<(), String> {
        thread::scope(|scope| {
            let (sender, receiver) = mpsc::channel();
            let mut running = BTreeMap::new();
            let mut pending = self.loaded.recipe.units.iter().collect::<Vec<_>>();
            while !pending.is_empty() || !running.is_empty() {
                let mut index = 0;
                while worker_slot(
                    index,
                    pending.len(),
                    running.len(),
                    self.loaded.recipe.local_workers,
                ) {
                    let unit = pending[index];
                    if !unit.needs().iter().all(|need| outcomes.contains_key(need)) {
                        index += 1;
                        continue;
                    }
                    let id = unit.id().to_owned();
                    let dependencies=unit.needs().iter().map(|need|(need.clone(),json!({"result":outcomes[need]["result"],"outputs":outcomes[need]["outputs"]}))).collect::<BTreeMap<_,_>>();
                    let sender = sender.clone();
                    let expected = id.clone();
                    let handle=scope.spawn(move || {
                        let result=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||self.invoke(&id,json!(dependencies),false)));
                        let result=result.unwrap_or_else(|_|json!({"result":"failure","outputs":{},"error":"local release worker panicked; original process outcome is unknown"}));
                        let _=sender.send((id,result));
                    });
                    running.insert(expected, handle);
                    pending.remove(index);
                }
                if running.is_empty() {
                    return Err(error("local release has no ready registered unit"));
                }
                let (id, result) = receiver.recv().map_err(error)?;
                let handle = running
                    .remove(&id)
                    .ok_or_else(|| error("completion names a different local release unit"))?;
                handle
                    .join()
                    .map_err(|_| error("local release completion worker panicked"))?;
                outcomes.insert(id, result);
            }
            Ok(())
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c9a9b06ab39932a68d7a5fcc3c88b07942cf2c102874e40ba04e8717fd619f9 Create the local output directory on disk.
pub fn create_output(output: &Path) -> Result<(), String> {
    let parent = output
        .parent()
        .ok_or_else(|| error("missing release output parent"))?;
    claim_output(fs::create_dir_all(parent).map_err(error), || {
        fs::create_dir(output).map_err(|failure| match failure.kind() {
            std::io::ErrorKind::AlreadyExists => error("release output already exists"),
            _ => error(failure),
        })
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0acc584ddea34578085076462262726756eaa1133a6bdaabc566750ca04ac4ac Read the working tree, execute local units and persist the driver result.
pub fn run(root: &Path, output: &Path, environment: Environment) -> Result<i32, String> {
    let root = fs::canonicalize(root).map_err(error)?;
    let loaded = Loaded::load(&root)?;
    match fs::symlink_metadata(output) {
        Ok(_) => return Err(error("release output already exists")),
        Err(failure) if failure.kind() == std::io::ErrorKind::NotFound => {}
        Err(failure) => return Err(error(failure)),
    }
    let output = if output.is_absolute() {
        output.to_owned()
    } else {
        std::env::current_dir().map_err(error)?.join(output)
    };
    let git = loaded.tools(&root, Scope::Collect)?["git"].clone();
    let executable = std::env::current_exe().map_err(error)?;
    // 验证前不创建输出；引导命令也使用同一所有者等待原进程和后代。
    let env = environment
        .iter()
        .filter(|(key, _)| key.as_os_str() != std::ffi::OsStr::new(crate::observed::DESCRIPTORS))
        .map(|(key, value)| {
            Ok((
                key.to_str()
                    .ok_or_else(|| error("non UTF-8 environment name"))?
                    .to_owned(),
                value
                    .to_str()
                    .ok_or_else(|| error("non UTF-8 environment value"))?
                    .to_owned(),
            ))
        })
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let mut source_observations = Vec::new();
    let mut observe = |args: &[&str]| -> Result<Vec<u8>, String> {
        let command = CommandSpec {
            program: text(&git)?,
            args: args.iter().map(|s| (*s).to_owned()).collect(),
            env: env.clone(),
            timeout_seconds: loaded.recipe.limits.unit_seconds,
            output_limit_bytes: crate::observed::MAX_OUTPUT_BYTES,
        };
        let process =
            crate::observed::run_process_observed(&root, &command, &[], &file_identity(&git)?.0)?;
        source_observations.push(json!({"argv":process.argv,"cwd":process.cwd,"pid":process.child_pid,"sha256":process.sha256,"environment_digest":process.environment_digest,"exit_code":process.exit_code,"failure":process.failure,"stdout":{"bytes":process.stdout_bytes,"sha256":process.stdout_sha256},"stderr":{"bytes":process.stderr_bytes,"sha256":process.stderr_sha256}}));
        if !crate::verified_recipe::passed(Some(process.exit_code), process.failure.is_some()) {
            return Err(error(format!(
                "source observation failed: {} {:?}, original stdout {:?}, original stderr {:?}",
                process.exit_code, process.failure, process.stdout_bytes, process.stderr_bytes
            )));
        }
        Ok(process.stdout_bytes)
    };
    let source = String::from_utf8(observe(&["rev-parse", "HEAD"])?)
        .map_err(error)?
        .trim()
        .to_owned();
    if !crate::verified_recipe::delivery::valid_release_oid(source.as_bytes())
        || !observe(&["status", "--porcelain", "--untracked-files=normal"])?.is_empty()
    {
        return Err(error("local release requires a fixed clean candidate"));
    }
    create_output(&output)?;
    let started_ns = timestamp()?;
    let driver = Driver {
        root,
        output: output.clone(),
        git,
        executable,
        environment,
        loaded: &loaded,
        source,
        run_id: format!("{}-{started_ns}", std::process::id()),
        started: Instant::now(),
    };
    let mut outcomes = BTreeMap::new();
    let outcome = (|| -> Result<(), String> {
        driver.units(&mut outcomes)?;
        let dependencies = outcomes
            .iter()
            .map(|(id, result)| {
                (
                    id.clone(),
                    json!({"result":result["result"],"outputs":result["outputs"]}),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let id = &loaded.recipe.collector.id;
        let result = driver.invoke(id, json!(dependencies), true);
        let passed = result["result"] == "success";
        outcomes.insert(id.clone(), result);
        if !passed {
            return Err(error(
                "local release collector failed; inspect original unit and driver reports",
            ));
        }
        let accepted = output.join("units").join(id);
        for entry in fs::read_dir(&accepted).map_err(error)? {
            let entry = entry.map_err(error)?;
            let target = output.join(entry.file_name());
            match fs::symlink_metadata(&target) {
                Ok(_) => {
                    return Err(error(
                        "local release publication would replace an existing member",
                    ));
                }
                Err(failure) if failure.kind() == std::io::ErrorKind::NotFound => {}
                Err(failure) => return Err(error(failure)),
            }
            fs::rename(entry.path(), target).map_err(error)?;
        }
        fs::remove_dir(&accepted).map_err(error)?;
        Ok(())
    })();
    let metadata = json!({"schema":"chrono-release-local/v1","source_commit":driver.source,"run_id":driver.run_id,"started_ns":started_ns,"finished_ns":timestamp()?,"status":if outcome.is_ok() {"passed"} else {"failed"},"units":outcomes,"source_observations":source_observations,"driver_tools":{"git":{"path":driver.git,"sha256":file_identity(&driver.git)?.0},"producer":{"path":driver.executable,"sha256":file_identity(&driver.executable)?.0}},"output_limit_bytes":crate::observed::MAX_OUTPUT_BYTES,"error":outcome.as_ref().err()});
    write(
        &output.join("local.json"),
        &serde_json::to_vec_pretty(&metadata).map_err(error)?,
    )?;
    Ok(if outcome.is_ok() { 0 } else { 2 })
}
