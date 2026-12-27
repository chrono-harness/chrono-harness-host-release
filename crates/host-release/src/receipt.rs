//! 发布回执的消费边界：当前结果选原生产者，再核原始字节与实际操作。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
use vstd::hash_map::StringHashMap;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::recipe::check_rows;
#[cfg(verus_keep_ghost)]
use super::{
    DependencyResult, delivery, execution, producer_lineage,
    recipe::{StageRow, Unit},
    same_text, selected_producer, staging, template_plan, transport,
};
#[cfg(verus_keep_ghost)]
use super::{bootstrap::SourceObservation, frontend};
#[cfg(not(verus_keep_ghost))]
use crate::recipe::check_rows;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{
    DependencyResult, delivery, execution, producer_lineage, same_text, selected_producer,
    template_plan,
};
#[cfg(not(verus_keep_ghost))]
use crate::{bootstrap::SourceObservation, frontend};

verus! {
/// Only the selected build may supply an executable. Preserve a reader
/// failure before considering any fields in the returned receipt.
pub(crate) fn read_build<'a,T,R>(unit:&'a Unit, read:R) -> (out:Result<(&'a str,T),String>)
    where R:FnOnce(&'a Unit)->Result<T,String>,
    requires unit is Build ==> read.requires((unit,)),
    ensures match unit {
        Unit::Build { asset,.. } => match out {
            Err(e) => read.ensures((unit,),Err(e)),
            Ok(pair) => pair.0@ == asset@ && read.ensures((unit,),Ok(pair.1)),
        },
        _ => out matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected executable producer is not a build unit"@,
    },
{
    let Some(asset) = unit.asset() else {
        return Err("E_RELEASE_RECEIPT: selected executable producer is not a build unit".to_string());
    };
    Ok((asset,read(unit)?))
}

pub(crate) struct BuildMember<'a> {
    pub count: usize,
    pub key: Option<&'a str>,
    pub path: Option<&'a str>,
    // The registered source is file.path. The receipt path is untrusted.
    pub file: StagedFile<'a>,
    pub archive: Option<&'a str>,
    pub digest: Option<&'a str>,
    pub size: Option<u64>,
}

pub(crate) open spec fn member_error(asset:&str,m:BuildMember) -> Option<&'static str> {
    if m.count != 1 || !delivery::text_pair((m.key,asset))
        || !delivery::text_pair((m.path,m.file.path)) || !m.file.clear {
        Some("E_RELEASE_RECEIPT: build asset membership/path differs")
    } else if transport::identity_error(m.file.digest,m.file.size,m.file.mode).is_some() {
        transport::identity_error(m.file.digest,m.file.size,m.file.mode)
    } else if !delivery::text_pair((m.archive,"executable.tar")) {
        Some("E_RELEASE_RECEIPT: invalid executable transport declaration")
    } else if m.digest.is_none() || m.digest.unwrap()@.len() == 0 {
        Some("E_RELEASE_RECEIPT: missing sha256")
    } else if m.digest.unwrap().spec_bytes().len() != 64
        || !delivery::lower_hex(m.digest.unwrap().spec_bytes()) {
        Some("E_RELEASE_RECEIPT: invalid executable transport declaration")
    } else if m.size.is_none() {
        Some("E_RELEASE_RECEIPT: missing executable archive size")
    } else { None }
}

pub(crate) open spec fn declared_pair(m:BuildMember, a:transport::ArchiveIdentity,
    e:transport::ExecutableIdentity) -> bool
{
    a.sha256@ == m.digest.unwrap()@ && Some(a.size) == m.size
        && e.sha256@ == m.file.digest.unwrap()@ && Some(e.size) == m.file.size
        && Some(e.mode as u64) == m.file.mode
}

/// The fixed archive name takes precedence over a missing digest. File
/// lookup and installation require both declarations, in the selected root.
pub(crate) fn import_member<'a,P,L,C>(asset:&str, member:Option<BuildMember<'a>>, locate:L, copy:C)
    -> (out:Result<(),String>)
    where L:FnOnce(&'static str)->Result<P,String>,
          C:FnOnce(P,transport::ArchiveIdentity,transport::ExecutableIdentity,&'a str)->Result<(),String>,
    requires member matches Some(m) && member_error(asset,m).is_none()
            ==> locate.requires(("executable.tar",)),
        forall|m:BuildMember<'a>,p:P,a:transport::ArchiveIdentity,e:transport::ExecutableIdentity|
            member == Some(m) && member_error(asset,m).is_none() && #[trigger] declared_pair(m,a,e)
            && #[trigger] locate.ensures(("executable.tar",),Ok(p)) ==> copy.requires((p,a,e,m.file.path)),
    ensures match member {
        None => out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing build asset identities"@,
        Some(m) => match member_error(asset,m) {
            Some(reason) => out matches Err(e) && e@ == reason@,
            None => (out matches Err(err) && locate.ensures(("executable.tar",),Err(err)))
                || exists|p:P,a:transport::ArchiveIdentity,e:transport::ExecutableIdentity|
                    #[trigger] locate.ensures(("executable.tar",),Ok(p)) && #[trigger] declared_pair(m,a,e)
                    && copy.ensures((p,a,e,m.file.path),out),
        },
    },
{
    let Some(m) = member else {
        return Err("E_RELEASE_RECEIPT: missing build asset identities".to_string());
    };
    if m.count != 1 || !delivery::text_fields(&[(m.key,asset)])
        || !staging::selected_source(m.path,m.file.path,m.file.clear) {
        return Err("E_RELEASE_RECEIPT: build asset membership/path differs".to_string());
    }
    let executable = transport::decode_executable(m.file.digest,m.file.size,m.file.mode)?;
    if !delivery::text_fields(&[(m.archive,"executable.tar")]) {
        return Err("E_RELEASE_RECEIPT: invalid executable transport declaration".to_string());
    }
    let hash = match m.digest {
        Some(h) if !h.is_empty() => h,
        _ => return Err("E_RELEASE_RECEIPT: missing sha256".to_string()),
    };
    if !delivery::valid_digest(hash) {
        return Err("E_RELEASE_RECEIPT: invalid executable transport declaration".to_string());
    }
    let Some(size) = m.size else {
        return Err("E_RELEASE_RECEIPT: missing executable archive size".to_string());
    };
    let archive = transport::ArchiveIdentity { sha256:hash.to_string(), size };
    assert(declared_pair(m,archive,executable));
    let path = locate("executable.tar")?;
    copy(path,archive,executable,m.file.path)
}

/// Needs and receipt reading must apply the same rule. An artifact id in a
/// local selection is a content digest; only a GitHub id has decimal syntax.
pub(crate) fn compatible(result: &DependencyResult, selected: &str, parent: &str,
    attempt: u64, current: u64, artifact: &str, github: bool) -> (ok: bool)
    ensures ok == (result is Success && selected@ == parent@ && selected@.len() > 0
        && 0 < attempt <= current && artifact@.len() > 0
        && (!github || (artifact.spec_bytes().len() > 0 && forall|i:int|
            0 <= i < artifact.spec_bytes().len() ==> 48 <= #[trigger] artifact.spec_bytes()[i] <= 57))),
{
    selected_producer(result,selected,parent,attempt,current,artifact)
        && (!github || decimal(artifact))
}

pub(crate) fn original_digest(github: bool, artifact: &str, digest: &str) -> (ok: bool)
    ensures ok == (github || artifact@ == digest@),
{ github || same_text(artifact,digest) }

pub(crate) struct Producer<'a> {
    pub job: &'a str,
    pub run: &'a str,
    pub attempt: u64,
    pub github: bool,
}

pub(crate) open spec fn original_failure(actual: &Producer, selected: &Producer,
    start: Option<u64>, finish: Option<u64>, seconds: u64) -> Option<&'static str>
{
    if actual.github != selected.github || actual.job@ != selected.job@ || actual.job@.len() == 0
        || actual.run@ != selected.run@ || actual.run@.len() == 0
        || actual.attempt == 0 || actual.attempt != selected.attempt {
        Some("E_RELEASE_RECEIPT: selected artifact lineage mismatch")
    } else if start.is_none() || start == Some(0u64) {
        Some("E_RELEASE_RECEIPT: missing original unit start")
    } else if finish.is_none() {
        Some("E_RELEASE_RECEIPT: missing original unit finish")
    } else if finish.unwrap() < start.unwrap()
        || finish.unwrap() as int - start.unwrap() as int > seconds as int * 1000000000 {
        Some("E_RELEASE_RECEIPT: original unit timing exceeds registered bound")
    } else { None }
}

pub(crate) fn original_error(actual: &Producer, selected: &Producer, start: Option<u64>,
    finish: Option<u64>, seconds: u64) -> (out: Option<&'static str>)
    ensures out == original_failure(actual,selected,start,finish,seconds),
{
    if actual.github != selected.github || !producer_lineage(actual.job,selected.job,
        actual.run,selected.run,actual.attempt,selected.attempt) {
        return Some("E_RELEASE_RECEIPT: selected artifact lineage mismatch");
    }
    let start = match start {
        Some(n) if n > 0 => n,
        _ => return Some("E_RELEASE_RECEIPT: missing original unit start"),
    };
    let Some(finish) = finish else { return Some("E_RELEASE_RECEIPT: missing original unit finish"); };
    if !delivery::span_within_limit(delivery::elapsed_ns(start,finish), seconds) {
        return Some("E_RELEASE_RECEIPT: original unit timing exceeds registered bound");
    }
    None
}

/// The exit and the two retained files belong to the same process row.
/// File lookup, decoding and digest calculation stay at the native boundary.
#[verifier::prophetic]
pub(crate) open spec fn checked_row<'a,T,E,R>(row: &'a T, exit: E, read: R, out: Result<(),String>) -> bool
    where E: Fn(&'a T) -> Option<i64>, R: Fn(&'a T,&'static str) -> Result<(),String>
{
    (out matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected receipt contains original process failure"@
        && exists|code:Option<i64>| #[trigger] exit.ensures((row,),code) && code != Some(0i64))
    || (exit.ensures((row,),Some(0i64))
        && ((out.is_err() && read.ensures((row,"stdout"),out))
            || (read.ensures((row,"stdout"),Ok(())) && read.ensures((row,"stderr"),out))))
}

fn check_row<'a,T,E,R>(row: &'a T, exit: &E, read: &R) -> (out: Result<(),String>)
    where E: Fn(&'a T) -> Option<i64>, R: Fn(&'a T,&'static str) -> Result<(),String>
    requires exit.requires((row,)), read.requires((row,"stdout")), read.requires((row,"stderr")),
    ensures checked_row(row,*exit,*read,out),
{
    let code = exit(row);
    if code != Some(0) {
        assert(exit.ensures((row,),code));
        return Err("E_RELEASE_RECEIPT: selected receipt contains original process failure".to_string());
    }
    read(row,"stdout")?;
    read(row,"stderr")
}

#[verifier::prophetic]
pub(crate) open spec fn original_prefix<'a,T,E,R>(rows: &'a [T], exit: E, read: R, n: int) -> bool
    where E: Fn(&'a T) -> Option<i64>, R: Fn(&'a T,&'static str) -> Result<(),String>
{
    0 <= n <= rows.len() && forall|i:int| 0 <= i < n ==> checked_row(&rows[i],exit,read,Ok(()))
}

/// The first bad row follows a fully checked prefix. Never group all exit
/// statuses ahead of the streams: that could hide an earlier damaged file.
pub(crate) fn check_originals<'a,T,E,R>(rows: &'a [T], exit: E, read: R) -> (out: Result<(),String>)
    where E: Fn(&'a T) -> Option<i64>, R: Fn(&'a T,&'static str) -> Result<(),String>
    requires
        forall|i:int| 0 <= i < rows.len() ==> #[trigger] exit.requires((&rows[i],)),
        forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],"stdout")),
        forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],"stderr")),
    ensures
        rows.len() == 0 ==> (out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original processes"@),
        out.is_ok() ==> rows.len() > 0 && original_prefix(rows,exit,read,rows.len() as int),
        rows.len() > 0 && out.is_err() ==> exists|i:int| 0 <= i < rows.len()
            && #[trigger] original_prefix(rows,exit,read,i) && checked_row(&rows[i],exit,read,out),
{
    if rows.len() == 0 { return Err("E_RELEASE_RECEIPT: missing original processes".to_string()); }
    let mut i = 0;
    while i < rows.len()
        invariant rows.len() > 0, i <= rows.len(), original_prefix(rows,exit,read,i as int),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] exit.requires((&rows[j],)),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] read.requires((&rows[j],"stdout")),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] read.requires((&rows[j],"stderr")),
        decreases rows.len() - i,
    {
        check_row(&rows[i], &exit, &read)?;
        i += 1;
    }
    Ok(())
}

/// Check the original clock, process rows, retained dependencies and actual
/// invocation in that order. Only a fully checked unit can reach the collector.
pub(crate) fn check_record<'a,T,E,R,D,A>(actual: &Producer, selected: &Producer,
    start: Option<u64>, finish: Option<u64>, seconds: u64, rows: &'a [T],
    exit: E, read: R, dependencies: D, invocation: A) -> (out: Result<(),String>)
    where E: Fn(&'a T) -> Option<i64>, R: Fn(&'a T,&'static str) -> Result<(),String>,
        D: FnOnce() -> Result<(),String>, A: FnOnce() -> Result<(),String>
    requires
        forall|i:int| 0 <= i < rows.len() ==> #[trigger] exit.requires((&rows[i],)),
        forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],"stdout")),
        forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],"stderr")),
        original_failure(actual,selected,start,finish,seconds).is_none() && rows.len() > 0
            && original_prefix(rows,exit,read,rows.len() as int) ==> dependencies.requires(()),
        original_failure(actual,selected,start,finish,seconds).is_none() && rows.len() > 0
            && original_prefix(rows,exit,read,rows.len() as int)
            && dependencies.ensures((),Ok(())) ==> invocation.requires(()),
    ensures match original_failure(actual,selected,start,finish,seconds) {
        Some(reason) => out matches Err(e) && e@ == reason@,
        None => if rows.len() == 0 {
            out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original processes"@
        } else {
            (out.is_err() && exists|i:int| 0 <= i < rows.len()
                && #[trigger] original_prefix(rows,exit,read,i) && checked_row(&rows[i],exit,read,out))
            || (original_prefix(rows,exit,read,rows.len() as int)
                && ((out.is_err() && dependencies.ensures((),out))
                   || (dependencies.ensures((),Ok(())) && invocation.ensures((),out))))
        },
    },
{
    if let Some(reason) = original_error(actual,selected,start,finish,seconds) {
        return Err(reason.to_string());
    }
    check_originals(rows,exit,read)?;
    dependencies()?;
    invocation()
}

pub(crate) open spec fn source_error(commit:Option<&str>, tree:Option<&str>) -> Option<&'static str> {
    if commit.is_none() || commit.unwrap()@.len() == 0 {
        Some("E_RELEASE_RECEIPT: missing source_commit")
    } else if tree.is_none() || tree.unwrap()@.len() == 0 {
        Some("E_RELEASE_RECEIPT: missing source_tree")
    } else { None }
}

pub(crate) open spec fn frontend_revision(commit:Option<&str>,tree:Option<&str>,s:SourceObservation) -> bool {
    source_error(commit,tree).is_none() && frontend::field(&s.commit) == Some(commit.unwrap()@)
        && frontend::field(&s.tree) == Some(tree.unwrap()@) && s.dirty == Some(false) && s.error.is_none()
}

/// The frontend must describe the same clean checkout as this unit, including
/// a retained unit built at an older revision. Check commit before tree.
pub(crate) fn frontend_source(commit:Option<&str>,tree:Option<&str>) -> (out:Result<SourceObservation,String>)
    ensures match source_error(commit,tree) {
        Some(reason) => out matches Err(e) && e@ == reason@,
        None => out matches Ok(s) && frontend_revision(commit,tree,s),
    },
{
    let revision = match commit {
        Some(c) if !c.is_empty() => c.to_string(),
        _ => return Err("E_RELEASE_RECEIPT: missing source_commit".to_string()),
    };
    let snapshot = match tree {
        Some(t) if !t.is_empty() => t.to_string(),
        _ => return Err("E_RELEASE_RECEIPT: missing source_tree".to_string()),
    };
    Ok(SourceObservation { commit:Some(revision), tree:Some(snapshot), dirty:Some(false), error:None })
}

/// An unselected frontend requires no IO. For a selected one, authenticate
/// the referenced bytes before looking up its declaration or running a query.
pub(crate) fn frontend_manifest<'a,S,T,D,R,L,V>(
    agrees:bool, selected:Option<&'a S>, reference:(&'a T,Option<&str>),
    commit:Option<&str>, tree:Option<&str>, read:R, lookup:L, validate:V)
    -> (out:Result<Option<T>,String>)
    where R:FnOnce(&'a T)->Result<(),String>, L:FnOnce(&'a S)->Result<D,String>,
        V:FnOnce(&'static str,D,SourceObservation,&'a S)->Result<T,String>,
    requires
        agrees && selected.is_some() && delivery::text_pair((reference.1,"frontend/frontend.json"))
            ==> read.requires((reference.0,)),
        agrees && selected.is_some() && delivery::text_pair((reference.1,"frontend/frontend.json"))
            && read.ensures((reference.0,),Ok(())) ==> lookup.requires((selected.unwrap(),)),
        forall|d:D,s:SourceObservation| agrees && selected.is_some()
            && delivery::text_pair((reference.1,"frontend/frontend.json"))
            && read.ensures((reference.0,),Ok(())) && #[trigger] lookup.ensures((selected.unwrap(),),Ok(d))
            && #[trigger] frontend_revision(commit,tree,s)
            ==> validate.requires(("frontend",d,s,selected.unwrap())),
    ensures if !agrees {
        out matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected dependencies differ from original current input"@
    } else if selected.is_none() {
        out == Ok(None)
    } else if !delivery::text_pair((reference.1,"frontend/frontend.json")) {
        out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original frontend metadata reference"@
    } else {
        (out matches Err(e) && read.ensures((reference.0,),Err(e))) ||
        (read.ensures((reference.0,),Ok(())) && (
            (out matches Err(e) && lookup.ensures((selected.unwrap(),),Err(e))) ||
            exists|d:D| #[trigger] lookup.ensures((selected.unwrap(),),Ok(d)) && match source_error(commit,tree) {
                Some(reason) => out matches Err(e) && e@ == reason@,
                None => exists|s:SourceObservation| #[trigger] frontend_revision(commit,tree,s)
                    && match out {
                        Err(e) => validate.ensures(("frontend",d,s,selected.unwrap()),Err(e)),
                        Ok(m) => m.is_some() && validate.ensures(("frontend",d,s,selected.unwrap()),Ok(m.unwrap())),
                    },
            }
        ))
    },
{
    if !agrees {
        return Err("E_RELEASE_RECEIPT: selected dependencies differ from original current input".to_string());
    }
    let Some(front) = selected else { return Ok(None); };
    if !delivery::text_fields(&[(reference.1,"frontend/frontend.json")]) {
        return Err("E_RELEASE_RECEIPT: missing original frontend metadata reference".to_string());
    }
    read(reference.0)?;
    let declared = lookup(front)?;
    assert(lookup.ensures((front,),Ok(declared)));
    let source = frontend_source(commit,tree)?;
    assert(frontend_revision(commit,tree,source));
    Ok(Some(validate("frontend",declared,source,front)?))
}

/// Decode the executable from the validated manifest first. Only then
/// read the producer from the unit context, never from the manifest itself.
pub(crate) fn bind_frontend<T,F>(checked:Result<Option<T>,String>,context:&T,decode:F)
    -> (out:Result<(),String>)
    where F:Fn(&T,&'static str)->Result<transport::ExecutableIdentity,String>,
    requires
        forall|m:T| checked == Ok(Some(m)) ==> #[trigger] decode.requires((&m,"executable")),
        forall|m:T,id:transport::ExecutableIdentity| checked == Ok(Some(m))
            && #[trigger] decode.ensures((&m,"executable"),Ok(id)) ==> decode.requires((context,"producer")),
    ensures match checked {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(()),
        Ok(Some(m)) => (out matches Err(e) && decode.ensures((&m,"executable"),Err(e))) ||
            exists|expected:transport::ExecutableIdentity| #[trigger] decode.ensures((&m,"executable"),Ok(expected)) && (
                (out matches Err(e) && decode.ensures((context,"producer"),Err(e))) ||
                exists|actual:transport::ExecutableIdentity| #[trigger] decode.ensures((context,"producer"),Ok(actual))
                    && if frontend::executable_matches(&actual,&expected) { out == Ok(()) } else {
                        out matches Err(e) && e@ == "E_RELEASE_RECEIPT: original unit producer differs from selected frontend"@
                    }),
    },
{
    let Some(manifest) = checked? else { return Ok(()); };
    let expected = decode(&manifest,"executable")?;
    assert(decode.ensures((&manifest,"executable"),Ok(expected)));
    let actual = decode(context,"producer")?;
    if !frontend::same(&actual,&expected) {
        return Err("E_RELEASE_RECEIPT: original unit producer differs from selected frontend".to_string());
    }
    Ok(())
}

/// The action binding is checked before looking for a Rust declaration.
/// Even an explicit JSON null is a present declaration for a non-Rust job.
pub(crate) fn tool_source<'a,T>(rust:bool, action:Option<&str>, recorded:Option<&str>,
    execution:&'a T, compiler:Option<&'a T>) -> (out:Result<&'a T,String>)
    ensures if action is Some && !delivery::text_pair((recorded,action.unwrap())) {
        out matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected verification action tool differs"@
    } else if rust {
        match compiler {
            None => out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original selected tool evidence"@,
            Some(t) => out == Ok(t),
        }
    } else if compiler is Some {
        out matches Err(e) && e@ == "E_RELEASE_RECEIPT: undeclared Rust toolchain execution"@
    } else { out == Ok(execution) },
{
    if let Some(tool) = action {
        if !delivery::text_fields(&[(recorded,tool)]) {
            return Err("E_RELEASE_RECEIPT: selected verification action tool differs".to_string());
        }
    }
    match (rust,compiler) {
        (true,Some(selected)) => Ok(selected),
        (true,None) => Err("E_RELEASE_RECEIPT: missing original selected tool evidence".to_string()),
        (false,Some(_)) => Err("E_RELEASE_RECEIPT: undeclared Rust toolchain execution".to_string()),
        (false,None) => Ok(execution),
    }
}

pub(crate) open spec fn present_tool(keys:Seq<&str>,name:Seq<char>) -> bool {
    exists|i:int| 0 <= i < keys.len() && (#[trigger] keys[i])@ == name
}

fn has_tool(keys:&[&str], name:&str) -> (found:bool)
    ensures found == present_tool(keys@,name@),
{
    for i in 0..keys.len()
        invariant forall|j:int| 0 <= j < i ==> (#[trigger] keys@[j])@ != name@,
    {
        if same_text(keys[i],name) { return true; }
    }
    false
}

pub(crate) open spec fn exact_tools(rust:bool, action:Option<&str>, keys:Seq<&str>) -> bool {
    let separate = (action matches Some(a) && a@ != "git"@
        && (!rust || (a@ != "rustup"@ && a@ != "cargo"@ && a@ != "rustc"@)));
    &&& keys.len() == (if rust {4int} else {1int}) + (if separate {1int} else {0int})
    &&& present_tool(keys,"git"@)
    &&& rust ==> present_tool(keys,"rustup"@) && present_tool(keys,"cargo"@)
        && present_tool(keys,"rustc"@)
    &&& action is Some ==> present_tool(keys,action.unwrap()@)
}

/// Keys come from one JSON object, so they are unique. Count an action once
/// even when it invokes git or a compiler already included by this recipe.
pub(crate) fn tool_members(rust:bool, action:Option<&str>, keys:&[&str]) -> (ok:bool)
    ensures ok == exact_tools(rust,action,keys@),
{
    let base:usize = if rust { 4 } else { 1 };
    let mut count = base;
    if let Some(name) = action {
        if !has_tool(keys,name) { return false; }
        if !same_text(name,"git") && !(rust && (same_text(name,"rustup")
            || same_text(name,"cargo") || same_text(name,"rustc"))) {
            count += 1;
        }
    }
    count == keys.len() && has_tool(keys,"git") && (!rust ||
        (has_tool(keys,"rustup") && has_tool(keys,"cargo") && has_tool(keys,"rustc")))
}

/// Check map membership before decoding identities. Only compare the execution
/// copy after every entry of the selected toolchain has passed in map order.
pub(crate) fn check_tools<'a,'b,T:Field,F>(rust:bool,action:Option<&str>,keys:Option<&'a [&'b str]>,
    execution:&T, selected:&T, inspect:F) -> (out:Result<(),String>)
    where F: Fn(usize,&'a &'b str)->Result<(),String>,
    requires forall|i:usize| keys is Some && i < keys.unwrap().len()
        ==> #[trigger] inspect.requires((i,&keys.unwrap()[i as int])),
    ensures match keys {
        None => out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing original selected tool evidence"@,
        Some(k) => if !exact_tools(rust,action,k@) {
            out matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected executable membership differs"@
        } else {
            (out matches Err(e) && exists|i:usize| i < k.len()
                && #[trigger] inspect.ensures((i,&k[i as int]),Err(e))
                && forall|j:usize| j < i ==> #[trigger] inspect.ensures((j,&k[j as int]),Ok(())))
            || ((forall|i:usize| i < k.len() ==> #[trigger] inspect.ensures((i,&k[i as int]),Ok(())))
                && if rust && !execution.equals(selected) {
                    out matches Err(e) && e@ == "E_RELEASE_RECEIPT: execution/toolchain tool observations differ"@
                } else { out == Ok(()) })
        },
    },
{
    let Some(names) = keys else {
        return Err("E_RELEASE_RECEIPT: missing original selected tool evidence".to_string());
    };
    if !tool_members(rust,action,names) {
        return Err("E_RELEASE_RECEIPT: selected executable membership differs".to_string());
    }
    check_rows(names,inspect)?;
    if rust && !execution.agrees(selected) {
        return Err("E_RELEASE_RECEIPT: execution/toolchain tool observations differ".to_string());
    }
    Ok(())
}

/// The decoder supplies path absoluteness. Missing size and mode precede
/// metadata validation, which in turn precedes any missing digest error.
pub(crate) fn tool_identity(path:Option<&str>, absolute:bool, size:Option<u64>,
    mode:Option<u64>, digest:Option<&str>) -> (out:Option<&'static str>)
    ensures out == if path.is_none() || path.unwrap()@.len()==0 {
        Some("E_RELEASE_RECEIPT: missing path")
    } else if size.is_none() {
        Some("E_RELEASE_RECEIPT: invalid executable size")
    } else if mode.is_none() {
        Some("E_RELEASE_RECEIPT: invalid executable mode")
    } else if !absolute || size.unwrap()==0 || mode.unwrap()>4095 || mode.unwrap() & 73u64 == 0 {
        Some("E_RELEASE_RECEIPT: invalid original tool executable identity")
    } else if digest.is_none() || digest.unwrap()@.len()==0 {
        Some("E_RELEASE_RECEIPT: missing sha256")
    } else if digest.unwrap().spec_bytes().len()!=64 || !delivery::lower_hex(digest.unwrap().spec_bytes()) {
        Some("E_RELEASE_RECEIPT: invalid original tool executable identity")
    } else { None },
{
    match path {
        Some(p) if !p.is_empty() => (),
        _ => return Some("E_RELEASE_RECEIPT: missing path"),
    }
    let Some(n) = size else { return Some("E_RELEASE_RECEIPT: invalid executable size"); };
    let Some(m) = mode else { return Some("E_RELEASE_RECEIPT: invalid executable mode"); };
    if !executable_metadata(absolute,n,m) {
        return Some("E_RELEASE_RECEIPT: invalid original tool executable identity");
    }
    match digest {
        Some(d) if !d.is_empty() => if delivery::valid_digest(d) { None }
            else { Some("E_RELEASE_RECEIPT: invalid original tool executable identity") },
        _ => Some("E_RELEASE_RECEIPT: missing sha256"),
    }
}

pub(crate) struct CompilerRows<'a,T> {
    pub installs: Vec<&'a T>,
    pub versions: Vec<&'a T>,
    pub selectors: Vec<&'a T>,
}

pub(crate) open spec fn by_phase<'a,T>(seen:Seq<(&'a T,Option<&'a str>)>, name:Seq<char>) -> Seq<&'a T>
    decreases seen.len(),
{
    if seen.len()==0 { seq![] } else {
        let before = by_phase(seen.drop_last(),name);
        if execution::operation(seen.last().1)==Some(name) { before.push(seen.last().0) }
        else { before }
    }
}

pub(crate) open spec fn compiler_phase(s:Option<&str>) -> bool {
    delivery::text_pair((s,"toolchain-install")) || delivery::text_pair((s,"compiler-version"))
        || delivery::text_pair((s,"compiler-executable"))
}

/// Partition once, retaining all occurrences in their original order.
/// The same three labels are forbidden on a verifier without Rust.
pub(crate) fn compiler_rows<'a,T,F>(rust:bool,rows:&'a [T],label:F)
    -> (out:Result<CompilerRows<'a,T>,String>)
    where F:Fn(&'a T)->Option<&'a str>,
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] label.requires((&rows[i],)),
    ensures match out {
        Err(e) => !rust && e@ == "E_RELEASE_RECEIPT: undeclared Rust toolchain execution"@
            && exists|i:int,s:Option<&'a str>| 0 <= i < rows.len()
                && #[trigger] label.ensures((&rows[i],),s) && compiler_phase(s),
        Ok(groups) => exists|seen:Seq<(&'a T,Option<&'a str>)>|
            seen.len()==rows.len() && groups.installs@ == #[trigger] by_phase(seen,"toolchain-install"@)
            && groups.versions@ == by_phase(seen,"compiler-version"@)
            && groups.selectors@ == by_phase(seen,"compiler-executable"@)
            && forall|i:int| 0 <= i < rows.len() ==> (#[trigger] seen[i]).0 == &rows[i]
                && label.ensures((&rows[i],),seen[i].1) && (rust || !compiler_phase(seen[i].1)),
    },
{
    let mut installs = Vec::new();
    let mut versions = Vec::new();
    let mut selectors = Vec::new();
    let ghost mut seen = Seq::<(&T,Option<&str>)>::empty();
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), seen.len()==i,
            installs@ == by_phase(seen,"toolchain-install"@),
            versions@ == by_phase(seen,"compiler-version"@),
            selectors@ == by_phase(seen,"compiler-executable"@),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] label.requires((&rows[j],)),
            forall|j:int| 0 <= j < i ==> (#[trigger] seen[j]).0 == &rows[j]
                && label.ensures((&rows[j],),seen[j].1) && (rust || !compiler_phase(seen[j].1)),
        decreases rows.len()-i,
    {
        let row = &rows[i];
        let phase = label(row);
        assert(label.ensures((&rows[i as int],),phase));
        let install = delivery::text_fields(&[(phase,"toolchain-install")]);
        let version = delivery::text_fields(&[(phase,"compiler-version")]);
        let selector = delivery::text_fields(&[(phase,"compiler-executable")]);
        if !rust && (install || version || selector) {
            assert(compiler_phase(phase));
            return Err("E_RELEASE_RECEIPT: undeclared Rust toolchain execution".to_string());
        }
        if install { installs.push(row); }
        if version { versions.push(row); }
        if selector { selectors.push(row); }
        proof {
            let extended = seen.push((row,phase));
            assert(extended.drop_last() =~= seen);
            assert(extended.last()==(row,phase));
            assert(installs@ == by_phase(extended,"toolchain-install"@));
            assert(versions@ == by_phase(extended,"compiler-version"@));
            assert(selectors@ == by_phase(extended,"compiler-executable"@));
            seen = extended;
        }
        i += 1;
    }
    Ok(CompilerRows { installs, versions, selectors })
}

/// Each source and unit phase must identify one original row. The shared
/// unique-index scan stops at a duplicate. Both failures name this phase.
pub(crate) fn phase<'a,T,F>(rows:&'a [T], name:&str, label:F) -> (out:Result<&'a T,String>)
    where F: Copy + Fn(&'a T) -> Option<&'a str>,
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] label.requires((&rows[i],)),
    ensures match out {
        Ok(row) => exists|k:usize| k < rows.len() && row == &rows[k as int]
            && #[trigger] field_match(&rows[k as int],name@,label,true)
            && forall|i:usize| i < rows.len() && i != k ==> #[trigger] field_match(&rows[i as int],name@,label,false),
        Err(e) => e@ == "E_RELEASE_RECEIPT: missing or repeated original "@ + name@ + " invocation"@
            && ((forall|i:usize| i < rows.len() ==> #[trigger] field_match(&rows[i as int],name@,label,false))
                || exists|a:usize,b:usize| a < b < rows.len()
                    && #[trigger] field_match(&rows[a as int],name@,label,true) && #[trigger] field_match(&rows[b as int],name@,label,true)),
    },
{
    let eligible = |i:usize| -> (yes:bool)
        requires i < rows.len(),
        ensures field_match(&rows[i as int],name@,label,yes),
    {
        let field = label(&rows[i]);
        assert(label.ensures((&rows[i as int],),field));
        delivery::text_fields(&[(field,name)])
    };
    // Only the index is shared with landing lookup. Keep the receipt diagnostic here.
    let selected = template_plan::unique_landing(rows.len(),eligible);
    proof {
        match selected {
            Ok(Some(k)) => {
                assert(eligible.ensures((k,),true));
                assert(field_match(&rows[k as int],name@,label,true));
                assert forall|i:usize| i < rows.len() && i != k implies
                    #[trigger] field_match(&rows[i as int],name@,label,false) by {
                    assert(eligible.ensures((i,),false));
                }
            },
            Ok(None) => {
                assert forall|i:usize| i < rows.len() implies
                    #[trigger] field_match(&rows[i as int],name@,label,false) by {
                    assert(eligible.ensures((i,),false));
                }
            },
            Err(_) => {
                let (a,b) = choose|a:usize,b:usize| a < b < rows.len()
                    && eligible.ensures((a,),true) && eligible.ensures((b,),true);
                assert(field_match(&rows[a as int],name@,label,true));
                assert(field_match(&rows[b as int],name@,label,true));
            },
        }
    }
    match selected {
        Ok(Some(i)) => Ok(&rows[i]),
        _ => {
            let mut msg = "E_RELEASE_RECEIPT: missing or repeated original ".to_string();
            msg.push_str(name);
            msg.push_str(" invocation");
            Err(msg)
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn field_match<'a,T,F>(row:&'a T, name:Seq<char>, label:F, hit:bool) -> bool
    where F: Fn(&'a T) -> Option<&'a str>,
{
    exists|field:Option<&'a str>| #[trigger] label.ensures((row,),field)
        && hit == (execution::operation(field) == Some(name))
}

/// Compare the exact argument vector without serializing the expected values.
/// A non-string never matches, even when the registered argument is empty.
pub(crate) fn arguments<'a,T,F>(actual:Option<&'a [T]>, expected:&[String], text:F)
    -> (out:Result<(),String>)
    where F: Fn(&'a T) -> Option<&'a str>,
    requires forall|i:int| actual is Some && actual.unwrap().len() == expected.len()
        && 0 <= i < expected.len() ==> #[trigger] text.requires((&actual.unwrap()[i],)),
    ensures
        out.is_ok() ==> actual is Some && actual.unwrap().len() == expected.len()
            && forall|i:int| 0 <= i < expected.len() ==>
                field_match(&actual.unwrap()[i],expected[i]@,text,true),
        out matches Err(e) ==> e@ == "E_RELEASE_RECEIPT: original registered invocation differs"@
            && (actual is None || actual.unwrap().len() != expected.len()
                || exists|i:int| 0 <= i < expected.len()
                    && #[trigger] field_match(&actual.unwrap()[i],expected[i]@,text,false)),
{
    let reason = "E_RELEASE_RECEIPT: original registered invocation differs";
    let Some(args) = actual else { return Err(reason.to_string()); };
    if args.len() != expected.len() { return Err(reason.to_string()); }
    let mut i = 0;
    while i < args.len()
        invariant i <= args.len(), args.len() == expected.len(),
            actual == Some(args), reason@ == "E_RELEASE_RECEIPT: original registered invocation differs"@,
            forall|j:int| 0 <= j < args.len() ==> #[trigger] text.requires((&args[j],)),
            forall|j:int| 0 <= j < i ==> field_match(&args[j],expected[j]@,text,true),
        decreases args.len() - i,
    {
        let field = text(&args[i]);
        assert(text.ensures((&args[i as int],),field));
        if !delivery::text_fields(&[(field,expected[i].as_str())]) {
            assert(field_match(&args[i as int],expected[i as int]@,text,false));
            return Err(reason.to_string());
        }
        assert(field_match(&args[i as int],expected[i as int]@,text,true));
        i += 1;
    }
    Ok(())
}

pub(crate) open spec fn source_command(args:Vec<String>,git:&str,expected:Option<(&str,&str)>) -> bool {
    args@[0]@ == git@ && match expected {
        Some((object,_)) => args.len() == 3 && args@[1]@ == "rev-parse"@ && args@[2]@ == object@,
        None => args.len() == 4 && args@[1]@ == "status"@ && args@[2]@ == "--porcelain"@
            && args@[3]@ == "--untracked-files=normal"@,
    }
}

/// Validate argv before opening stdout again. Only an identity is decoded
/// as trimmed UTF-8. Even one newline on the status stream means dirty.
pub(crate) fn source_call<A,I,S>(git:&str,expected:Option<(&str,&str)>,check:A,identity:I,status:S)
    -> (out:Result<(),String>)
    where A:FnOnce(Vec<String>)->Result<(),String>, I:FnOnce()->Result<String,String>,
          S:FnOnce()->Result<Vec<u8>,String>,
    requires
        forall|args:Vec<String>| #[trigger] source_command(args,git,expected) ==> check.requires((args,)),
        forall|args:Vec<String>| source_command(args,git,expected) && #[trigger] check.ensures((args,),Ok(()))
            ==> if expected is Some { identity.requires(()) } else { status.requires(()) },
    ensures exists|args:Vec<String>| #[trigger] source_command(args,git,expected)
        && ((out.is_err() && check.ensures((args,),out)) || (check.ensures((args,),Ok(()))
            && match expected {
                Some((_,wanted)) => (out matches Err(e) && identity.ensures((),Err(e)))
                    || exists|s:String| #[trigger] identity.ensures((),Ok(s)) &&
                        (if s@ == wanted@ { out == Ok(()) }
                         else { out matches Err(e) && e@ == "E_RELEASE_RECEIPT: original source observation differs"@ }),
                None => (out matches Err(e) && status.ensures((),Err(e)))
                    || exists|v:Vec<u8>| #[trigger] status.ensures((),Ok(v)) &&
                        (if v.len() == 0 { out == Ok(()) }
                         else { out matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected source has no original clean observation"@ }),
            })),
{
    if let Some((object,wanted)) = expected {
        let args = vec![git.to_string(),"rev-parse".to_string(),object.to_string()];
        assert(source_command(args,git,expected));
        check(args)?;
        let observed = identity()?;
        if !same_text(observed.as_str(),wanted) {
            return Err("E_RELEASE_RECEIPT: original source observation differs".to_string());
        }
    } else {
        let args = vec![git.to_string(),"status".to_string(),"--porcelain".to_string(),
            "--untracked-files=normal".to_string()];
        assert(source_command(args,git,expected));
        check(args)?;
        let bytes = status()?;
        if !bytes.is_empty() {
            return Err("E_RELEASE_RECEIPT: selected source has no original clean observation".to_string());
        }
    }
    Ok(())
}

/// Resolve the original row before the tool. A verification action must
/// match the recorded operation before its path or options can be used.
pub(crate) fn unit_call<'a,'b,T,P,B,V>(unit:&'a Unit,select:P,cargo:B,action:V)
    -> (out:Result<(T,Vec<String>),String>)
    where P:FnOnce(&'static str)->Result<(T,Option<&'b str>),String>,
          B:FnOnce()->Result<String,String>,
          V:FnOnce(&'a str)->Result<(String,&'b [String]),String>,
    requires
        unit is Build ==> select.requires(("build",)),
        unit is Verify ==> select.requires(("verification",)),
        forall|row:(T,Option<&'b str>)| unit is Build && #[trigger] select.ensures(("build",),Ok(row))
            ==> cargo.requires(()),
        forall|row:(T,Option<&'b str>),op:&'a str| (unit matches Unit::Verify {operation,..} && op@ == operation@)
            && #[trigger] select.ensures(("verification",),Ok(row))
            && delivery::text_pair((row.1,op)) ==> #[trigger] action.requires((op,)),
    ensures match unit {
        Unit::Build {manifest,..} =>
            (out matches Err(e) && select.ensures(("build",),Err(e)))
            || exists|row:(T,Option<&'b str>)| #[trigger] select.ensures(("build",),Ok(row))
                && ((out matches Err(e) && cargo.ensures((),Err(e)))
                    || exists|tool:String| #[trigger] cargo.ensures((),Ok(tool))
                        && (out matches Ok((p,args)) && p == row.0 && args.len() == 6
                            && args@[0]@ == tool@ && args@[1]@ == "build"@ && args@[2]@ == "--release"@
                            && args@[3]@ == "--locked"@ && args@[4]@ == "--manifest-path"@
                            && args@[5]@ == manifest@)),
        Unit::Verify {operation,..} =>
            (out matches Err(e) && select.ensures(("verification",),Err(e)))
            || exists|row:(T,Option<&'b str>)| #[trigger] select.ensures(("verification",),Ok(row))
                && if execution::operation(row.1) != Some(operation@) {
                    out matches Err(e) && e@ == "E_RELEASE_RECEIPT: original verification operation differs"@
                } else {
                    exists|op:&'a str,plan:Result<(String,&'b [String]),String>| op@ == operation@
                        && #[trigger] action.ensures((op,),plan)
                        && match plan {
                            Err(e) => out == Err(e),
                            Ok((path,options)) => out matches Ok((p,args)) && p == row.0
                                && execution::verification_call(args,path,options),
                        }
                },
    },
{
    match unit {
        Unit::Build {manifest,..} => {
            let row = select("build")?;
            let tool = cargo()?;
            Ok((row.0,execution::build_args(tool,manifest.as_str())))
        },
        Unit::Verify {operation,..} => {
            let row = select("verification")?;
            if !delivery::text_fields(&[(row.1,operation.as_str())]) {
                return Err("E_RELEASE_RECEIPT: original verification operation differs".to_string());
            }
            let op = operation.as_str();
            let plan = action(op);
            assert(action.ensures((op,),plan));
            let (tool,options) = plan?;
            Ok((row.0,execution::verification_args(tool,options)))
        },
    }
}

/// Source observations come from exactly one invocation per named phase.
/// None requests raw empty status output, not trimmed text.
pub(crate) fn check_source<'a,F>(commit: &'a str, tree: &'a str, inspect: F) -> (out: Result<(),String>)
    where F: Fn(&'static str,Option<(&'static str,&'a str)>) -> Result<(),String>
    requires
        inspect.requires(("source-identity",Some(("HEAD",commit)))),
        inspect.requires(("source-tree",Some(("HEAD^{tree}",tree)))),
        inspect.requires(("source-final",Some(("HEAD",commit)))),
        inspect.requires(("tree-final",Some(("HEAD^{tree}",tree)))),
        inspect.requires(("source-clean",None)),
        inspect.requires(("source-clean-final",None)),
    ensures
        (out.is_err() && inspect.ensures(("source-identity",Some(("HEAD",commit))),out)) ||
        (inspect.ensures(("source-identity",Some(("HEAD",commit))),Ok(())) && (
        (out.is_err() && inspect.ensures(("source-tree",Some(("HEAD^{tree}",tree))),out)) ||
        (inspect.ensures(("source-tree",Some(("HEAD^{tree}",tree))),Ok(())) && (
        (out.is_err() && inspect.ensures(("source-final",Some(("HEAD",commit))),out)) ||
        (inspect.ensures(("source-final",Some(("HEAD",commit))),Ok(())) && (
        (out.is_err() && inspect.ensures(("tree-final",Some(("HEAD^{tree}",tree))),out)) ||
        (inspect.ensures(("tree-final",Some(("HEAD^{tree}",tree))),Ok(())) && (
        (out.is_err() && inspect.ensures(("source-clean",None),out)) ||
        (inspect.ensures(("source-clean",None),Ok(()))
            && inspect.ensures(("source-clean-final",None),out)))))))))),
{
    inspect("source-identity",Some(("HEAD",commit)))?;
    inspect("source-tree",Some(("HEAD^{tree}",tree)))?;
    inspect("source-final",Some(("HEAD",commit)))?;
    inspect("tree-final",Some(("HEAD^{tree}",tree)))?;
    inspect("source-clean",None)?;
    inspect("source-clean-final",None)
}

#[derive(Clone, Copy)]
pub struct StagedFile<'a> {
    pub path: &'a str,
    pub digest: Option<&'a str>,
    pub size: Option<u64>,
    pub mode: Option<u64>,
    pub clear: bool,
}

pub open spec fn file_matches(actual: &StagedFile, expected: &StagedFile) -> bool {
    actual.path@ == expected.path@ && actual.clear && expected.clear
        && expected.digest.is_some() && delivery::text_pair((actual.digest, expected.digest.unwrap()))
        && expected.size.is_some() && actual.size == expected.size
        && expected.mode.is_some() && actual.mode == expected.mode
}

pub fn staged_identity(actual: &StagedFile, expected: &StagedFile) -> (ok: bool)
    ensures ok == file_matches(actual, expected),
{
    if !actual.clear || !expected.clear || !same_text(actual.path, expected.path) {
        return false;
    }
    match (actual.digest, expected.digest) {
        (Some(a), Some(b)) => same_text(a, b) && expected.size.is_some()
            && expected.mode.is_some() && actual.size == expected.size && actual.mode == expected.mode,
        _ => false,
    }
}

/// Both projections are sorted by path. The plan contains one entry per path.
pub fn staged_files(files: &[StagedFile], expected: &[StagedFile]) -> (ok: bool)
    ensures ok == (files.len() == expected.len() && forall|i: int| 0 <= i < files.len()
        ==> file_matches(&files@[i], &expected@[i])),
{
    if files.len() != expected.len() { return false; }
    let mut i = 0;
    while i < files.len()
        invariant i <= files.len(), files.len() == expected.len(),
            forall|j: int| 0 <= j < i ==> file_matches(&files@[j], &expected@[j]),
        decreases files.len() - i,
    {
        if !staged_identity(&files[i], &expected[i]) {
            assert(!file_matches(&files@[i as int], &expected@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

pub struct Observation<'a> {
    pub phase: Option<&'a str>,
    pub matches: Option<bool>,
    pub operation: Option<&'a str>,
    pub null_operation: bool,
    pub files: Vec<StagedFile<'a>>,
}

pub open spec fn observed(row: &Observation, phase: &str, op: Option<&str>, expected: Seq<StagedFile>) -> bool {
    row.matches == Some(true) && delivery::text_pair((row.phase, phase))
    && (match op {
        None => row.null_operation,
        Some(name) => delivery::text_pair((row.operation, name)),
    })
    && row.files.len() == expected.len() && forall|i:int| 0 <= i < expected.len()
        ==> file_matches(&row.files@[i], &expected[i])
}

fn observation(row: &Observation, phase: &str, op: Option<&str>, expected: &[StagedFile]) -> (ok: bool)
    ensures ok == observed(row, phase, op, expected@),
{
    let operation = match op {
        None => row.null_operation,
        Some(name) => delivery::text_fields(&[(row.operation, name)]),
    };
    row.matches == Some(true) && delivery::text_fields(&[(row.phase, phase)])
        && operation && staged_files(row.files.as_slice(), expected)
}

pub fn consumption_trace(rows: &[Observation], operation: &str, expected: &[StagedFile]) -> (ok: bool)
    ensures ok == trace_matches(rows@,operation,expected@),
{
    rows.len() == 3 && observation(&rows[0], "staged", None, expected)
        && observation(&rows[1], "before-verification", Some(operation), expected)
        && observation(&rows[2], "after-verification", Some(operation), expected)
}

pub fn original_metadata(regular: bool, valid_digest: bool, length: u64, expected: u64) -> (ok: bool)
    ensures ok == (regular && valid_digest && length == expected),
{ regular && valid_digest && length == expected }

pub fn executable_metadata(absolute: bool, size: u64, mode: u64) -> (ok: bool)
    ensures ok == (absolute && size > 0 && mode <= 4095 && mode & 73u64 != 0),
{ absolute && size != 0 && mode <= 0o7777 && mode & 0o111 != 0 }

pub fn run_binding(run: &str, job: &str) -> (ok: bool)
    ensures ok == (run@.len() > 0 && job@.len() > 0),
{ !run.is_empty() && !job.is_empty() }

pub fn passed_unit(schema: Option<&str>, status: Option<&str>, explicit_null: bool,
    matched: bool, unit: bool) -> (accepted: bool)
    ensures accepted == (delivery::text_pair((schema, "chrono-release-unit/v1"))
        && delivery::text_pair((status, "passed"))
        && explicit_null && matched && unit),
{
    match (schema, status) {
        (Some(s), Some(r)) => same_text(s, "chrono-release-unit/v1") && same_text(r, "passed")
            && explicit_null && matched && unit,
        _ => false,
    }
}

pub fn bound_source(identity: bool, commit: bool, tree: bool) -> (ok: bool)
    ensures ok == (identity && commit && tree),
{ identity && commit && tree }

pub fn retained_producer(github: bool, skipped: bool, empty_outputs: bool, same_job: bool,
    same_run: bool, id: &[u8], artifact: &[u8], attempt: &[u8]) -> (ok: bool)
    ensures ok == (github && skipped && empty_outputs && same_job && !same_run
        && delivery::decimal(id@, false) && delivery::decimal(artifact@, false)
        && delivery::decimal(attempt@, false)),
{
    github && skipped && empty_outputs && same_job && !same_run
        && delivery::decimal_text(id, false) && delivery::decimal_text(artifact, false)
        && delivery::decimal_text(attempt, false)
}

fn decimal(value: &str) -> (ok: bool)
    ensures ok == (value.spec_bytes().len() > 0 && forall|i:int| 0 <= i < value.spec_bytes().len()
        ==> 48 <= #[trigger] value.spec_bytes()[i] <= 57),
{
    let bytes = value.as_bytes();
    if bytes.len() == 0 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() > 0, bytes@ == value.spec_bytes(),
            forall|j:int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len() - i,
    {
        if bytes[i] < 48 || bytes[i] > 57 {
            assert(value.spec_bytes()[i as int] < 48 || value.spec_bytes()[i as int] > 57);
            return false;
        }
        i += 1;
    }
    true
}

pub fn unique_binding<T>(matches: &[T]) -> (job: Result<&T, &'static str>)
    ensures
        matches.len() == 1 ==> job == Ok(&matches@[0]),
        matches.len() != 1 ==> job == Err("unregistered or ambiguous native producing job"),
{
    if matches.len() == 1 { Ok(&matches[0]) }
    else { Err("unregistered or ambiguous native producing job") }
}

/// Local jobs name the unit itself. Only a unique native match selects a platform.
pub(crate) fn dependency_source<'a,T>(local: bool, job: &str, id: &str, matches: &'a [T])
    -> (source: Result<Option<&'a T>, &'static str>)
    ensures
        local && job@ == id@ ==> source == Ok(None),
        local && job@ != id@ ==> source == Err("local producing job differs from selected unit"),
        !local && matches.len() == 1 ==> source == Ok(Some(&matches@[0])),
        !local && matches.len() != 1 ==> source == Err("unregistered or ambiguous native producing job"),
{
    if local {
        if same_text(job, id) { Ok(None) }
        else { Err("local producing job differs from selected unit") }
    } else {
        Ok(Some(unique_binding(matches)?))
    }
}

/// Both the declared job set and the decoded JSON map have unique keys.
pub fn exact_dependencies<F: FnOnce() -> bool>(jobs: usize, rows: usize, covered: F)
    -> (ok: bool)
    requires jobs == rows ==> covered.requires(()),
    ensures
        jobs != rows ==> !ok,
        jobs == rows ==> covered.ensures((), ok),
{
    jobs == rows && covered()
}

#[verifier::prophetic]
pub(crate) open spec fn chosen<'a,K,T,R,C>(id: &'a K, retained: R, current: C, value: Result<T,String>) -> bool
    where R: Fn(&'a K) -> Option<Result<T,String>>, C: Fn(&'a K) -> Result<T,String>,
{
    retained.ensures((id,),Some(value))
        || (retained.ensures((id,),None) && current.ensures((id,),value))
}

#[verifier::prophetic]
pub(crate) open spec fn selected_prefix<'a,K,T,R,C>(needs: &'a [K], retained: R, current: C,
    values: Seq<T>) -> bool
    where R: Fn(&'a K) -> Option<Result<T,String>>, C: Fn(&'a K) -> Result<T,String>,
{
    values.len() <= needs.len() && forall|i:int| 0 <= i < values.len()
        ==> chosen(&needs[i], retained, current, Ok(#[trigger] values[i]))
}

/// Check membership before indexing. An invalid retained producer is terminal,
/// never a reason to fall back to the current row. Extra origins come last.
pub(crate) fn select_dependencies<'a,K,T,R,C>(exact: bool, needs: &'a [K], retained: R, current: C,
    covered: bool) -> (out: Result<Vec<T>,String>)
    where R: Fn(&'a K) -> Option<Result<T,String>>, C: Fn(&'a K) -> Result<T,String>,
    requires
        exact ==> forall|i:int| 0 <= i < needs.len() ==> #[trigger] retained.requires((&needs[i],)),
        exact ==> forall|i:int| 0 <= i < needs.len() && retained.ensures((&needs[i],),None)
            ==> #[trigger] current.requires((&needs[i],)),
    ensures
        !exact ==> (out matches Err(e) && e@ == "E_RELEASE_RECEIPT: current dependency membership differs from registered needs"@),
        out matches Ok(v) ==> exact && covered && v.len() == needs.len()
            && selected_prefix(needs, retained, current, v@),
        exact && out.is_err() ==> exists|p:Seq<T>| #[trigger] selected_prefix(needs, retained, current, p)
            && if p.len() < needs.len() {
                chosen(&needs[p.len() as int], retained, current, Err(out->Err_0))
            } else {
                !covered && (out->Err_0)@ == "E_RELEASE_RECEIPT: retained producer is not a registered dependency"@
            },
{
    if !exact {
        return Err("E_RELEASE_RECEIPT: current dependency membership differs from registered needs".to_string());
    }
    let mut values = Vec::new();
    let mut i = 0;
    while i < needs.len()
        invariant exact, i <= needs.len(), values.len() == i,
            selected_prefix(needs, retained, current, values@),
            forall|j:int| 0 <= j < needs.len() ==> #[trigger] retained.requires((&needs[j],)),
            forall|j:int| 0 <= j < needs.len() && retained.ensures((&needs[j],),None)
                ==> #[trigger] current.requires((&needs[j],)),
        decreases needs.len() - i,
    {
        let id = &needs[i];
        let next = match retained(id) {
            Some(result) => result,
            None => current(id),
        };
        assert(chosen(id, retained, current, next));
        let value = next?;
        values.push(value);
        assert(selected_prefix(needs, retained, current, values@));
        i += 1;
    }
    if !covered {
        return Err("E_RELEASE_RECEIPT: retained producer is not a registered dependency".to_string());
    }
    Ok(values)
}

/// Decoded fields only. File and JSON reads stay at the native boundary.
pub(crate) struct Toolchain<'a> {
    pub setting: Option<bool>,
    pub observed: Option<&'a str>,
    pub expected: &'a [u8],
    pub rustc: Option<&'a [u8]>,
    pub installs: usize,
    pub versions: usize,
    pub selectors: usize,
    pub active: Option<(usize, bool, bool)>,
    pub direct: Option<(bool, bool, bool)>,
}

pub(crate) open spec fn setup_failure(t: &Toolchain) -> Option<&'static str> {
    let env = match t.setting {
        None => true,
        Some(b) => t.observed matches Some(s) && s@ == if b { "1"@ } else { "0"@ },
    };
    if !env { Some("E_RELEASE_RECEIPT: selected incremental environment differs from recipe") }
    else if t.rustc.is_none() { Some("E_RELEASE_RECEIPT: missing rustc") }
    else {
        let raw = t.rustc.unwrap()@;
        if !execution::compiler_matches(raw,t.expected@) {
            Some("E_RELEASE_RECEIPT: selected compiler version differs")
        } else if t.installs != 1 {
            Some("E_RELEASE_RECEIPT: missing or repeated original toolchain-install invocation")
        } else { None }
    }
}

fn setup_error(t: &Toolchain) -> (out: Option<&'static str>)
    ensures out == setup_failure(t),
{
    if !incremental_matches(t.setting,t.observed) {
        return Some("E_RELEASE_RECEIPT: selected incremental environment differs from recipe");
    }
    let Some(raw) = t.rustc else { return Some("E_RELEASE_RECEIPT: missing rustc"); };
    if !execution::compiler_version(raw,t.expected) {
        return Some("E_RELEASE_RECEIPT: selected compiler version differs");
    }
    if t.installs != 1 {
        return Some("E_RELEASE_RECEIPT: missing or repeated original toolchain-install invocation");
    }
    None
}

pub(crate) open spec fn inventory_failure(t: &Toolchain) -> Option<&'static str> {
    if t.versions != 2 { Some("E_RELEASE_RECEIPT: missing or repeated original compiler-version invocation") }
    else if t.selectors != 2 { Some("E_RELEASE_RECEIPT: missing or repeated original compiler-executable invocation") }
    else if t.active.is_none() { Some("E_RELEASE_RECEIPT: missing original active compilers") }
    else if t.active != Some((2usize,true,true)) { Some("E_RELEASE_RECEIPT: active compiler membership differs") }
    else if t.direct.is_some() && t.direct != Some((true,true,true)) {
        Some("E_RELEASE_RECEIPT: direct compiler execution differs from selected toolchain")
    } else { None }
}

pub(crate) fn inventory_error(t: &Toolchain) -> (out: Option<&'static str>)
    ensures out == inventory_failure(t),
{
    if t.versions != 2 { return Some("E_RELEASE_RECEIPT: missing or repeated original compiler-version invocation"); }
    if t.selectors != 2 { return Some("E_RELEASE_RECEIPT: missing or repeated original compiler-executable invocation"); }
    let Some((n,c,r)) = t.active else { return Some("E_RELEASE_RECEIPT: missing original active compilers"); };
    if !compiler_members(n,c,r) { return Some("E_RELEASE_RECEIPT: active compiler membership differs"); }
    if let Some((path,cargo,rustc)) = t.direct {
        if !direct_compiler_binding(path,cargo,rustc) {
            return Some("E_RELEASE_RECEIPT: direct compiler execution differs from selected toolchain");
        }
    }
    None
}

pub(crate) enum Check {
    Install,
    Version,
    Selector,
    Executable,
    Streams,
}

#[verifier::prophetic]
pub(crate) open spec fn inspected<F>(read: F, index: usize, name: &'static str, out: Result<(),String>) -> bool
    where F: Fn(Check,usize,&'static str) -> Result<(),String>
{
    (out.is_err() && read.ensures((Check::Version,index,name),out)) ||
    (read.ensures((Check::Version,index,name),Ok(())) && (
        (out.is_err() && read.ensures((Check::Selector,index,name),out)) ||
        (read.ensures((Check::Selector,index,name),Ok(())) && (
            (out.is_err() && read.ensures((Check::Executable,index,name),out)) ||
            (read.ensures((Check::Executable,index,name),Ok(())) &&
                read.ensures((Check::Streams,index,name),out))))))
}

fn inspect_compiler<F>(read: &F,index: usize,name: &'static str) -> (out: Result<(),String>)
    where F: Fn(Check,usize,&'static str) -> Result<(),String>
    requires forall|step:Check| !(step is Install) ==> #[trigger] read.requires((step,index,name)),
    ensures inspected(*read,index,name,out),
{
    read(Check::Version,index,name)?;
    read(Check::Selector,index,name)?;
    read(Check::Executable,index,name)?;
    read(Check::Streams,index,name)
}

/// Installation precedes inventory errors. Each compiler consumes its own pair
/// of records, in producer order, and a failed observation ends the check.
pub(crate) fn check_toolchain<F>(t: &Toolchain, read: F) -> (out: Result<(),String>)
    where F: Fn(Check,usize,&'static str) -> Result<(),String>
    requires
        setup_failure(t).is_none() ==> read.requires((Check::Install,0usize,"rustup")),
        setup_failure(t).is_none() && inventory_failure(t).is_none() ==> (forall|step:Check|
            !(step is Install) ==> #[trigger] read.requires((step,0usize,"cargo"))),
        setup_failure(t).is_none() && inventory_failure(t).is_none() ==> (forall|step:Check|
            !(step is Install) ==> #[trigger] read.requires((step,1usize,"rustc"))),
    ensures match setup_failure(t) {
        Some(reason) => out matches Err(e) && e@ == reason@,
        None => (out.is_err() && read.ensures((Check::Install,0usize,"rustup"),out)) ||
            (read.ensures((Check::Install,0usize,"rustup"),Ok(())) && match inventory_failure(t) {
                Some(reason) => out matches Err(e) && e@ == reason@,
                None => (out.is_err() && inspected(read,0,"cargo",out))
                    || (inspected(read,0,"cargo",Ok(())) && inspected(read,1,"rustc",out)),
            }),
    },
{
    if let Some(reason) = setup_error(t) { return Err(reason.to_string()); }
    read(Check::Install,0,"rustup")?;
    if let Some(reason) = inventory_error(t) { return Err(reason.to_string()); }
    let names = execution::compiler_names();
    inspect_compiler(&read,0,names[0])?;
    inspect_compiler(&read,1,names[1])
}

pub fn incremental_matches(setting: Option<bool>, observed: Option<&str>) -> (ok: bool)
    ensures ok == match setting {
        None => true,
        Some(enabled) => observed matches Some(s)
            && s@ == if enabled { "1"@ } else { "0"@ },
    },
{
    match setting {
        None => true,
        Some(enabled) => match observed {
            Some(s) => same_text(s, if enabled { "1" } else { "0" }),
            None => false,
        }
    }
}

pub fn compiler_members(count: usize, cargo: bool, rustc: bool) -> (ok: bool)
    ensures ok == (count == 2 && cargo && rustc),
{
    count == 2 && cargo && rustc
}

/// Read the selector stream only after a matching version observation.
pub fn compiler_observations<E, V: FnOnce() -> Result<bool, E>, P: FnOnce() -> Result<bool, E>>(
    version: V, path: P,
) -> (out: Result<bool, E>)
    requires version.requires(()), version.ensures((), Ok(true)) ==> path.requires(()),
    ensures
        (version.ensures((), Ok(true)) && path.ensures((), out))
        || (out != Ok(true) && version.ensures((), out)),
{
    match version() {
        Ok(true) => path(),
        other => other,
    }
}

pub fn direct_compiler_binding(
    rustc_path: bool, cargo_identity: bool, rustc_identity: bool,
) -> (valid: bool)
    ensures valid <==> (rustc_path && cargo_identity && rustc_identity),
{
    rustc_path && cargo_identity && rustc_identity
}

/// A receipt commits to both selections. Serialize the frontend only after
/// the business dependency table matches the original input.
pub(crate) fn selection_matches<T: Field, F: FnOnce() -> T>(
    actual: &T, units: &T, frontend: &T, expected_frontend: F,
) -> (ok: bool)
    requires actual.equals(units) ==> expected_frontend.requires(()),
    ensures
        !actual.equals(units) ==> !ok,
        actual.equals(units) ==> exists|expected:T| #[trigger] expected_frontend.ensures((),expected)
            && ok == frontend.equals(&expected),
{
    actual.agrees(units) && frontend.agrees(&expected_frontend())
}

/// JSON field equality belongs to the decoder. Compare each component before
/// substituting a proxy, including mode and size even when the digests match.
pub(crate) trait Field {
    spec fn equals(&self, rhs: &Self) -> bool;
    fn agrees(&self, rhs: &Self) -> (yes: bool)
        ensures yes == self.equals(rhs);
}

pub(crate) struct Consumption<'a, T> {
    pub asset: &'a str,
    pub producer: &'a str,
    pub lineage: &'a T,
    pub selection: &'a T,
    pub used: Option<(&'a str, &'a T)>,
    pub selected: Option<(&'a str, &'a T)>,
}

pub(crate) open spec fn associated<T: Field>(row: &Consumption<T>) -> bool {
    (row.used matches Some((name,value))
        && name@ == row.asset@ && value.equals(row.lineage))
    && (row.selected matches Some((job,choice))
        && job@ == row.producer@ && choice.equals(row.selection))
}

fn association<T: Field>(row: &Consumption<T>) -> (ok: bool)
    ensures ok == associated(row),
{
    match (row.used, row.selected) {
        (Some((name,value)), Some((job,choice))) =>
            same_text(name, row.asset) && value.agrees(row.lineage)
                && same_text(job, row.producer) && choice.agrees(row.selection),
        _ => false,
    }
}

/// The recipe assigns distinct assets to unique build dependencies.
/// Count this verifier's needs, including when the collector has more builds.
pub(crate) fn verifier_inputs<T: Field>(rows: &[Consumption<T>],
    assets: Option<usize>, selected: Option<usize>) -> (ok: bool)
    ensures ok == mapped(rows@,assets,selected),
{
    if assets != Some(rows.len()) || selected != Some(rows.len()) { return false; }
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j: int| 0 <= j < i ==> associated(&rows@[j]),
        decreases rows.len() - i,
    {
        if !association(&rows[i]) {
            assert(!associated(&rows@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

/// Resolve only this verifier's producers, in recipe order. The collector
/// can have additional builds. A unit id can also name a different asset.
pub(crate) type Entry<'a,T> = Option<(&'a str,&'a T)>;
pub(crate) struct Lookups<U,L,A,S> {
    pub unit: U,
    pub lineage: L,
    pub used: A,
    pub selected: S,
}

#[verifier::prophetic]
pub(crate) open spec fn resolved<'a,T,U,L,A,S>(get:&Lookups<U,L,A,S>, need:&String,
    out:Result<Consumption<'a,T>,String>) -> bool
    where U:Fn(&'a str)->Result<&'a Unit,String>, L:Fn(&'a str)->Option<(&'a T,&'a T)>,
        A:Fn(&'a str)->Entry<'a,T>, S:Fn(&'a str)->Entry<'a,T>,
{
    exists|id:&'a str, found:Result<&'a Unit,String>| id@ == need@ &&
        #[trigger] get.unit.ensures((id,),found) && match found {
            Err(e) => out == Err(e),
            Ok(Unit::Verify{..}) => out matches Err(e)
                && e@ == "E_RELEASE_RECEIPT: verifier dependency is not a build"@,
            Ok(Unit::Build{asset,..}) => match out {
                Err(e) => e@ == "E_RELEASE_RECEIPT: missing selected build asset"@
                    && exists|key:&'a str| key@ == asset@ && #[trigger] get.lineage.ensures((key,),None),
                Ok(row) => row.asset@ == asset@ && row.producer == id
                    && get.lineage.ensures((row.asset,),Some((row.lineage,row.selection)))
                    && get.used.ensures((row.asset,),row.used)
                    && get.selected.ensures((id,),row.selected),
            },
        }
}

pub(crate) fn resolve_need<'a,T,U,L,A,S>(get:&Lookups<U,L,A,S>, need:&'a String)
    -> (out:Result<Consumption<'a,T>,String>)
    where U:Fn(&'a str)->Result<&'a Unit,String>, L:Fn(&'a str)->Option<(&'a T,&'a T)>,
        A:Fn(&'a str)->Entry<'a,T>, S:Fn(&'a str)->Entry<'a,T>,
    requires
        forall|k:&'a str| #[trigger] get.unit.requires((k,)),
        forall|k:&'a str| #[trigger] get.lineage.requires((k,)),
        forall|k:&'a str| #[trigger] get.used.requires((k,)),
        forall|k:&'a str| #[trigger] get.selected.requires((k,)),
    ensures resolved(get,need,out),
{
    let producer = need.as_str();
    let found = (get.unit)(producer);
    assert(get.unit.ensures((producer,),found));
    let Some(asset) = found?.asset() else {
        return Err("E_RELEASE_RECEIPT: verifier dependency is not a build".to_string());
    };
    let Some((lineage,selection)) = (get.lineage)(asset) else {
        return Err("E_RELEASE_RECEIPT: missing selected build asset".to_string());
    };
    Ok(Consumption {
        asset, producer, lineage, selection,
        used: (get.used)(asset), selected: (get.selected)(producer),
    })
}

#[verifier::prophetic]
pub(crate) open spec fn resolved_prefix<'a,T,U,L,A,S>(get:&Lookups<U,L,A,S>,
    needs:Seq<String>, rows:Seq<Consumption<'a,T>>) -> bool
    where U:Fn(&'a str)->Result<&'a Unit,String>, L:Fn(&'a str)->Option<(&'a T,&'a T)>,
        A:Fn(&'a str)->Entry<'a,T>, S:Fn(&'a str)->Entry<'a,T>,
{
    rows.len() <= needs.len() && forall|i:int| 0 <= i < rows.len()
        ==> resolved(get,&needs[i],Ok(#[trigger] rows[i]))
}

/// Resolve every need before comparing either receipt map. A lookup error
/// wins even when a previously collected entry is already inconsistent.
pub(crate) fn resolve_inputs<'a,T,U,L,A,S>(unit:&'a Unit,get:&Lookups<U,L,A,S>)
    -> (out:Result<(&'a str,Vec<Consumption<'a,T>>),String>)
    where U:Fn(&'a str)->Result<&'a Unit,String>, L:Fn(&'a str)->Option<(&'a T,&'a T)>,
        A:Fn(&'a str)->Entry<'a,T>, S:Fn(&'a str)->Entry<'a,T>,
    requires
        forall|k:&'a str| #[trigger] get.unit.requires((k,)),
        forall|k:&'a str| #[trigger] get.lineage.requires((k,)),
        forall|k:&'a str| #[trigger] get.used.requires((k,)),
        forall|k:&'a str| #[trigger] get.selected.requires((k,)),
    ensures match unit {
        Unit::Build{..} => out matches Err(e) && e@ == "E_RELEASE_RECEIPT: consumption receipt is not a verifier"@,
        Unit::Verify{needs,operation,..} => match out {
            Ok((op,rows)) => op@ == operation@ && rows.len() == needs.len()
                && resolved_prefix(get,needs@,rows@),
            Err(e) => exists|p:Seq<Consumption<'a,T>>| #[trigger] resolved_prefix(get,needs@,p)
                && p.len() < needs.len() && resolved(get,&needs@[p.len() as int],Err(e)),
        },
    },
{
    let Unit::Verify{operation,needs,..} = unit else {
        return Err("E_RELEASE_RECEIPT: consumption receipt is not a verifier".to_string());
    };
    let mut rows = Vec::with_capacity(needs.len());
    let mut i = 0;
    while i < needs.len()
        invariant (unit matches Unit::Verify{needs:n,..} && n == needs),
            i <= needs.len(), rows.len() == i, resolved_prefix(get,needs@,rows@),
            forall|k:&'a str| #[trigger] get.unit.requires((k,)),
            forall|k:&'a str| #[trigger] get.lineage.requires((k,)),
            forall|k:&'a str| #[trigger] get.used.requires((k,)),
            forall|k:&'a str| #[trigger] get.selected.requires((k,)),
        decreases needs.len()-i,
    {
        let row = resolve_need(get,&needs[i])?;
        rows.push(row);
        i += 1;
    }
    Ok((operation.as_str(),rows))
}

pub(crate) open spec fn mapped<T:Field>(rows:Seq<Consumption<T>>,
    assets:Option<usize>, selected:Option<usize>) -> bool
{
    assets == Some(rows.len() as usize) && selected == Some(rows.len() as usize)
        && forall|i:int| 0 <= i < rows.len() ==> associated(&rows[i])
}

pub open spec fn trace_matches(rows:Seq<Observation>, op:&str, expected:Seq<StagedFile>) -> bool {
    rows.len() == 3 && observed(&rows[0],"staged",None,expected)
        && observed(&rows[1],"before-verification",Some(op),expected)
        && observed(&rows[2],"after-verification",Some(op),expected)
}

/// Only the dependencies resolved for this verifier supply staging identities.
/// Later entries replace earlier ones, as in the original ordered map.
pub(crate) open spec fn asset_prefix<'a,T>(rows:Seq<Consumption<'a,T>>, n:int)
    -> Map<Seq<char>,&'a T>
    decreases n,
{
    if n <= 0 || n > rows.len() { Map::empty() }
    else { asset_prefix(rows,n-1).insert(rows[n-1].asset@,rows[n-1].lineage) }
}

pub(crate) fn staging_assets<'a,T>(rows:&[Consumption<'a,T>]) -> (out:StringHashMap<&'a T>)
    ensures out.well_formed(), out@ == asset_prefix(rows@,rows.len() as int),
{
    let mut assets = StringHashMap::new();
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), assets.well_formed(), assets@ == asset_prefix(rows@,i as int),
        decreases rows.len()-i,
    {
        assets.insert(rows[i].asset.to_string(),rows[i].lineage);
        i += 1;
    }
    assets
}

pub(crate) open spec fn projected<'a>(row:&StageRow, identity:Option<StagedFile<'a>>,
    result:Result<Option<[StagedFile<'a>;2]>,String>) -> bool
{
    if identity matches Some(f) && f.clear && f.path@ == row.source@ {
        result matches Ok(Some(pair)) && pair[0] == identity.unwrap()
            && pair[1].path@ == row.destination@
            && pair[1].digest == pair[0].digest && pair[1].size == pair[0].size
            && pair[1].mode == pair[0].mode && pair[1].clear
    } else {
        result matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected build source differs from staging"@
    }
}

/// An absent asset is unrelated. A selected asset with no source is invalid.
/// Each selected destination carries the entire identity of its source.
pub(crate) fn expected_pair<'a,T,F>(assets:&StringHashMap<&'a T>, row:&'a StageRow, read:F)
    -> (out:Result<Option<[StagedFile<'a>;2]>,String>)
    where F:FnOnce(&'a T)->Option<StagedFile<'a>>,
    requires assets.well_formed(), assets@.contains_key(row.asset@)
        ==> read.requires((assets@[row.asset@],)),
    ensures if assets@.contains_key(row.asset@) {
        exists|f:Option<StagedFile<'a>>|
            #[trigger] read.ensures((assets@[row.asset@],),f) && projected(row,f,out)
    } else { out == Ok(None) },
{
    let Some(asset) = assets.get(row.asset.as_str()) else { return Ok(None); };
    let found = read(*asset);
    assert(read.ensures((*asset,),found));
    if let Some(source) = found {
        if staging::selected_source(Some(source.path),row.source.as_str(),source.clear) {
            let destination = StagedFile { path:row.destination.as_str(), ..source };
            let pair = [source,destination];
            assert(projected(row,found,Ok(Some(pair))));
            return Ok(Some(pair));
        }
    }
    let error = "E_RELEASE_RECEIPT: selected build source differs from staging".to_string();
    assert(projected(row,found,Err(error)));
    Err(error)
}

/// Stable path order makes the last occurrence the same one that a map
/// insertion retains. Never collapse duplicates in the observed receipt.
pub(crate) open spec fn plan_prefix<'a>(files:Seq<StagedFile<'a>>, n:int) -> Seq<StagedFile<'a>>
    decreases n,
{
    if n <= 0 || n > files.len() { seq![] }
    else {
        let prefix = plan_prefix(files,n-1);
        if n < files.len() && files[n-1].path@ == files[n].path@ { prefix }
        else { prefix.push(files[n-1]) }
    }
}

pub(crate) fn distinct_paths<'a>(mut files:Vec<StagedFile<'a>>) -> (out:Vec<StagedFile<'a>>)
    ensures out@ == plan_prefix(files@,files.len() as int),
{
    let ghost original = files@;
    let mut i = 0;
    let mut kept = 0;
    while i < files.len()
        invariant kept <= i <= files.len(), files.len() == original.len(),
            files@.take(kept as int) == plan_prefix(original,i as int),
            forall|j:int| i <= j < files.len() ==> #[trigger] files@[j] == original[j],
        decreases files.len() - i,
    {
        if i+1 == files.len() || !same_text(files[i].path,files[i+1].path) {
            let ghost before = files@;
            let current = files[i];
            files[kept] = current;
            assert(files@.take(kept+1) =~= before.take(kept as int).push(current));
            kept += 1;
        }
        i += 1;
    }
    while files.len() > kept
        invariant kept <= files.len(), files@.take(kept as int) == plan_prefix(original,original.len() as int),
        decreases files.len() - kept,
    {
        let ghost before = files@;
        files.pop();
        assert(files@.take(kept as int) =~= before.take(kept as int));
    }
    assert(files@ =~= files@.take(kept as int));
    files
}

#[verifier::prophetic]
pub(crate) open spec fn bad_path<'a,T,F>(rows:&'a [T], read:F, prefix:Seq<StagedFile<'a>>,
    bad:Option<StagedFile<'a>>) -> bool
    where F:Fn(&'a T)->Option<StagedFile<'a>>,
{
    prefix.len() < rows.len() && read.ensures((&rows[prefix.len() as int],),bad)
        && (bad is None || bad.unwrap().path@.len() == 0)
        && forall|i:int| 0 <= i < prefix.len()
            ==> #[trigger] read.ensures((&rows[i],),Some(prefix[i])) && prefix[i].path@.len() > 0
}

#[verifier::prophetic]
pub(crate) open spec fn invalid_vector<'a,T,F>(rows:&'a [T], read:F) -> bool
    where F:Fn(&'a T)->Option<StagedFile<'a>>,
{
    exists|p:Seq<StagedFile<'a>>,bad:Option<StagedFile<'a>>| #[trigger] bad_path(rows,read,p,bad)
}

/// Decode every file before checking the phase. Missing fields are ordered
/// by the original vector, and repeated observations retain their multiplicity.
pub(crate) fn observed_files<'a,T,F>(files:Option<&'a [T]>, read:F)
    -> (out:Result<Vec<StagedFile<'a>>,String>)
    where F:Fn(&'a T)->Option<StagedFile<'a>>,
    requires forall|v:&'a T| #[trigger] read.requires((v,)),
    ensures match files {
        None => out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing staging file vector"@,
        Some(rows) => match out {
            Ok(values) => values.len() == rows.len() && forall|i:int| 0 <= i < rows.len()
                ==> #[trigger] read.ensures((&rows[i],),Some(values@[i])) && values@[i].path@.len() > 0,
            Err(e) => e@ == "E_RELEASE_RECEIPT: missing path"@
                && invalid_vector(rows,read),
        },
    },
{
    let Some(rows) = files else { return Err("E_RELEASE_RECEIPT: missing staging file vector".to_string()); };
    let mut result = Vec::<StagedFile<'a>>::with_capacity(rows.len());
    let mut i = 0;
    while i < rows.len()
        invariant files == Some(rows), i <= rows.len(), result.len() == i,
            forall|v:&'a T| #[trigger] read.requires((v,)),
            forall|j:int| 0 <= j < i ==> #[trigger] read.ensures((&rows[j],),Some(result@[j]))
                && result@[j].path@.len() > 0,
        decreases rows.len()-i,
    {
        let observed = read(&rows[i]);
        assert(read.ensures((&rows[i as int],),observed));
        let Some(file) = observed else {
            assert(bad_path(rows,read,result@,observed));
            assert(invalid_vector(rows,read));
            return Err("E_RELEASE_RECEIPT: missing path".to_string());
        };
        if file.path.is_empty() {
            assert(bad_path(rows,read,result@,observed));
            assert(invalid_vector(rows,read));
            return Err("E_RELEASE_RECEIPT: missing path".to_string());
        }
        result.push(file);
        i += 1;
    }
    Ok(result)
}

/// File projection and JSON decoding can fail independently. Validate the
/// selected sources before decoding snapshots, and decode all before judging.
pub(crate) fn check_consumption<'a,T:Field,O,F,D>(
    inputs:Result<(&'a str,Vec<Consumption<'a,T>>),String>,
    assets:Option<usize>,selected:Option<usize>, observations:Option<&'a [O]>,
    files:F, decode:D) -> (out:Result<(),String>)
    where F:FnOnce(Vec<Consumption<'a,T>>)->Result<Vec<StagedFile<'a>>,String>,
          D:FnOnce(&'a [O])->Result<Vec<Observation<'a>>,String>,
    requires inputs is Ok && mapped(inputs.unwrap().1@,assets,selected)
            && observations is Some ==> files.requires((inputs.unwrap().1,)),
        forall|expected:Vec<StagedFile<'a>>| inputs is Ok
            && mapped(inputs.unwrap().1@,assets,selected) && observations is Some
            && #[trigger] files.ensures((inputs.unwrap().1,),Ok(expected)) ==> decode.requires((observations.unwrap(),)),
    ensures match inputs {
        Err(e) => out == Err(e),
        Ok((op,rows)) => if !mapped(rows@,assets,selected) {
            out matches Err(e) && e@ == "E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification"@
        } else if observations is None {
            out matches Err(e) && e@ == "E_RELEASE_RECEIPT: missing consumer staging observations"@
        } else {
            (out matches Err(e) && files.ensures((rows,),Err(e))) ||
            exists|expected:Vec<StagedFile<'a>>| #[trigger] files.ensures((rows,),Ok(expected)) && (
                (out matches Err(e) && decode.ensures((observations.unwrap(),),Err(e))) ||
                exists|trace:Vec<Observation<'a>>| #[trigger] decode.ensures((observations.unwrap(),),Ok(trace))
                    && if trace_matches(trace@,op,expected@) { out == Ok(()) } else {
                        out matches Err(e) && e@ == "E_RELEASE_RECEIPT: verification staging phase, file membership or identity differs"@
                    }
            )
        },
    },
{
    let (op,rows) = inputs?;
    if !verifier_inputs(&rows,assets,selected) {
        return Err("E_RELEASE_RECEIPT: selected binary or producer lineage changed after verification".to_string());
    }
    let Some(snapshots) = observations else {
        return Err("E_RELEASE_RECEIPT: missing consumer staging observations".to_string());
    };
    let expected = files(rows)?;
    let trace = decode(snapshots)?;
    if !consumption_trace(&trace,op,&expected) {
        return Err("E_RELEASE_RECEIPT: verification staging phase, file membership or identity differs".to_string());
    }
    Ok(())
}

pub(crate) type Content<'a, T> = (&'a T, &'a T, &'a T);

pub(crate) open spec fn proxy<T: Field>(tool: Content<T>, rustup: Content<T>) -> bool {
    tool.0.equals(rustup.0) && tool.1.equals(rustup.1) && tool.2.equals(rustup.2)
}

fn compiler<'a, T: Field>(observed: Content<'a,T>, rustup: Content<'a,T>, active: Content<'a,T>)
    -> (result: Content<'a,T>)
    ensures result == if proxy(observed, rustup) { active } else { observed },
{
    if observed.0.agrees(rustup.0) && observed.1.agrees(rustup.1) && observed.2.agrees(rustup.2) {
        active
    } else {
        observed
    }
}

pub(crate) fn compiler_pair<'a, T: Field>(rustup: Content<'a,T>, cargo: Content<'a,T>,
    rustc: Content<'a,T>, active_cargo: Content<'a,T>, active_rustc: Content<'a,T>)
    -> (result: (Content<'a,T>, Content<'a,T>))
    ensures
        result.0 == if proxy(cargo, rustup) { active_cargo } else { cargo },
        result.1 == if proxy(rustc, rustup) { active_rustc } else { rustc },
{
    (compiler(cargo, rustup, active_cargo), compiler(rustc, rustup, active_rustc))
}
}
#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, no_symlink_parents};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::delivery::valid_digest as digest;
#[cfg(not(verus_keep_ghost))]
use crate::{
    recipe::{Loaded, Scope, StageRow, Unit},
    staging, transport, verified_recipe as policy,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary cf35cd8bc3a0b37fb137071a08b4ecd13689b91cb2e786676cfd8184736da33a Format the consumer-facing receipt error.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_RECEIPT: {message}")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3599bb93e68b7ec6be3f2714898c48f747f2617036d981803825bf15308cebe1 Decode a required JSON field or decimal producing attempt.
fn text<'a>(value: &'a Value, field: &str) -> Result<&'a str, String> {
    value[field]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| error(format!("missing {field}")))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7de5eb7bdc06ca9a93fbfdddcc5900cc84120d2073d8ede5eba26ab3e95fe5ec Decode a required JSON field or decimal producing attempt.
fn attempt(value: &str) -> Result<u64, String> {
    if !decimal(value) {
        return Err(error("invalid producing attempt"));
    }
    value
        .parse::<u64>()
        .ok()
        .filter(|v| *v > 0)
        .ok_or_else(|| error("invalid producing attempt"))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Local,
    Github,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Lineage {
    pub kind: Kind,
    pub run_id: String,
    pub attempt: String,
    pub job: String,
}

#[cfg(not(verus_keep_ghost))]
impl Lineage {
    // verus-boundary 33f4c0b842fa88a1981377232cd34d0cc87ebf80d35ec21b0018fbac1e1ecf24 Decode the native lineage with run_binding and the attempt parser.
    pub fn validate(&self) -> Result<(), String> {
        attempt(&self.attempt)?;
        if !run_binding(&self.run_id, &self.job) {
            return Err(error("missing original run/job binding"));
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Selection {
    pub job: String,
    pub artifact_id: String,
    pub run_id: String,
    pub attempt: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize)]
pub struct Dependencies {
    pub units: BTreeMap<String, Selection>,
    pub frontend: Option<Selection>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 20398b0c8e6d499db3ee770e3fe5a5e587135ee11987309c6bf9d94267ddb61b Decode the current result and GitHub outputs for compatible.
fn select_row(job: &str, row: &Value, lineage: &Lineage) -> Result<Selection, String> {
    let result = match row["result"].as_str() {
        Some("success") => DependencyResult::Success,
        Some("failure") => DependencyResult::Failure,
        Some("cancelled") => DependencyResult::Cancelled,
        Some("skipped") => DependencyResult::Skipped,
        _ => return Err(error(format!("invalid current dependency result: {job}"))),
    };
    let outputs = &row["outputs"];
    let selection = Selection {
        job: job.into(),
        artifact_id: text(outputs, "artifact_id")?.into(),
        run_id: text(outputs, "run_id")?.into(),
        attempt: text(outputs, "attempt")?.into(),
    };
    if !compatible(
        &result,
        &selection.run_id,
        &lineage.run_id,
        attempt(&selection.attempt)?,
        attempt(&lineage.attempt)?,
        &selection.artifact_id,
        lineage.kind == Kind::Github,
    ) {
        return Err(error(format!(
            "failed or incompatible current dependency: {job}"
        )));
    }
    Ok(selection)
}

/// 原生 needs 精确等于登记的业务依赖与发布工具；工具选择独立保留。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 309f08bfd5b74ef0c85c1af80150f76d6617542ddb36feb977e4c8b0c553e48c Supply an empty retained input for direct dependency selection.
pub fn select(
    loaded: &Loaded,
    scope: Scope<'_>,
    lineage: &Lineage,
    raw: &[u8],
) -> Result<Dependencies, String> {
    select_retained(loaded, scope, lineage, raw, &BTreeMap::new())
}

/// 当前 needs 明确跳过并且沿用计划点名原生产者时，取原选择。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 71f1f70eaeef46eee70d062077e4b97bee7400750f115caedc40b2035eddcf72 Project recipe bindings, JSON rows and retained keys for dependency_source, exact_dependencies, retained_producer and select_dependencies.
pub(crate) fn select_retained(
    loaded: &Loaded,
    scope: Scope<'_>,
    lineage: &Lineage,
    raw: &[u8],
    retained: &BTreeMap<String, Selection>,
) -> Result<Dependencies, String> {
    lineage.validate()?;
    let (id, needs) = match scope {
        Scope::Unit(id) => {
            let unit = loaded.unit(id)?;
            (unit.id(), unit.needs())
        }
        Scope::Collect => (
            loaded.recipe.collector.id.as_str(),
            loaded.recipe.collector.needs.as_slice(),
        ),
    };
    let local = lineage.kind == Kind::Local;
    let matching: Vec<_> = if local {
        Vec::new()
    } else {
        loaded
            .recipe
            .native_jobs
            .iter()
            .filter(|(_, b)| {
                delivery::text_fields(&[(b.get(id).map(String::as_str), &lineage.job)])
            })
            .collect()
    };
    let (bindings, frontend) =
        match dependency_source(local, &lineage.job, id, &matching).map_err(error)? {
            None => (
                needs.iter().map(|id| (id.clone(), id.clone())).collect(),
                None,
            ),
            Some(&(platform, bindings)) => (
                bindings.clone(),
                Some(loaded.recipe.native_frontends[platform].job.as_str()),
            ),
        };
    let input = crate::codec::json(raw)?;
    let rows = input
        .as_object()
        .ok_or_else(|| error("current dependency input must be an object"))?;
    let mut jobs: BTreeSet<_> = needs
        .iter()
        .map(|id| {
            bindings
                .get(id)
                .map(String::as_str)
                .ok_or_else(|| error("missing native dependency binding"))
        })
        .collect::<Result<_, _>>()?;
    // Every successful selection has the bound job. The frontend is current only.
    let covered = retained.keys().all(|job| jobs.contains(job.as_str()));
    if let Some(job) = frontend {
        jobs.insert(job);
    }
    let exact = exact_dependencies(jobs.len(), rows.len(), || {
        jobs.iter().all(|job| rows.contains_key(*job))
    });
    let selected = select_dependencies(
        exact,
        needs,
        |id| {
            let job = &bindings[id];
            retained.get(job).map(|origin| {
                let row = &rows[job];
                let outputs = row["outputs"]
                    .as_object()
                    .ok_or_else(|| error("missing skipped job outputs"))?;
                if !retained_producer(
                    lineage.kind == Kind::Github,
                    row["result"] == "skipped",
                    outputs.values().all(|value| value == ""),
                    origin.job == *job,
                    origin.run_id == lineage.run_id,
                    origin.run_id.as_bytes(),
                    origin.artifact_id.as_bytes(),
                    origin.attempt.as_bytes(),
                ) {
                    return Err(error(format!(
                        "skipped dependency differs from retained producer: {job}"
                    )));
                }
                Ok(origin.clone())
            })
        },
        |id| {
            let job = &bindings[id];
            select_row(job, &rows[job], lineage)
        },
        covered,
    )?;
    Ok(Dependencies {
        units: needs.iter().cloned().zip(selected).collect(),
        frontend: frontend
            .map(|job| select_row(job, &rows[job], lineage))
            .transpose()?,
    })
}

/// 只读普通、无链接的已登记原件；先核长度与摘要，再交给调用方读取。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5230f36ac322c030a16a36991c87d6364e6605f6fc05338a77b70117d2ebed91 Read original disk metadata and bytes for original_metadata and same_content.
pub fn original(directory: &Path, declaration: &Value) -> Result<PathBuf, String> {
    let path = no_symlink_parents(directory, text(declaration, "path")?)?;
    let metadata = fs::symlink_metadata(&path).map_err(error)?;
    let expected_size = declaration["size"]
        .as_u64()
        .ok_or_else(|| error("missing original size"))?;
    let expected_sha = text(declaration, "sha256")?;
    if !original_metadata(
        metadata.is_file(),
        digest(expected_sha),
        metadata.len(),
        expected_size,
    ) {
        return Err(error(
            "original file type, length or digest declaration differs",
        ));
    }
    let (sha, size) = file_identity(&path)?;
    if !policy::same_content(&sha, size, expected_sha, expected_size) {
        return Err(error("original process/input bytes changed"));
    }
    Ok(path)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bc5feb8ab9231ad0d6061374e63c84a07f965ef0d3b2db7b6c105a7b2e55cb26 Supply raw fields and platform path absoluteness to tool_identity.
fn executable(value: &Value) -> Result<(), String> {
    let path = value["path"].as_str();
    if let Some(reason) = tool_identity(
        path,
        path.is_some_and(|p| Path::new(p).is_absolute()),
        value["size"].as_u64(),
        value["mode"].as_u64(),
        value["sha256"].as_str(),
    ) {
        return Err(reason.to_string());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1fcf044b965b51c277c38c07ca015595d6c5e00825145adc4447c20a8023e472 Project the recorded argv array and its text fields for arguments.
fn argv(process: &Value, expected: &[String]) -> Result<(), String> {
    arguments(
        process["argv"].as_array().map(Vec::as_slice),
        expected,
        Value::as_str,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b37ccea9e8c97b5489d3c71e7bda2f14436c6798b5c9ea129975bb814b47bd6e Read the original captured stream as UTF-8.
fn observed_text(directory: &Path, process: &Value) -> Result<String, String> {
    String::from_utf8(fs::read(original(directory, &process["stdout"])?).map_err(error)?)
        .map_err(error)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 508a40f42fe8af087d3ed6a525fb740d32cd716cda851a2d8167d30be5ed6596 Resolve the registered action and project JSON declarations, phase labels and keys for tool_source, compiler_rows and check_tools.
fn tools<'a>(
    loaded: &Loaded,
    unit: &Unit,
    receipt: &'a Value,
    rows: &'a [Value],
) -> Result<(&'a Value, CompilerRows<'a, Value>), String> {
    let rust = policy::requires_rust(&unit.invocation());
    let action = unit.operation().map(|op| loaded.actions[op].tool.as_str());
    let execution = &receipt["execution_tools"];
    let identities = tool_source(
        rust,
        action,
        receipt["action_tool"].as_str(),
        execution,
        receipt
            .get("toolchain")
            .map(|toolchain| &toolchain["tools"]),
    )?;
    let groups = compiler_rows(rust, rows, |row| row["phase"].as_str())?;
    let keys = identities
        .as_object()
        .map(|m| m.keys().map(String::as_str).collect::<Vec<_>>());
    check_tools(
        rust,
        action,
        keys.as_deref(),
        execution,
        identities,
        |_, name| executable(&identities[*name]),
    )?;
    Ok((identities, groups))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 94071e7125f8a654c022b4e923dbffe71fa7c38cbb90029f042d9265a5971cf4 Project the registered Rust invocation, environment, verified compiler row groups and JSON identities for check_toolchain. Compare argv and decode original streams with compiler_observations.
fn verify_toolchain(
    loaded: &Loaded,
    unit: &Unit,
    directory: &Path,
    receipt: &Value,
    groups: CompilerRows<'_, Value>,
    identities: &Value,
) -> Result<(), String> {
    if !policy::requires_rust(&unit.invocation()) {
        return Ok(());
    }
    let cfg = &loaded.recipe;
    use Check::*;
    let toolchain = &receipt["toolchain"];
    let active = &toolchain["active_compilers"];
    let names = active.as_object();
    let rustup = text(&identities["rustup"], "path")?;
    let CompilerRows {
        installs,
        versions,
        selectors,
    } = groups;
    let t = Toolchain {
        setting: cfg.rust_incremental,
        observed: receipt["environment"]["CARGO_INCREMENTAL"].as_str(),
        expected: cfg.rust_toolchain.as_bytes(),
        rustc: toolchain["versions"]["rustc"]
            .as_str()
            .filter(|s| !s.is_empty())
            .map(str::as_bytes),
        installs: installs.len(),
        versions: versions.len(),
        selectors: selectors.len(),
        active: names.map(|m| (m.len(), m.contains_key("cargo"), m.contains_key("rustc"))),
        direct: receipt["environment"].get("RUSTC").map(|rustc| {
            (
                *rustc == active["rustc"]["path"],
                identities["cargo"] == active["cargo"],
                identities["rustc"] == active["rustc"],
            )
        }),
    };
    check_toolchain(&t, |step, index, name| match step {
        Install => argv(
            installs[0],
            &execution::install_args(rustup, &cfg.rust_toolchain, &cfg.rust_components),
        ),
        Version => argv(
            versions[index],
            &execution::version_args(text(&identities[name], "path")?),
        ),
        Selector => argv(
            selectors[index],
            &execution::selector_args(rustup, &cfg.rust_toolchain, name),
        ),
        Executable => executable(&active[name]),
        Streams => {
            if compiler_observations(
                || {
                    Ok::<_, String>(same_text(
                        observed_text(directory, versions[index])?.trim(),
                        text(&toolchain["versions"], name)?,
                    ))
                },
                || {
                    Ok(same_text(
                        observed_text(directory, selectors[index])?.trim(),
                        text(&active[name], "path")?,
                    ))
                },
            )? {
                Ok(())
            } else {
                Err(error(
                    "original compiler observation differs from selected receipt",
                ))
            }
        }
    })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub struct Verified {
    pub directory: PathBuf,
    pub receipt: Value,
    pub sha256: String,
}

#[cfg(not(verus_keep_ghost))]
pub struct Imported {
    pub original: Verified,
    pub asset: String,
    pub lineage: Value,
}

/// 所选原回执和 tar 共用一条消费路径；不另造未经回执校验的导入入口。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5fed6fee49fd5c8e3bb8d9d46342a3f0b9a67aa15f44c456d9752ea48f132a07 Project the selected JSON and plan, supply the reader and archive IO, then serialize the imported lineage.
pub fn import_build(
    loaded: &Loaded,
    root: &Path,
    context: &Value,
    parent: &Lineage,
    unit: &Unit,
    selection: &Selection,
) -> Result<Imported, String> {
    let (asset, verified) = read_build(unit, |selected| {
        read(loaded, root, context, parent, selected, selection)
    })?;
    let declared = &verified.receipt["assets"];
    let identity = &declared[asset];
    let transport = &verified.receipt["transport"];
    let member = declared.as_object().map(|members| BuildMember {
        count: members.len(),
        key: members.keys().next().map(String::as_str),
        path: identity["path"].as_str(),
        file: staged_file(&loaded.plan.assets[asset], identity),
        archive: transport["path"].as_str(),
        digest: transport["sha256"].as_str(),
        size: transport["size"].as_u64(),
    });
    import_member(
        asset,
        member,
        |name| no_symlink_parents(&verified.directory, name),
        |file, archive, executable, source| {
            transport::import(&file, &archive, &executable, root, source).map(|_| ())
        },
    )?;
    let lineage = json!({"receipt_sha256":verified.sha256,"transport":transport,"identity":identity,"selection":selection});
    Ok(Imported {
        original: verified,
        asset: asset.to_owned(),
        lineage,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e39893c09f0c78150bf49b7803ce4551be63eda1ed576ab249e9d6afcbe5df22 Project borrowed JSON fields and distinguish an explicit null error from a missing field.
pub(crate) fn staged_file<'a>(path: &'a str, file: &'a Value) -> StagedFile<'a> {
    StagedFile {
        path,
        digest: file["sha256"].as_str(),
        size: file["size"].as_u64(),
        mode: file["mode"].as_u64(),
        clear: file.get("error") == Some(&Value::Null),
    }
}

/// collector 核每项验证实际使用的资产向量，避免改换生产者后沿用旧成功。
#[cfg(not(verus_keep_ghost))]
// verus-boundary e7cf986c9f31a547aaed397602b4b7a4f101ea2b50b597c5e93c34c631db43ea Supply recipe and JSON lookups for resolve_inputs. Decode file fields, flatten pairs and sort paths for distinct_paths and check_consumption.
pub fn verify_consumption(
    loaded: &Loaded,
    verified: &Verified,
    assets: &Value,
) -> Result<(), String> {
    let receipt = &verified.receipt;
    let id = text(&receipt["unit"], "id")?;
    let unit = loaded.unit(id)?;
    let used = receipt["assets"].as_object();
    let selected = receipt["selected"].as_object();
    let lookups = Lookups {
        unit: |need: &str| loaded.unit(need),
        lineage: |asset: &str| assets.get(asset).map(|value| (value, &value["selection"])),
        used: |asset: &str| {
            used.and_then(|m| m.get_key_value(asset))
                .map(|(key, v)| (key.as_str(), v))
        },
        selected: |need: &str| {
            selected
                .and_then(|m| m.get_key_value(need))
                .map(|(key, v)| (key.as_str(), v))
        },
    };
    let file: fn(&Value) -> Option<StagedFile> =
        |value| value["path"].as_str().map(|path| staged_file(path, value));
    check_consumption(
        resolve_inputs(unit, &lookups),
        used.map(|m| m.len()),
        selected.map(|m| m.len()),
        receipt["consumer_staging"]["observations"]
            .as_array()
            .map(Vec::as_slice),
        |inputs| {
            let assets = staging_assets(&inputs);
            let pairs = staging::select_bindings(true, &loaded.staging, |row| {
                expected_pair(&assets, row, |asset| file(&asset["identity"]))
            })?;
            let mut files = pairs.into_flattened();
            files.sort_by_key(|file| file.path);
            Ok(distinct_paths(files))
        },
        |observations| {
            observations
                .iter()
                .map(|snapshot| {
                    let mut files =
                        observed_files(snapshot["files"].as_array().map(Vec::as_slice), file)?;
                    files.sort_unstable_by_key(|file| file.path);
                    Ok(Observation {
                        phase: snapshot["phase"].as_str(),
                        operation: snapshot["operation"].as_str(),
                        null_operation: snapshot["operation"].is_null(),
                        matches: snapshot["matches"].as_bool(),
                        files,
                    })
                })
                .collect::<Result<Vec<_>, String>>()
        },
    )
}

#[cfg(not(verus_keep_ghost))]
impl Field for Value {
    // verus-boundary 9409d04c6fb6bc222d9bf34555c7329fa7579ee3cd3650d9bc57e34267048522 Compare original JSON values including missing fields projected as null.
    fn agrees(&self, rhs: &Self) -> bool {
        self == rhs
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f0ddb9f46604a9f307cfe80311a6ea46690629579592c16f77bd5a987c56e1c Borrow the digest, size and mode from a decoded tool or package member without interpreting the path.
pub(crate) fn content(value: &Value) -> Content<'_, Value> {
    (&value["sha256"], &value["size"], &value["mode"])
}

#[cfg(not(verus_keep_ghost))]
impl Verified {
    /// Git 和 rustup 身份逐回执核验；rustup 的编译器代理按实际编译器比较。
    // verus-boundary 8baf42f909feee419aa4503b94a52474ac63363f3c2cfb4486a2e1d600627c4b Serialize the observed compiler identity fields.
    pub fn compiler_fingerprint(&self) -> Option<Value> {
        let toolchain = self.receipt.get("toolchain")?;
        let observed = &toolchain["tools"];
        let active = &toolchain["active_compilers"];
        let cargo = content(&active["cargo"]);
        let rustc = content(&active["rustc"]);
        let (cargo_tool, rustc_tool) = compiler_pair(
            content(&observed["rustup"]),
            content(&observed["cargo"]),
            content(&observed["rustc"]),
            cargo,
            rustc,
        );
        let fields = |(sha256, size, mode): Content<'_, Value>| json!({"sha256":sha256,"size":size,"mode":mode});
        Some(json!({"versions":toolchain["versions"],
            "incremental":self.receipt["environment"]["CARGO_INCREMENTAL"],
            "tools":{"cargo":fields(cargo_tool),"rustc":fields(rustc_tool)},
            "active_compilers":{"cargo":fields(cargo),"rustc":fields(rustc)}}))
    }
}

/// parent 是当前消费任务，selection 已由当前 needs 选择；不读漂移 latest。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 56b36ad7fca6ebb6e77b0f1710ac3ec0f73d68c7d4929a2bbd8f339c9ff11313 Supply the filesystem frontend validator to the receipt reader.
pub fn read(
    loaded: &Loaded,
    root: &Path,
    context: &Value,
    parent: &Lineage,
    unit: &Unit,
    selection: &Selection,
) -> Result<Verified, String> {
    let directory = no_symlink_parents(root, unit.handoff())?;
    read_at(
        loaded,
        directory,
        context,
        parent,
        unit,
        selection,
        |directory, declared, source, selected| {
            crate::frontend::validate_metadata(
                root,
                directory,
                declared,
                &crate::bootstrap::native_platform(loaded.recipe.limits.unit_seconds)?,
                source,
                selected,
                loaded.recipe.limits.unit_seconds,
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a36c9236df4c9edf211f08b54e3f5c58e5704a2b88ac6a5a118a524fcc532b2 Supply process fields, trimmed UTF-8 or raw streams and recipe lookups to check_record, frontend_manifest, bind_frontend, tools, phase, check_source, source_call, verify_toolchain and unit_call.
pub(crate) fn read_at(
    loaded: &Loaded,
    directory: PathBuf,
    context: &Value,
    parent: &Lineage,
    unit: &Unit,
    selection: &Selection,
    validate_frontend: impl FnOnce(
        &Path,
        &crate::recipe::NativeFrontend,
        &crate::bootstrap::SourceObservation,
        &Selection,
    ) -> Result<Value, String>,
) -> Result<Verified, String> {
    parent.validate()?;
    if !compatible(
        &DependencyResult::Success,
        &selection.run_id,
        &parent.run_id,
        attempt(&selection.attempt)?,
        attempt(&parent.attempt)?,
        &selection.artifact_id,
        parent.kind == Kind::Github,
    ) {
        return Err(error("incompatible selected producer"));
    }
    let receipt_path = no_symlink_parents(&directory, "receipt.json")?;
    if !fs::symlink_metadata(&receipt_path)
        .map_err(error)?
        .is_file()
    {
        return Err(error("receipt is not a regular file"));
    }
    let bytes = fs::read(&receipt_path).map_err(error)?;
    let sha256 = crate::files::sha256(&bytes);
    if !original_digest(parent.kind == Kind::Github, &selection.artifact_id, &sha256) {
        return Err(error("selected local original receipt digest mismatch"));
    }
    let receipt = crate::codec::json(&bytes)?;
    if !passed_unit(
        receipt["schema"].as_str(),
        receipt["status"].as_str(),
        receipt.get("failure") == Some(&Value::Null),
        receipt["context"] == *context,
        receipt["unit"] == unit.value(),
    ) {
        return Err(error("incompatible or failed selected receipt"));
    }
    let lineage: Lineage = serde_json::from_value(receipt["lineage"].clone()).map_err(error)?;
    lineage.validate()?;
    let rows = receipt["processes"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    check_record(
        &Producer {
            job: &lineage.job,
            run: &lineage.run_id,
            attempt: attempt(&lineage.attempt)?,
            github: lineage.kind == Kind::Github,
        },
        &Producer {
            job: &selection.job,
            run: &selection.run_id,
            attempt: attempt(&selection.attempt)?,
            github: parent.kind == Kind::Github,
        },
        receipt["started_ns"].as_u64(),
        receipt["finished_ns"].as_u64(),
        loaded.recipe.limits.unit_seconds,
        rows,
        |row| row["exit_code"].as_i64(),
        |row, stream| original(&directory, &row[stream]).map(|_| ()),
        || {
            let input =
                fs::read(original(&directory, &receipt["dependency_input"])?).map_err(error)?;
            let origins: BTreeMap<String, Selection> = match receipt.get("retained_selections") {
                None => BTreeMap::new(),
                Some(origins) => serde_json::from_value(origins.clone()).map_err(error)?,
            };
            let selected =
                select_retained(loaded, Scope::Unit(unit.id()), &lineage, &input, &origins)?;
            let agrees = selection_matches(
                &receipt["selected"],
                &json!(selected.units),
                &receipt["frontend_selection"],
                || json!(selected.frontend),
            );
            let reference = &receipt["frontend_input"];
            let checked = frontend_manifest(
                agrees,
                selected.frontend.as_ref(),
                (reference, reference["path"].as_str()),
                context["source_commit"].as_str(),
                context["source_tree"].as_str(),
                |input| original(&directory, input).map(|_| ()),
                |front| frontend::declaration(loaded, front),
                |relative, declared, source, front| {
                    validate_frontend(&directory.join(relative), declared, &source, front)
                },
            );
            bind_frontend(checked, context, |record, key| {
                transport::ExecutableIdentity::from_receipt(&record[key])
            })
        },
        || {
            let (identities, groups) = tools(loaded, unit, &receipt, rows)?;
            let git = text(&identities["git"], "path")?;
            let select = |name: &str| phase(rows, name, |p| p["phase"].as_str());
            check_source(
                text(context, "source_commit")?,
                text(context, "source_tree")?,
                |name, expected| {
                    let process = select(name)?;
                    source_call(
                        git,
                        expected,
                        |args| argv(process, &args),
                        || observed_text(&directory, process).map(|s| s.trim().to_owned()),
                        || fs::read(original(&directory, &process["stdout"])?).map_err(error),
                    )
                },
            )?;
            verify_toolchain(loaded, unit, &directory, &receipt, groups, identities)?;
            let (process, expected) = unit_call(
                unit,
                |name| {
                    let row = select(name)?;
                    Ok((row, row["operation"].as_str()))
                },
                || Ok(text(&identities["cargo"], "path")?.into()),
                |operation| {
                    let action = &loaded.actions[operation];
                    Ok((
                        text(&identities[&action.tool], "path")?.into(),
                        action.argv.as_slice(),
                    ))
                },
            )?;
            argv(process, &expected)
        },
    )?;
    Ok(Verified {
        directory,
        receipt,
        sha256,
    })
}
