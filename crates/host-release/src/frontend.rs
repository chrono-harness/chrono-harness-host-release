//! 发布工具自己的生产与消费证据；复用 bootstrap 原报告及现有单执行物运输。
#[cfg(verus_keep_ghost)]
use super::{
    bootstrap::SourceObservation,
    same_content, same_executable, same_text,
    transport::{ArchiveIdentity, ExecutableIdentity, PackedExecutable},
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{same_content, same_executable, same_text};
use std::collections::VecDeque;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn required_frontend_text<'a>(value: Option<&'a str>, key: &str, nonempty: bool)
    -> (out: Result<&'a str, String>)
    ensures match value {
        Some(text) if !nonempty || text@.len() > 0 => out == Ok(text),
        _ => out matches Err(e) && e@ == "E_RELEASE_FRONTEND: missing "@ + key@,
    },
{
    if let Some(text) = value {
        if !nonempty || !text.is_empty() { return Ok(text); }
    }
    let mut message = "E_RELEASE_FRONTEND: missing ".to_string();
    message.push_str(key);
    Err(message)
}

/// Registration order matters when traversing the configured rows.
pub(crate) fn frontend_job<'a, T>(rows: &[(&str, &'a T)], job: &str) -> (out: Option<&'a T>)
    ensures match out {
        None => forall|i:int| 0 <= i < rows.len() ==> (#[trigger] rows@[i]).0@ != job@,
        Some(found) => exists|i:int| 0 <= i < rows.len()
            && (#[trigger] rows@[i]).0@ == job@ && rows@[i].1 == found
            && (forall|j:int| 0 <= j < i ==> (#[trigger] rows@[j]).0@ != job@),
    },
{
    let mut index = 0;
    while index < rows.len()
        invariant index <= rows.len(),
            forall|i:int| 0 <= i < index ==> (#[trigger] rows@[i]).0@ != job@,
        decreases rows.len() - index,
    {
        let (name, declaration) = rows[index];
        if same_text(name, job) { return Some(declaration); }
        index += 1;
    }
    None
}

#[verifier::prophetic]
pub(crate) open spec fn metadata_record<M,T,N,V,I>(
    files:M, row:T, name:N, validate:V, insert:I, out:Result<M,String>) -> bool
    where N:Fn(&T)->Option<String>, V:Fn(&T)->Result<(),String>,
        I:Fn(M,String,T)->(M,bool),
{
    match out {
        Ok(next) => exists|key:String| #[trigger] name.ensures((&row,),Some(key))
            && validate.ensures((&row,),Ok(())) && insert.ensures((files,key,row),(next,true)),
        Err(e) => (name.ensures((&row,),None) && e@ == "E_RELEASE_FRONTEND: missing path"@)
            || exists|key:String| #[trigger] name.ensures((&row,),Some(key)) && (
                validate.ensures((&row,),Err(e))
                || (validate.ensures((&row,),Ok(()))
                    && e@ == "E_RELEASE_FRONTEND: duplicate frontend metadata path"@
                    && exists|next:M| #[trigger] insert.ensures((files,key,row),(next,false)))),
    }
}

/// An original is validated before it can claim its destination name.
pub(crate) fn record_metadata<M,T,N,V,I>(files:M, row:T, name:&N, validate:&V, insert:&I)
    -> (out: Result<M, String>)
    where N:Fn(&T)->Option<String>, V:Fn(&T)->Result<(),String>,
        I:Fn(M,String,T)->(M,bool),
    requires
        name.requires((&row,)),
        forall|key:String| #[trigger] name.ensures((&row,),Some(key))
            ==> validate.requires((&row,)),
        forall|key:String| #[trigger] name.ensures((&row,),Some(key))
            && validate.ensures((&row,),Ok(()))
            ==> insert.requires((files,key,row)),
    ensures metadata_record(files,row,*name,*validate,*insert,out),
{
    let Some(expected) = name(&row) else {
        return Err("E_RELEASE_FRONTEND: missing path".to_string());
    };
    assert(name.ensures((&row,),Some(expected)));
    let checked = validate(&row);
    assert(validate.ensures((&row,),checked));
    checked?;
    let (next, inserted) = insert(files,expected,row);
    assert(insert.ensures((files,expected,row),(next,inserted)));
    if inserted { Ok(next) }
    else { Err("E_RELEASE_FRONTEND: duplicate frontend metadata path".to_string()) }
}

#[verifier::prophetic]
pub(crate) open spec fn metadata_prefix<M,T,N,V,I>(
    rows:Seq<T>, states:Seq<M>, name:N, validate:V, insert:I) -> bool
    where N:Fn(&T)->Option<String>, V:Fn(&T)->Result<(),String>,
        I:Fn(M,String,T)->(M,bool),
{
    states.len() > 0 && states.len() <= rows.len() + 1
        && forall|i:int| 0 <= i < states.len() - 1 ==>
            #[trigger] metadata_record(states[i],rows[i],name,validate,insert,Ok(states[i+1]))
}

/// Traverse the actual bootstrap row and then each stream in response order.
/// Move records through the table and stop on the first failed record.
pub(crate) fn collect_metadata<M,T,N,V,I>(seed:M, bootstrap:T, streams:VecDeque<T>,
    name:N, validate:V, insert:I) -> (out:Result<M,String>)
    where N:Fn(&T)->Option<String>, V:Fn(&T)->Result<(),String>,
        I:Fn(M,String,T)->(M,bool),
    requires
        forall|row:&T| #[trigger] name.requires((row,)),
        forall|row:&T,key:String| #[trigger] name.ensures((row,),Some(key))
            ==> validate.requires((row,)),
        forall|files:M,key:String,row:T| name.ensures((&row,),Some(key))
            && validate.ensures((&row,),Ok(())) ==> #[trigger] insert.requires((files,key,row)),
    ensures
        exists|states:Seq<M>| #[trigger] metadata_prefix(seq![bootstrap] + streams@,states,name,validate,insert)
            && states[0] == seed
            && match out {
                Ok(files) => states.len() as int == streams@.len() as int + 2 && states.last() == files,
                Err(e) => states.len() as int <= streams@.len() as int + 1
                    && metadata_record(states.last(),(seq![bootstrap] + streams@)[states.len()-1],
                        name,validate,insert,Err(e)),
            },
{
    let ghost rows = seq![bootstrap] + streams@;
    let ghost count = streams@.len();
    let ghost mut prefix = seq![seed];
    let first = record_metadata(seed,bootstrap,&name,&validate,&insert);
    let mut files = match first {
        Ok(next) => next,
        Err(e) => {
            assert(metadata_prefix(rows,prefix,name,validate,insert));
            assert(metadata_record(prefix.last(),rows[prefix.len()-1],name,validate,insert,Err(e)));
            return Err(e);
        },
    };
    proof {
        prefix = prefix.push(files);
        assert(metadata_prefix(rows,prefix,name,validate,insert));
    }
    let mut pending = streams;
    while pending.len() != 0
        invariant
            metadata_prefix(rows,prefix,name,validate,insert),
            prefix[0] == seed, prefix.last() == files,
            rows == seq![bootstrap] + streams@,
            count == streams@.len(),
            pending@ == rows.skip(prefix.len() - 1),
            forall|row:&T| #[trigger] name.requires((row,)),
            forall|row:&T,key:String| #[trigger] name.ensures((row,),Some(key))
                ==> validate.requires((row,)),
            forall|state:M,key:String,row:T| name.ensures((&row,),Some(key))
                && validate.ensures((&row,),Ok(())) ==> #[trigger] insert.requires((state,key,row)),
        decreases pending.len(),
    {
        let ghost i = prefix.len() - 1;
        let row = pending.pop_front().unwrap();
        assert(row == rows[i]);
        let result = record_metadata(files,row,&name,&validate,&insert);
        assert(metadata_record(files,row,name,validate,insert,result));
        let next = match result {
            Ok(next) => next,
            Err(e) => {
                assert(metadata_prefix(rows,prefix,name,validate,insert));
                assert(prefix.len() <= count + 1);
                assert(metadata_record(prefix.last(),rows[prefix.len()-1],name,validate,insert,Err(e)));
                let failed = Err(e);
                assert(exists|states:Seq<M>| #[trigger] metadata_prefix(seq![bootstrap] + streams@,states,name,validate,insert)
                    && states[0] == seed && match failed {
                        Ok(files) => states.len() as int == streams@.len() as int + 2 && states.last() == files,
                        Err(diagnostic) => states.len() as int <= streams@.len() as int + 1
                            && metadata_record(states.last(),(seq![bootstrap] + streams@)[states.len()-1],
                                name,validate,insert,Err(diagnostic)),
                    }) by {
                    assert(rows == seq![bootstrap] + streams@);
                    assert(failed == Err(e));
                    assert(metadata_prefix(seq![bootstrap] + streams@,prefix,name,validate,insert));
                    assert(metadata_record(prefix.last(),rows[prefix.len()-1],name,validate,insert,Err(e)));
                }
                return failed;
            },
        };
        proof {
            let more = prefix.push(next);
            assert forall|j:int| 0 <= j < more.len() - 1 implies
                #[trigger] metadata_record(more[j],rows[j],name,validate,insert,Ok(more[j+1])) by {
                if j < i {
                    assert(metadata_record(prefix[j],rows[j],name,validate,insert,Ok(prefix[j+1])));
                }
            }
            prefix = more;
            assert(pending@ =~= rows.skip(prefix.len()-1));
        }
        files = next;
    }
    assert(metadata_prefix(rows,prefix,name,validate,insert));
    assert(prefix.len() == count + 2);
    Ok(files)
}

/// The manifest must be identified before decoding it, and the original
/// bootstrap bytes are the only input permitted to supply its stream list.
pub(crate) fn metadata_sources<H,T,M,B,Q>(identity:Result<H,String>, manifest:M, bootstrap:B, query:Q)
    -> (out:Result<(H,T,VecDeque<T>),String>)
    where M:FnOnce()->Result<T,String>, B:FnOnce(&T)->Result<Vec<u8>,String>,
        Q:FnOnce(Vec<u8>)->Result<VecDeque<T>,String>,
    requires
        identity is Ok ==> manifest.requires(()),
        forall|row:T| identity is Ok && #[trigger] manifest.ensures((),Ok(row))
            ==> bootstrap.requires((&row,)),
        forall|row:T,raw:Vec<u8>| identity is Ok && #[trigger] manifest.ensures((),Ok(row))
            && #[trigger] bootstrap.ensures((&row,),Ok(raw)) ==> query.requires((raw,)),
    ensures match identity {
        Err(e) => out == Err(e),
        Ok(id) => (out matches Err(e) && manifest.ensures((),Err(e)))
            || exists|row:T| #[trigger] manifest.ensures((),Ok(row))
                && ((out matches Err(e) && bootstrap.ensures((&row,),Err(e)))
                    || exists|raw:Vec<u8>| #[trigger] bootstrap.ensures((&row,),Ok(raw))
                        && match out {
                            Err(e) => query.ensures((raw,),Err(e)),
                            Ok(triple) => triple.0 == id && triple.1 == row
                                && query.ensures((raw,),Ok(triple.2)),
                        }),
    },
{
    let id = identity?;
    let manifest = manifest();
    let row = manifest?;
    let raw = bootstrap(&row);
    assert(bootstrap.ensures((&row,),raw));
    let raw = raw?;
    let streams = query(raw);
    assert(query.ensures((raw,),streams));
    Ok((id,row,streams?))
}

/// A missing parent wins before inspecting the filename. No filesystem
/// identity may be observed without both components of the original path.
pub(crate) fn observe_frontend<P,N,T,F,R>(parent:Option<P>, name:F, read:R)
    -> (out:Result<T,String>)
    where F:FnOnce()->Option<N>, R:FnOnce(P,N)->Result<T,String>,
    requires
        parent is Some ==> name.requires(()),
        forall|n:N| parent is Some && #[trigger] name.ensures((),Some(n))
            ==> read.requires((parent.unwrap(),n)),
    ensures match parent {
        None => out matches Err(e) && e@ == "missing frontend parent"@,
        Some(parent) => (name.ensures((),None) && (out matches Err(e) && e@ == "invalid frontend filename"@))
            || exists|n:N| #[trigger] name.ensures((),Some(n)) && read.ensures((parent,n),out),
    },
{
    let Some(parent) = parent else {
        return Err("missing frontend parent".to_string());
    };
    let name = name();
    let Some(name) = name else {
        return Err("invalid frontend filename".to_string());
    };
    read(parent,name)
}

pub(crate) fn retain_list<T, D, C>(listed: Result<T,String>, create: D, copy: C)
    -> (out: Result<T,String>)
    where D: FnOnce() -> Result<(),String>, C: FnOnce(&T) -> Result<(),String>,
    requires listed is Ok ==> create.requires(()),
        listed is Ok && create.ensures((),Ok(())) ==> copy.requires((&listed.unwrap(),)),
    ensures match listed {
        Err(e) => out == Err(e),
        Ok(files) => (out matches Err(e) && create.ensures((),Err(e)))
            || (create.ensures((),Ok(())) && (
                (out == Ok(files) && copy.ensures((&files,),Ok(())))
                || (out matches Err(e) && copy.ensures((&files,),Err(e))))),
    },
{
    let listed = listed?;
    let made = create();
    assert(create.ensures((),made));
    made?;
    let copied = copy(&listed);
    assert(copy.ensures((&listed,),copied));
    copied?;
    Ok(listed)
}

pub(crate) fn retained_record<T: super::receipt::Field>(expected: &T, written: Result<T,String>)
    -> (out: Result<(),String>)
    ensures match written {
        Err(e) => out == Err(e),
        Ok(actual) => if actual.equals(expected) { out == Ok(()) }
            else { out matches Err(e) && e@ == "E_RELEASE_FRONTEND: frontend metadata changed during retention"@ },
    },
{
    if written?.agrees(expected) { Ok(()) }
    else { Err("E_RELEASE_FRONTEND: frontend metadata changed during retention".to_string()) }
}

pub fn artifact_paths(executable: &str, expected_executable: &str, report: &str, expected_report: &str, archive: &str) -> (valid: bool)
    ensures valid == (executable@ == expected_executable@ && report@ == expected_report@ && archive@ == "executable.tar"@),
{
    same_text(executable, expected_executable) && same_text(report, expected_report)
        && same_text(archive, "executable.tar")
}

/// Cargo can start the built copy with a different mode. Only the installed
/// copy supplies the mode for the archive and the consumer manifest.
pub(crate) struct Producer<P> {
    pub source: SourceObservation,
    pub installed: ExecutableIdentity,
    pub metadata: P,
}

pub(crate) open spec fn content_matches(a: &ExecutableIdentity, b: &ExecutableIdentity) -> bool {
    a.sha256@ == b.sha256@ && a.size == b.size
}

pub(crate) open spec fn executable_matches(a: &ExecutableIdentity, b: &ExecutableIdentity) -> bool {
    content_matches(a,b) && a.mode == b.mode
}

pub(crate) fn same(a: &ExecutableIdentity, b: &ExecutableIdentity) -> (yes: bool)
    ensures yes == executable_matches(a,b),
{
    same_executable(&a.sha256, a.size, a.mode, &b.sha256, b.size, b.mode)
}

pub(crate) open spec fn field(a: &Option<String>) -> Option<Seq<char>> {
    match a { Some(s) => Some(s@), None => None }
}

fn same_field(a: &Option<String>, b: &Option<String>) -> (yes: bool)
    ensures yes == (field(a) == field(b)),
{
    match (a,b) {
        (Some(x), Some(y)) => same_text(x,y),
        (None, None) => true,
        _ => false,
    }
}

pub(crate) open spec fn unchanged(a: &SourceObservation, b: &SourceObservation) -> bool {
    field(&a.commit) == field(&b.commit) && field(&a.tree) == field(&b.tree)
        && a.dirty == b.dirty && field(&a.error) == field(&b.error)
}

pub(crate) fn same_source(a: &SourceObservation, b: &SourceObservation) -> (yes: bool)
    ensures yes == unchanged(a,b),
{
    same_field(&a.commit,&b.commit) && same_field(&a.tree,&b.tree)
        && a.dirty == b.dirty && same_field(&a.error,&b.error)
}

/// Events are proof-only. A completed write is the final observation.
#[cfg(verus_keep_ghost)]
pub(crate) enum ExportEvent<P,W,B> {
    Pack(SourceObservation, Result<(W,PackedExecutable),String>),
    Retain(Result<B,String>),
    Source(Result<SourceObservation,String>),
    Manifest(Producer<P>,W,ArchiveIdentity,B,Option<String>),
}

pub(crate) open spec fn failure(result: Result<(),String>) -> Option<String> {
    match result { Ok(()) => None, Err(e) => Some(e) }
}

pub(crate) trait Export<P,W,B> {
    spec fn events(&self) -> Seq<ExportEvent<P,W,B>>;

    fn pack(&mut self, source: &SourceObservation) -> (r: Result<(W,PackedExecutable),String>)
        ensures final(self).events() == old(self).events().push(ExportEvent::Pack(*source,r));

    fn retain(&mut self) -> (r: Result<B,String>)
        ensures final(self).events() == old(self).events().push(ExportEvent::Retain(r));

    fn source(&mut self) -> (r: Result<SourceObservation,String>)
        ensures final(self).events() == old(self).events().push(ExportEvent::Source(r));

    fn manifest(&mut self, producer: &Producer<P>, workflow: W, archive: ArchiveIdentity, report: B)
        -> (r: Result<(),String>)
        ensures final(self).events() == old(self).events().push(
            ExportEvent::Manifest(*producer,workflow,archive,report,failure(r)));
}

/// The manifest is unreachable until both the transported identity and the
/// final source observation have matched. Every failing operation is last.
pub(crate) open spec fn export_trace<P,W,B>(before: Seq<ExportEvent<P,W,B>>,
    after: Seq<ExportEvent<P,W,B>>, producer: &Producer<P>, running: &ExecutableIdentity,
    installation: Result<(),String>, result: Result<(),String>) -> bool
{
    if !content_matches(running, &producer.installed) {
        after == before && (result matches Err(e) && e@ == "E_RELEASE_FRONTEND: executing frontend differs from bootstrap installation"@)
    } else if installation is Err {
        after == before && result == installation
    } else {
        exists|packed: Result<(W,PackedExecutable),String>| {
            let a = #[trigger] before.push(ExportEvent::Pack(producer.source,packed));
            match packed {
                Err(e) => after == a && result == Err(e),
                Ok((workflow, package)) => if !executable_matches(&package.executable, &producer.installed) {
                    after == a && (result matches Err(e) && e@ == "E_RELEASE_FRONTEND: installed frontend changed during export"@)
                } else {
                    exists|report: Result<B,String>| {
                        let b = #[trigger] a.push(ExportEvent::Retain(report));
                        match report {
                            Err(e) => after == b && result == Err(e),
                            Ok(original) => exists|source: Result<SourceObservation,String>| {
                                let c = #[trigger] b.push(ExportEvent::Source(source));
                                match source {
                                    Err(e) => after == c && result == Err(e),
                                    Ok(last) => if unchanged(&last,&producer.source) {
                                        after == c.push(ExportEvent::Manifest(*producer,workflow,package.archive,original,failure(result)))
                                    } else {
                                        after == c && (result matches Err(e) && e@ == "E_RELEASE_FRONTEND: frontend source changed during export"@)
                                    },
                                }
                            },
                        }
                    }
                },
            }
        }
    }
}

pub(crate) fn export_checked<P,W,B,E: Export<P,W,B>>(io: &mut E, producer: &Producer<P>,
    running: &ExecutableIdentity, installation: Result<(),String>) -> (result: Result<(),String>)
    ensures export_trace(old(io).events(), final(io).events(), producer, running, installation, result),
{
    let installed = &producer.installed;
    if !same_content(&running.sha256, running.size, &installed.sha256, installed.size) {
        return Err("E_RELEASE_FRONTEND: executing frontend differs from bootstrap installation".to_string());
    }
    installation?;
    let (workflow, packed) = io.pack(&producer.source)?;
    if !same(&packed.executable,installed) {
        return Err("E_RELEASE_FRONTEND: installed frontend changed during export".to_string());
    }
    let report = io.retain()?;
    let after = io.source()?;
    if !same_source(&after,&producer.source) {
        return Err("E_RELEASE_FRONTEND: frontend source changed during export".to_string());
    }
    io.manifest(producer,workflow,packed.archive,report)
}
}
#[cfg(not(verus_keep_ghost))]
use crate::bootstrap::{self, Checkout, NativePlatform, SourceObservation, Summary};
#[cfg(not(verus_keep_ghost))]
use crate::{
    execution::Environment,
    receipt::{self, Kind, Lineage, Selection},
    recipe::{Loaded, NativeFrontend},
    transport::{self, ArchiveIdentity, ExecutableIdentity, PackedExecutable},
    verified_recipe as policy,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, ffi::OsStr, fs, io::Write, path::Path};

#[cfg(not(verus_keep_ghost))]
const INSTALLED: &str = ".chrono-harness/bin/chrono-host-release";

#[cfg(not(verus_keep_ghost))]
// verus-boundary e7c11779bd1beb70e3b80c5611cf0e8207ab2c62fa91391d81e8614a27366acd Render frontend errors for the native caller.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_FRONTEND: {message}")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1361e303f0cc6500d43e56ffa929e2f987488dc01755aaad445f408e813e5a97 Extract required environment and bootstrap report fields.
fn text<'a>(value: &'a Value, field: &str) -> Result<&'a str, String> {
    required_frontend_text(value[field].as_str(), field, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 012f5c1bb248a14a2487f5b3d1f92decdd098f0cc40701cacb8983c785500f46 Extract required environment and bootstrap report fields.
fn variable<'a>(environment: &'a Environment, name: &str) -> Result<&'a str, String> {
    required_frontend_text(
        environment.get(OsStr::new(name)).and_then(|s| s.to_str()),
        name,
        true,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0560aa9123a53b81104ecaeb6df4f2dad4be7a2f28fee3e081af15c1085b04d9 Run the installed frontend and capture its actual response.
fn qualify(report: &Summary, identity: &ExecutableIdentity) -> Result<(), String> {
    let planned = report.destinations.first();
    let installed = report.installed.first();
    if !policy::frontend_installation(
        report.destinations.len() as u64,
        report.installed.len() as u64,
        planned.map(String::as_str).unwrap_or(""),
        installed.map(|p| p.path.as_str()).unwrap_or(""),
        installed.map(|p| p.sha256.as_str()).unwrap_or(""),
        &identity.sha256,
    ) {
        return Err(error(
            "original bootstrap installation differs from release frontend",
        ));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 793455aa77a8099f6453b34dfb6acf3f74aefdeec4d69dcac7de91abb684c6e9 Serialize frontend evidence to its registered file.
fn write(directory: &Path, relative: &str, raw: &[u8]) -> Result<Value, String> {
    let path = crate::files::no_symlink_parents(directory, relative)?;
    let parent = path.parent().ok_or("missing original parent")?;
    super::execution::persist_file(
        path.as_path(),
        Some(parent),
        |parent| fs::create_dir_all(parent).map_err(error),
        |path| {
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)
                .map_err(error)
        },
        |mut file| {
            file.write_all(raw)
                .and_then(|()| file.flush())
                .map_err(error)
        },
    )?;
    Ok(json!({"path":relative,"size":raw.len(),"sha256":crate::files::sha256(raw)}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a7e69439901b8c936f5bd37058ffa7a7af42f0d083e3c6a438b43a903ce6aca9 Read the installed executable metadata from disk.
fn actual(path: &Path) -> Result<ExecutableIdentity, String> {
    observe_frontend(
        path.parent(),
        || path.file_name().and_then(|s| s.to_str()),
        transport::observe,
    )
}

/// 只导出已经成功构建并安装、且实际正在执行的工具；最后才发布清单。
#[cfg(not(verus_keep_ghost))]
// verus-boundary d7ffcd254f05e6c40426ca4248fa5fd6afdbd4855d59b2669a05fcf082a27f45 Read the registered producer and installation and supply the native export operations.
pub fn export(root: &Path, output: &Path, environment: &Environment) -> Result<(), String> {
    let root = fs::canonicalize(root).map_err(error)?;
    let loaded = Loaded::load(&root)?;
    let lineage = Lineage {
        kind: Kind::Github,
        run_id: variable(environment, "CHRONO_RELEASE_RUN")?.into(),
        attempt: variable(environment, "CHRONO_RELEASE_ATTEMPT")?.into(),
        job: variable(environment, "CHRONO_RELEASE_JOB")?.into(),
    };
    lineage.validate()?;
    let declared = declared_for_job(&loaded, &lineage.job)
        .ok_or_else(|| error("unregistered frontend producing job"))?;
    let Checkout {
        platform: native,
        source,
        report: raw,
        summary,
    } = bootstrap::query(
        &root,
        environment,
        &json!({"operation":"checkout","profile":declared.bootstrap_profile}),
        loaded.recipe.limits.unit_seconds,
    )?;
    let identity = transport::observe(&root, INSTALLED)?;
    let producer = Producer {
        source,
        installed: identity,
        metadata: (native, lineage),
    };
    let running = actual(&std::env::current_exe().map_err(error)?)?;
    let mut io = Files {
        root: &root,
        loaded: &loaded,
        output,
        environment,
        declared,
        raw: &raw,
        streams: &summary.streams,
    };
    export_checked(
        &mut io,
        &producer,
        &running,
        qualify(&summary, &producer.installed),
    )
}

#[cfg(not(verus_keep_ghost))]
struct Files<'a> {
    root: &'a Path,
    loaded: &'a Loaded,
    output: &'a Path,
    environment: &'a Environment,
    declared: &'a NativeFrontend,
    raw: &'a str,
    streams: &'a [Value],
}

#[cfg(not(verus_keep_ghost))]
impl Export<(NativePlatform, Lineage), Option<crate::identity::WorkflowIdentity>, Value>
    for Files<'_>
{
    // verus-boundary ff262a9867bd619af3cc3e5bf29eed31aef3d2e90d67cea0a4f778eea03ca6be Create the absent output, run any required workflow preflight and write the registered archive.
    fn pack(
        &mut self,
        source: &SourceObservation,
    ) -> Result<(Option<crate::identity::WorkflowIdentity>, PackedExecutable), String> {
        fs::create_dir(self.output).map_err(error)?;
        let workflow = if self
            .environment
            .get(OsStr::new("GITHUB_ACTIONS"))
            .is_some_and(|value| value == "true")
        {
            let config = crate::recipe::read_json(self.root, ".chrono-harness/ci/release.json")?;
            Some(crate::delivery::workflow_preflight(
                self.root,
                self.output,
                self.loaded,
                text(&config, "workflow_path")?,
                source
                    .commit
                    .as_deref()
                    .ok_or("missing frontend source commit")?,
                self.environment,
            )?)
        } else {
            None
        };
        let packed = transport::pack(self.root, INSTALLED, &self.output.join("executable.tar"))?;
        Ok((workflow, packed))
    }

    // verus-boundary a0ba20445901efd1f4b25f89c608e40e76c5e3320849aacec31d8b0560434679 Copy the raw bootstrap report and each declared original stream after reading its receipt.
    fn retain(&mut self) -> Result<Value, String> {
        let bootstrap = write(
            self.output,
            &self.declared.bootstrap_report,
            self.raw.as_bytes(),
        )?;
        for stream in self.streams {
            let path = receipt::original(self.root, stream)?;
            write(
                self.output,
                text(stream, "path")?,
                &fs::read(path).map_err(error)?,
            )?;
        }
        Ok(bootstrap)
    }

    // verus-boundary 66246edf280c634ff6ffa914cc7927b2fa47dd46ed40c1ad7b162346881ceb64 Query the installed bootstrap for the final source observation.
    fn source(&mut self) -> Result<SourceObservation, String> {
        bootstrap::query(
            self.root,
            self.environment,
            &json!({"operation":"source"}),
            self.loaded.recipe.limits.unit_seconds,
        )
    }

    // verus-boundary 0be325dd79fadd5602abcb8258d4aaa50805369cd9003ef9eb0ab0faad26af70 Serialize the checked producer, archive, retained report and workflow to the final manifest.
    fn manifest(
        &mut self,
        producer: &Producer<(NativePlatform, Lineage)>,
        workflow: Option<crate::identity::WorkflowIdentity>,
        archive: ArchiveIdentity,
        bootstrap: Value,
    ) -> Result<(), String> {
        let (native, lineage) = &producer.metadata;
        let manifest = json!({"schema":"chrono-release-frontend/v1","source":producer.source,
            "system":native.system,"machine":native.machine,"lineage":lineage,
            "executable":producer.installed.receipt(&self.declared.executable),"archive":archive.receipt(),"bootstrap":bootstrap,"workflow":workflow});
        write(
            self.output,
            "frontend.json",
            &serde_json::to_vec_pretty(&manifest).map_err(error)?,
        )?;
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f6e4079f0f57a3789eb41c1d83726fde6d88483b85ff3fc67b7d10608ffd19f7 Project registered frontend job names and rows for frontend_job.
fn declared_for_job<'a>(loaded: &'a Loaded, job: &str) -> Option<&'a NativeFrontend> {
    let rows: Vec<_> = loaded
        .recipe
        .native_frontends
        .values()
        .map(|row| (row.job.as_str(), row))
        .collect();
    frontend_job(&rows, job)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b4f6fe59d69c9a43a64388fd1fed5213dbf13ad389c200e8440bf3068fa323c8 Decode the frontend registration associated with the native platform.
pub fn declaration<'a>(
    loaded: &'a Loaded,
    selected: &Selection,
) -> Result<&'a NativeFrontend, String> {
    declared_for_job(loaded, &selected.job)
        .ok_or_else(|| error("unregistered selected frontend job"))
}

/// 单元保留自己的原工具生产者元数据；汇总不要求它来自当前 attempt。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 15a3b6ca59b3abb09f5e00cc706a4334df32e6b6deabb725f5a9e5a2988d62c0 Decode the recorded metadata for frontend_header and frontend_installation.
pub fn validate_metadata(
    root: &Path,
    directory: &Path,
    declared: &NativeFrontend,
    native: &NativePlatform,
    source: &SourceObservation,
    selected: &Selection,
    timeout_seconds: u64,
) -> Result<Value, String> {
    validate_producer_metadata(
        root,
        directory,
        declared,
        native,
        source,
        selected,
        None,
        timeout_seconds,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ac9da13557dd1286525370f8146c445a3f1f0c39f7bcbaa43efe12a12fd1dd05 Bind the native producer records and files to the metadata validator.
pub(crate) fn validate_producer_metadata(
    root: &Path,
    directory: &Path,
    declared: &NativeFrontend,
    native: &NativePlatform,
    source: &SourceObservation,
    selected: &Selection,
    revision: Option<(&str, &str)>,
    timeout_seconds: u64,
) -> Result<Value, String> {
    let manifest = crate::recipe::read_json(directory, "frontend.json")?;
    let lineage: Lineage = serde_json::from_value(manifest["lineage"].clone()).map_err(error)?;
    let declared_source: SourceObservation =
        serde_json::from_value(manifest["source"].clone()).map_err(error)?;
    lineage.validate()?;
    if &declared_source != source {
        return Err(error("frontend source observation differs"));
    }
    if !policy::frontend_header(
        text(&manifest, "schema")?,
        matches!(lineage.kind, Kind::Github),
        text(&manifest["source"], "commit")?,
        text(&manifest["source"], "tree")?,
        text(&manifest, "system")?,
        text(&manifest, "machine")?,
        source.commit.as_deref().unwrap_or(""),
        source.tree.as_deref().unwrap_or(""),
        &native.system,
        &native.machine,
    ) || selected.job != declared.job
        || !policy::producer_lineage(
            &lineage.job,
            &declared.job,
            &lineage.run_id,
            &selected.run_id,
            lineage.attempt.parse().map_err(error)?,
            selected.attempt.parse().map_err(error)?,
        )
    {
        return Err(error(
            "frontend source, platform or original production differs",
        ));
    }
    if !artifact_paths(
        text(&manifest["executable"], "path")?,
        &declared.executable,
        text(&manifest["bootstrap"], "path")?,
        &declared.bootstrap_report,
        text(&manifest["archive"], "path")?,
    ) {
        return Err(error("frontend declared artifact paths differ"));
    }
    let identity = ExecutableIdentity::from_receipt(&manifest["executable"])?;
    let raw = fs::read(receipt::original(directory, &manifest["bootstrap"])?).map_err(error)?;
    let report: Summary = bootstrap::query(
        root,
        &std::env::vars_os().collect(),
        &json!({
            "operation":"retained","profile":declared.bootstrap_profile,"platform":native,
            "source":source,"report":std::str::from_utf8(&raw).map_err(error)?,
            "directory":fs::canonicalize(directory).map_err(error)?,
            "revision":revision.map(|(commit,tree)|json!({"commit":commit,"tree":tree}))
        }),
        timeout_seconds,
    )?;
    qualify(&report, &identity)?;
    Ok(manifest)
}

/// needs 已选出原生产者；本边界另核原构建、工具字节和实际执行物。
/// collector 不执行依赖工具，传 None；真正消费者传当前执行物路径。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8ca35a0cd3480577b811ac4050f6bf92c8722150304a7c3a5785cb1f1d73aed4 Read bootstrap metadata and current executable identity for frontend checks.
pub fn validate(
    root: &Path,
    directory: &Path,
    declared: &NativeFrontend,
    native: &NativePlatform,
    source: &SourceObservation,
    selected: &Selection,
    executing: Option<&Path>,
    timeout_seconds: u64,
) -> Result<Value, String> {
    let manifest = validate_metadata(
        root,
        directory,
        declared,
        native,
        source,
        selected,
        timeout_seconds,
    )?;
    let identity = ExecutableIdentity::from_receipt(&manifest["executable"])?;
    let archive = receipt::original(directory, &manifest["archive"])?;
    transport::validate(
        &archive,
        &transport::ArchiveIdentity {
            sha256: text(&manifest["archive"], "sha256")?.into(),
            size: manifest["archive"]["size"]
                .as_u64()
                .ok_or("missing archive size")?,
        },
        &identity,
    )?;
    if let Some(path) = executing {
        let expected = crate::files::no_symlink_parents(directory, &declared.executable)?;
        if fs::canonicalize(path).map_err(error)? != fs::canonicalize(expected).map_err(error)?
            || !same(&actual(path)?, &identity)
        {
            return Err(error(
                "actual frontend differs from selected bootstrap artifact",
            ));
        }
    }
    Ok(manifest)
}

/// 逐个列出原元数据；不扫描目录，也不复制二进制或其归档。
#[cfg(not(verus_keep_ghost))]
// verus-boundary c972aacbfcd1d2154f5972ab5bf24cce9f10b291574c406d3d826cd44ea45666 Read and copy the retained frontend metadata files.
pub fn metadata_files(
    directory: &Path,
    timeout_seconds: u64,
) -> Result<BTreeMap<String, Value>, String> {
    let ((sha256, size), original, streams) = metadata_sources(
        crate::files::no_symlink_parents(directory, "frontend.json")
            .and_then(|path| crate::files::file_identity(&path)),
        || {
            crate::recipe::read_json(directory, "frontend.json")
                .map(|manifest| manifest["bootstrap"].clone())
        },
        |row| fs::read(receipt::original(directory, row)?).map_err(error),
        |raw| {
            bootstrap::query(
                directory,
                &std::env::vars_os().collect(),
                &json!({"operation":"streams","report":std::str::from_utf8(&raw).map_err(error)?}),
                timeout_seconds,
            )
        },
    )?;
    let files = BTreeMap::from([(
        "frontend.json".into(),
        json!({"path":"frontend.json","sha256":sha256,"size":size}),
    )]);
    collect_metadata(
        files,
        original,
        streams,
        |record: &Value| record["path"].as_str().map(str::to_owned),
        |row| receipt::original(directory, row).map(drop),
        |mut files, name, row| {
            let new = files.insert(name, row).is_none();
            (files, new)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 24799d59dae06645a90cbf3bf758e5657b449d71cc5e937d0be32d6fc37f1c08 Read and copy the retained frontend metadata files.
pub fn retain_metadata(
    directory: &Path,
    output: &Path,
    timeout_seconds: u64,
) -> Result<BTreeMap<String, Value>, String> {
    retain_list(
        metadata_files(directory, timeout_seconds),
        || fs::create_dir(output).map_err(error),
        |files| {
            let rows: Vec<_> = files.iter().collect();
            crate::recipe::check_rows(&rows, |_, &(name, declaration)| {
                let path = receipt::original(directory, declaration)?;
                let bytes = fs::read(path).map_err(error)?;
                retained_record(declaration, write(output, name, &bytes))
            })
        },
    )
}
