//! 发布工具自己的生产与消费证据；复用 bootstrap 原报告及现有单执行物运输。
#[cfg(verus_keep_ghost)]
use super::{
    bootstrap::SourceObservation,
    same_content, same_executable, same_text,
    transport::{ArchiveIdentity, ExecutableIdentity, PackedExecutable},
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{same_content, same_executable, same_text};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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
// verus-boundary 07ed79143c964f86a972efaa66aaacf3cff5dac0cf3f6fa3fc806f675154d373 Extract required environment and bootstrap report fields.
fn text<'a>(value: &'a Value, field: &str) -> Result<&'a str, String> {
    value[field]
        .as_str()
        .ok_or_else(|| error(format!("missing {field}")))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eb860f0e21e7d0ba7acc126158579382e6b0b51c72a045e1051e4465cb4fb70e Extract required environment and bootstrap report fields.
fn variable<'a>(environment: &'a Environment, name: &str) -> Result<&'a str, String> {
    environment
        .get(OsStr::new(name))
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| error(format!("missing {name}")))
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
// verus-boundary 4489ae59d112874cd9d2e7b5c6f982b96601b0f331d6bfcc48058e779582f371 Serialize frontend evidence to its registered file.
fn write(directory: &Path, relative: &str, raw: &[u8]) -> Result<Value, String> {
    let path = crate::files::no_symlink_parents(directory, relative)?;
    fs::create_dir_all(path.parent().ok_or("missing original parent")?).map_err(error)?;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(error)?;
    file.write_all(raw)
        .and_then(|()| file.flush())
        .map_err(error)?;
    Ok(json!({"path":relative,"size":raw.len(),"sha256":crate::files::sha256(raw)}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ee83a98f16b86f32ce7a1f39c7d01ceedcaf666d69fe3390fa5da0e9a3e15523 Read the installed executable metadata from disk.
fn actual(path: &Path) -> Result<ExecutableIdentity, String> {
    let parent = path.parent().ok_or("missing frontend parent")?;
    let name = path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid frontend filename")?;
    transport::observe(parent, name)
}

/// 只导出已经成功构建并安装、且实际正在执行的工具；最后才发布清单。
#[cfg(not(verus_keep_ghost))]
// verus-boundary d90f3d345a2c35d01aa1d7f6b9622db81ac15d9e780bf45ceed864d5627d09d3 Read the registered producer and installation and supply the native export operations.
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
    let declared = loaded
        .recipe
        .native_frontends
        .values()
        .find(|f| f.job == lineage.job)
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
// verus-boundary b22de16ab177ada0d85185de0c493aec83eb9f8b1adc68855634a4fd2c884de1 Decode the frontend registration associated with the native platform.
pub fn declaration<'a>(
    loaded: &'a Loaded,
    selected: &Selection,
) -> Result<&'a NativeFrontend, String> {
    loaded
        .recipe
        .native_frontends
        .values()
        .find(|f| f.job == selected.job)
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
// verus-boundary 5a34731b434173cffdee29dccef21c39fc1d7ea23f3b8af179449503ada06e5d Read and copy the retained frontend metadata files.
pub fn metadata_files(
    directory: &Path,
    timeout_seconds: u64,
) -> Result<BTreeMap<String, Value>, String> {
    let path = crate::files::no_symlink_parents(directory, "frontend.json")?;
    let (sha256, size) = crate::files::file_identity(&path)?;
    let manifest = crate::recipe::read_json(directory, "frontend.json")?;
    let raw = fs::read(receipt::original(directory, &manifest["bootstrap"])?).map_err(error)?;
    let streams: Vec<Value> = bootstrap::query(
        directory,
        &std::env::vars_os().collect(),
        &json!({"operation":"streams","report":std::str::from_utf8(&raw).map_err(error)?}),
        timeout_seconds,
    )?;
    let mut files = BTreeMap::from([(
        "frontend.json".into(),
        json!({"path":"frontend.json","sha256":sha256,"size":size}),
    )]);
    let mut insert = |value: Value| -> Result<(), String> {
        let name = text(&value, "path")?.to_owned();
        receipt::original(directory, &value)?;
        if files.insert(name, value).is_some() {
            return Err(error("duplicate frontend metadata path"));
        }
        Ok(())
    };
    insert(manifest["bootstrap"].clone())?;
    for stream in streams {
        insert(stream)?;
    }
    Ok(files)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0c23d07142d01a5f4d5f2318f300bd230add03cc349fd356730075689e84f1e1 Read and copy the retained frontend metadata files.
pub fn retain_metadata(
    directory: &Path,
    output: &Path,
    timeout_seconds: u64,
) -> Result<BTreeMap<String, Value>, String> {
    let files = metadata_files(directory, timeout_seconds)?;
    fs::create_dir(output).map_err(error)?;
    for (name, declaration) in &files {
        let path = receipt::original(directory, declaration)?;
        let retained = write(output, name, &fs::read(path).map_err(error)?)?;
        if retained != *declaration {
            return Err(error("frontend metadata changed during retention"));
        }
    }
    Ok(files)
}
