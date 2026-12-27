//! 当前 v5 发布登记；先核完整关系，再为所选单元解析实际工具。
#[path = "preview.rs"]
pub mod preview;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A consumer must bind an existing asset once and declare valid destinations.
pub(crate) enum AssetError { Unknown, DuplicateOrInvalid }

pub(crate) fn bind_asset<T, F: FnOnce() -> bool, V: FnOnce() -> bool>(
    source: Option<T>, claim: F, valid: V)
    -> (out: Result<T, AssetError>)
    requires source is Some ==> claim.requires(()),
        source is Some && claim.ensures((),true) ==> valid.requires(()),
    ensures match source {
        None => out == Err(AssetError::Unknown),
        Some(s) => (out == Ok(s) && claim.ensures((),true) && valid.ensures((),true))
            || (out == Err(AssetError::DuplicateOrInvalid) && (claim.ensures((),false)
                || (claim.ensures((),true) && valid.ensures((),false)))),
    },
{
    let Some(s) = source else { return Err(AssetError::Unknown); };
    if !claim() || !valid() { return Err(AssetError::DuplicateOrInvalid); }
    Ok(s)
}

/// Validate all rows in order, or propagate the first failure. The index
/// identifies the exact prefix available for cross-row checks.
pub(crate) fn check_rows<'a,T,E,F>(rows: &'a [T], check: F) -> (out: Result<(),E>)
    where F: Fn(usize, &'a T) -> Result<(),E>,
    requires forall|i:usize| i < rows.len() ==> #[trigger] check.requires((i,&rows[i as int])),
    ensures match out {
        Ok(()) => forall|i:usize| i < rows.len() ==>
            #[trigger] check.ensures((i,&rows[i as int]),Ok(())),
        Err(e) => exists|i:usize| i < rows.len()
            && #[trigger] check.ensures((i,&rows[i as int]),Err(e))
            && forall|j:usize| j < i ==> #[trigger] check.ensures((j,&rows[j as int]),Ok(())),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j:usize| j < rows.len() ==> #[trigger] check.requires((j,&rows[j as int])),
            forall|j:usize| j < i ==> #[trigger] check.ensures((j,&rows[j as int]),Ok(())),
        decreases rows.len() - i,
    {
        let result = check(i, &rows[i]);
        assert(check.ensures((i,&rows[i as int]),result));
        result?;
        i += 1;
    }
    Ok(())
}

#[verifier::prophetic]
pub(crate) open spec fn clear_prefix<'a,F: Fn(&'a str,&'a str)->bool>(
    target: &'a str, paths: &[&'a str], compare: F, end: int) -> bool {
    0 <= end <= paths.len() && forall|i:int| 0 <= i < end ==>
        #[trigger] compare.ensures((target,paths[i]),false)
}

#[verifier::prophetic]
pub(crate) open spec fn clear_groups<'a,F: Fn(&'a str,&'a str)->bool>(
    target: &'a str, groups: &[&[&'a str]], compare: F, end: int) -> bool {
    0 <= end <= groups.len() && forall|g:int| 0 <= g < end ==>
        #[trigger] clear_prefix(target,groups[g],compare,groups[g].len() as int)
}

/// The native comparator uses OS path components. A conflict must have a
/// witness in the supplied groups. No group or path may be silently skipped.
pub(crate) fn path_conflict<'a,F: Fn(&'a str,&'a str)->bool>(
    target: &'a str, groups: &[&[&'a str]], compare: F) -> (found: bool)
    requires forall|g:int,i:int| 0 <= g < groups.len() && 0 <= i < groups[g].len() ==>
        #[trigger] compare.requires((target,groups[g][i])),
    ensures if !found { clear_groups(target,groups,compare,groups.len() as int) }
        else { exists|g:int,i:int| 0 <= g < groups.len() && 0 <= i < groups[g].len()
            && #[trigger] compare.ensures((target,groups[g][i]),true)
            && clear_groups(target,groups,compare,g)
            && clear_prefix(target,groups[g],compare,i) },
{
    let mut g = 0;
    while g < groups.len()
        invariant g <= groups.len(), clear_groups(target,groups,compare,g as int),
            forall|k:int,j:int| 0 <= k < groups.len() && 0 <= j < groups[k].len() ==>
                #[trigger] compare.requires((target,groups[k][j])),
        decreases groups.len() - g,
    {
        let paths = groups[g];
        let mut i = 0;
        while i < paths.len()
            invariant g < groups.len(), paths == groups[g as int], i <= paths.len(),
                clear_groups(target,groups,compare,g as int),
                clear_prefix(target,paths,compare,i as int),
                forall|j:int| 0 <= j < paths.len() ==> #[trigger] compare.requires((target,paths[j])),
            decreases paths.len() - i,
        {
            if compare(target,paths[i]) {
                assert(compare.ensures((target,groups[g as int][i as int]),true));
                return true;
            }
            assert(compare.ensures((target,paths[i as int]),false));
            i += 1;
        }
        assert(clear_prefix(target,groups[g as int],compare,groups[g as int].len() as int));
        g += 1;
    }
    false
}

pub open spec fn directory(p: Seq<u8>) -> bool {
    p.len() > 0 && p[p.len()-1] == 47
}

pub fn covers(path: &[u8], target: &[u8], directories_only: bool) -> (ok: bool)
    ensures ok == (path.len() <= target.len()
        && (directory(path@) || (!directories_only && path.len() == target.len()))
        && forall|j:int| 0 <= j < path.len() ==> path@[j] == target@[j]),
{
    if path.len() > target.len() { return false; }
    let dir = path.len() != 0 && path[path.len()-1] == 47;
    if !dir && (directories_only || path.len() != target.len()) { return false; }
    let mut i = 0;
    while i < path.len()
        invariant i <= path.len() <= target.len(),
            forall|j:int| 0 <= j < i ==> path@[j] == target@[j],
        decreases path.len() - i,
    {
        if path[i] != target[i] {
            assert(path@[i as int] != target@[i as int]);
            return false;
        }
        i += 1;
    }
    true
}

pub enum Consumption { Reject, Declared, Missing, Unused }

pub fn consumption(present: bool, assets: usize, purpose: bool, distinct: bool, exact: bool)
    -> (result: Consumption)
    ensures
        (result is Declared) == (present && purpose && distinct && exact),
        (result is Reject) == (present && !(purpose && distinct && exact)),
        (result is Missing) == (!present && assets > 0),
        (result is Unused) == (!present && assets == 0),
{
    if present {
        if consumer_binding(purpose, distinct, exact) { Consumption::Declared } else { Consumption::Reject }
    } else if assets == 0 { Consumption::Unused } else { Consumption::Missing }
}

pub enum Admission { InvalidId, InvalidBuild, InvalidOperation, Build, Verify }

pub fn admit_unit(valid: bool, dotted: bool, fresh: bool, build: bool, needs: usize,
    manifest: bool, asset: bool, operation: bool) -> (out: Admission)
    ensures
        (out is InvalidId) == (!valid || dotted || !fresh),
        (out is Build) == (valid && !dotted && fresh && build && needs == 0 && manifest && asset),
        (out is InvalidBuild) == (valid && !dotted && fresh && build && !(needs == 0 && manifest && asset)),
        (out is Verify) == (valid && !dotted && fresh && !build && operation),
        (out is InvalidOperation) == (valid && !dotted && fresh && !build && !operation),
{
    if !valid || dotted || !fresh { Admission::InvalidId }
    else if build {
        if build_binding(needs, manifest, asset) { Admission::Build } else { Admission::InvalidBuild }
    } else if operation { Admission::Verify } else { Admission::InvalidOperation }
}

pub enum Header { Schema, Inputs, Valid }

pub fn recipe_header(schema: &str, manifests: bool, operations: bool, components: bool,
    toolchain: &str, tools: bool) -> (out: Header)
    ensures
        (out is Schema) == (schema@ != "chrono-release-build/v5"@),
        (out is Valid) == (schema@ == "chrono-release-build/v5"@ && manifests && operations
            && components && toolchain@.len() > 0 && tools),
        (out is Inputs) == (schema@ == "chrono-release-build/v5"@ && !(manifests && operations
            && components && toolchain@.len() > 0 && tools)),
{
    if !str::eq(schema, "chrono-release-build/v5") { Header::Schema }
    else if !manifests || !operations || !components || toolchain.is_empty() || !tools { Header::Inputs }
    else { Header::Valid }
}

pub fn unique_methods(counts: &[usize]) -> (ok: bool)
    ensures ok == (forall|i:int| 0 <= i < counts.len() ==> counts@[i] == 1),
{
    let mut i = 0;
    while i < counts.len()
        invariant i <= counts.len(), forall|j:int| 0 <= j < i ==> counts@[j] == 1,
        decreases counts.len() - i,
    {
        if counts[i] != 1 {
            assert(counts@[i as int] != 1);
            return false;
        }
        i += 1;
    }
    true
}

pub fn owner_allows_write(count: usize, is_tracked: Option<bool>, collides: bool) -> (ok: bool)
    ensures ok == (count == 1 && is_tracked == Some(false) && !collides),
{ count == 1 && is_tracked == Some(false) && !collides }

pub open spec fn owns(entry: (Option<&[u8]>, Option<bool>), target: &[u8], dirs: bool) -> bool {
    match entry.0 {
        None => false,
        Some(p) => p.len() <= target.len()
            && (directory(p@) || (!dirs && p.len() == target.len()))
            && forall|j:int| 0 <= j < p.len() ==> p@[j] == target@[j],
    }
}

pub open spec fn sole_owner(rows: &[(Option<&[u8]>, Option<bool>)], target: &[u8], dirs: bool, i: int) -> bool {
    0 <= i < rows.len() && owns(rows@[i], target, dirs) && rows@[i].1 == Some(false)
        && forall|j:int| 0 <= j < rows.len() && j != i ==> !owns(rows@[j], target, dirs)
}

/// A tracked or ambiguous matching row cannot grant permission to write.
pub fn write_owner(rows: &[(Option<&[u8]>, Option<bool>)], target: &[u8], dirs: bool, collides: bool)
    -> (out: Option<usize>)
    ensures
        out.is_some() ==> !collides && sole_owner(rows, target, dirs, out.unwrap() as int),
        forall|j:int| !collides && sole_owner(rows, target, dirs, j) ==> out == Some(j as usize),
{
    let mut i = 0;
    let mut found: Option<usize> = None;
    while i < rows.len()
        invariant i <= rows.len(),
            found.is_some() ==> found.unwrap() < i && owns(rows@[found.unwrap() as int], target, dirs),
            forall|j:int| 0 <= j < i && owns(rows@[j], target, dirs) ==> found == Some(j as usize),
        decreases rows.len() - i,
    {
        if let Some(path) = rows[i].0 {
            if covers(path, target, dirs) {
                if let Some(k) = found {
                    assert forall|j:int| sole_owner(rows, target, dirs, j) implies false by {
                        if j != i { assert(!owns(rows@[i as int], target, dirs)); }
                        else { assert(!owns(rows@[k as int], target, dirs)); }
                    }
                    return None;
                }
                found = Some(i);
            }
        }
        i += 1;
    }
    match found {
        Some(k) if owner_allows_write(1, rows[k].1, collides) => Some(k),
        _ => None,
    }
}

pub fn ordered_members(actual: &[&str], expected: &[&str]) -> (same: bool)
    ensures same == (actual.len() == expected.len() && forall|i:int| 0 <= i < actual.len()
        ==> actual@[i]@ == expected@[i]@),
{
    if actual.len() != expected.len() { return false; }
    let mut i = 0;
    while i < actual.len()
        invariant i <= actual.len(), actual.len() == expected.len(),
            forall|j:int| 0 <= j < i ==> actual@[j]@ == expected@[j]@,
        decreases actual.len() - i,
    {
        if !str::eq(actual[i], expected[i]) {
            assert(actual@[i as int]@ != expected@[i as int]@);
            return false;
        }
        i += 1;
    }
    true
}

pub fn verification_inputs(unique: bool, all_builds: bool) -> (ok: bool)
    ensures ok == (unique && all_builds),
{ unique && all_builds }

pub fn registered_jobs(exact: bool, distinct: bool) -> (ok: bool)
    ensures ok == (exact && distinct),
{ exact && distinct }

pub fn invocation_valid(tool: bool, nul: bool) -> (ok: bool)
    ensures ok == (tool && !nul),
{ tool && !nul }

pub fn collector_binding(id: bool, dotted: bool, duplicate: bool, exact: bool,
    package: bool) -> (valid: bool)
    ensures valid == (id && !dotted && !duplicate && exact && package),
{ id && !dotted && !duplicate && exact && package }

pub fn release_plan(schema: bool, assets: usize, version: &str) -> (ok: bool)
    ensures ok == (schema && assets > 0 && version@.len() > 0),
{ schema && assets != 0 && !version.is_empty() }

pub fn frontend_binding(job: bool, business: bool, fresh: bool, cost: bool, profile: bool,
    files_overlap: bool, units_overlap: bool, metadata_overlap: bool) -> (ok: bool)
    ensures ok == (job && !business && fresh && cost && profile && !files_overlap
        && !units_overlap && !metadata_overlap),
{
    job && !business && fresh && cost && profile && !files_overlap
        && !units_overlap && !metadata_overlap
}

pub fn unit_inventory(manifests: bool, assets: bool, operations: bool) -> (ok: bool)
    ensures ok == (manifests && assets && operations),
{ manifests && assets && operations }

pub fn consumer_binding(need: bool, distinct: bool, exact: bool) -> (ok: bool)
    ensures ok == (need && distinct && exact),
{ need && distinct && exact }

pub fn build_binding(needs: usize, manifest: bool, asset: bool) -> (ok: bool)
    ensures ok == (needs == 0 && manifest && asset),
{ needs == 0 && manifest && asset }

pub fn capacity(exact_costs: bool, populated: bool, units: usize, workers: usize,
    unit_seconds: u64, platform_seconds: u64) -> (ok: bool)
    ensures ok == (exact_costs && populated && 1 <= workers <= units
        && unit_seconds > 0 && platform_seconds > 0),
{
    exact_costs && populated && units != 0 && workers > 0 && workers <= units
        && unit_seconds != 0 && platform_seconds != 0
}

fn distinct_names(required: bool, total: usize, distinct: usize, valid: bool) -> (ok: bool)
    ensures ok == (valid && total == distinct && (required ==> total > 0)),
{ (!required || total != 0) && valid && distinct == total }

fn needs_prepare_binding(rust_required: bool, is_compiler: bool) -> (needed: bool)
    ensures needed == (!rust_required || !is_compiler),
{
    !rust_required || !is_compiler
}
}
#[cfg(not(verus_keep_ghost))]
use crate::files::{no_symlink_parents, resolve_program};
#[cfg(not(verus_keep_ghost))]
use crate::registrations::{self, Method};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{self as policy, Invocation};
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
pub const CONFIG: &str = ".chrono-harness/release/build.json";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9583841940987bebd59fa4f7b350ed6254345ef85e71b53a1f66afa33c2fd2d3 Format the recipe diagnostic.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_RECIPE: {message}")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 48069c4bc1e491b95c8527fdc92eeaf441965c4d7a9a17b1734b3e48ee2eade4 Read and deserialize a recipe file after native path validation.
pub fn read_json(root: &Path, relative: &str) -> Result<Value, String> {
    let path = no_symlink_parents(root, relative)?;
    crate::codec::json(&fs::read(&path).map_err(|e| error(format!("{}: {e}", path.display())))?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0897e51f78f0047d1973b0922c94c5e77711ec77b35ff789215b7d39feb3e3ca Invoke the registered query tool with the supplied projects document.
pub(crate) fn registration_view<T: serde::de::DeserializeOwned>(
    root: &Path,
    view: &str,
    projects: &Value,
    timeout_seconds: u64,
) -> Result<T, String> {
    let runner = resolve_program(root, "chrono-harness", None)?;
    let runner_directory = runner
        .parent()
        .ok_or("runner has no executable directory")?;
    registrations::query(
        view,
        projects,
        runner_directory,
        |program, argument, env, input| {
            let executable = resolve_program(root, program, None)?;
            let digest = crate::files::file_identity(&executable)?.0;
            let spec = crate::observed::CommandSpec {
                program: executable
                    .to_str()
                    .ok_or("invalid registration executable path")?
                    .into(),
                args: vec![argument.to_owned()],
                env,
                timeout_seconds,
                output_limit_bytes: crate::observed::MAX_OUTPUT_BYTES,
            };
            let result = crate::observed::run_process_observed(root, &spec, input, &digest)?;
            if let Some(failure) = result.failure {
                return Err(failure);
            }
            Ok((result.exit_code, result.stdout_bytes, result.stderr_bytes))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a8cdc752fd595e67b816aa10f6de3f6760619f3d72246fe4cd8210c9fa4e90a7 Compare path components with the OS path implementation.
pub fn overlaps(a: &str, b: &str) -> bool {
    let (a, b) = (Path::new(a), Path::new(b));
    a.starts_with(b) || b.starts_with(a)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d315762eed8a379411c8a76b7a47c45ab5dc66e3c3b467a953083e1e6f5db9ae Supply the string set cardinality and decoded names to distinct_names.
fn names(values: &[String], nonempty: bool) -> bool {
    distinct_names(
        nonempty,
        values.len(),
        values.iter().collect::<BTreeSet<_>>().len(),
        values.iter().all(|s| !s.is_empty() && !s.contains('\0')),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4034e1806aa35d2d95648f23052a3ad7e2bb2e4bead33a414195f5f2a8067f5a Sort the registry iterators with the standard library for ordered_members.
fn same_members<'a>(
    actual: impl Iterator<Item = &'a str>,
    expected: impl Iterator<Item = &'a str>,
) -> bool {
    let mut actual: Vec<_> = actual.collect();
    let mut expected: Vec<_> = expected.collect();
    actual.sort_unstable();
    expected.sort_unstable();
    ordered_members(&actual, &expected)
}

#[cfg(verus_keep_ghost)]
use super::Invocation;

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "kind", deny_unknown_fields))]
pub enum Unit {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "build"))]
    Build {
        id: String,
        manifest: String,
        asset: String,
        needs: Vec<String>,
        handoff: String,
    },
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "verify"))]
    Verify {
        id: String,
        operation: String,
        rust_toolchain: bool,
        needs: Vec<String>,
        handoff: String,
    },
}

verus! {
impl Unit {
    pub fn id(&self) -> (out: &str)
        ensures out@ == match self {
            Self::Build { id, .. } => id@,
            Self::Verify { id, .. } => id@,
        },
    {
        match self {
            Self::Build { id, .. } => id.as_str(),
            Self::Verify { id, .. } => id.as_str(),
        }
    }
    pub fn needs(&self) -> (out: &[String])
        ensures out@ == match self {
            Self::Build { needs, .. } => needs@,
            Self::Verify { needs, .. } => needs@,
        },
    {
        match self {
            Self::Build { needs, .. } => needs.as_slice(),
            Self::Verify { needs, .. } => needs.as_slice(),
        }
    }
    pub fn handoff(&self) -> (out: &str)
        ensures out@ == match self {
            Self::Build { handoff, .. } => handoff@,
            Self::Verify { handoff, .. } => handoff@,
        },
    {
        match self {
            Self::Build { handoff, .. } => handoff.as_str(),
            Self::Verify { handoff, .. } => handoff.as_str(),
        }
    }
    pub fn invocation(&self) -> (out: Invocation)
        ensures out == match self {
            Self::Build { .. } => Invocation::Build,
            Self::Verify { rust_toolchain, .. } => Invocation::Verify { rust_toolchain: *rust_toolchain },
        },
    {
        match self {
            Self::Build { .. } => Invocation::Build,
            Self::Verify { rust_toolchain, .. } => Invocation::Verify {
                rust_toolchain: *rust_toolchain,
            },
        }
    }
    pub fn asset(&self) -> (out: Option<&str>)
        ensures match self {
            Self::Build { asset, .. } => out is Some && out.unwrap()@ == asset@,
            _ => out is None,
        },
    {
        match self {
            Self::Build { asset, .. } => Some(asset.as_str()),
            _ => None,
        }
    }
    pub fn operation(&self) -> (out: Option<&str>)
        ensures match self {
            Self::Verify { operation, .. } => out is Some && out.unwrap()@ == operation@,
            _ => out is None,
        },
    {
        match self {
            Self::Verify { operation, .. } => Some(operation.as_str()),
            _ => None,
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl Unit {
    // verus-boundary 9dfa0f84ab97d4d8b2e3f4b78567dcf8229a1aa2ee3ef5cb89066aacddbdad91 Serialize the unit into its receipt representation.
    pub fn value(&self) -> Value {
        serde_json::to_value(self).expect("serializable release unit")
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Collector {
    pub id: String,
    pub needs: Vec<String>,
    pub package_asset: String,
    pub dependency_metadata: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Limits {
    pub unit_seconds: u64,
    pub platform_seconds: u64,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Consumer {
    pub need: String,
    pub release_assets: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub asset: String,
    pub destinations: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Staging {
    pub release_plan: String,
    pub host_config: String,
    pub bindings: Vec<Binding>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NativeFrontend {
    pub job: String,
    pub directory: String,
    pub executable: String,
    pub bootstrap_profile: String,
    pub bootstrap_report: String,
    pub cost: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 862932b8b386af2af4f4df60cecbbb418dd72fc42b926dc0454bda6268757eba Deserialize an explicitly present Boolean through serde.
fn present_bool<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<bool>, D::Error> {
    bool::deserialize(d).map(Some)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Recipe {
    pub schema: String,
    pub projects: String,
    pub tools: BTreeMap<String, String>,
    pub rust_toolchain: String,
    pub rust_components: Vec<String>,
    #[serde(
        default,
        deserialize_with = "present_bool",
        skip_serializing_if = "Option::is_none"
    )]
    pub rust_incremental: Option<bool>,
    pub manifests: Vec<String>,
    pub verification_operations: Vec<String>,
    pub consumer_staging: Staging,
    pub units: Vec<Unit>,
    pub collector: Collector,
    pub local_workers: usize,
    pub native_jobs: BTreeMap<String, BTreeMap<String, String>>,
    pub native_frontends: BTreeMap<String, NativeFrontend>,
    pub unit_costs: BTreeMap<String, String>,
    pub limits: Limits,
    #[serde(default)]
    pub failure_evidence: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub verification_consumers: BTreeMap<String, Consumer>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ReleasePlan {
    pub schema: String,
    pub version: String,
    pub assets: BTreeMap<String, String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize))]
pub struct StageRow {
    pub asset: String,
    pub source: String,
    pub destination: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub struct Loaded {
    pub recipe: Recipe,
    pub plan: ReleasePlan,
    pub actions: BTreeMap<String, Method>,
    pub staging: Vec<StageRow>,
    pub contracts: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug)]
pub enum Scope<'a> {
    Unit(&'a str),
    Collect,
}

#[cfg(not(verus_keep_ghost))]
impl Loaded {
    // verus-boundary 44daa00da30cc4bb4dffbda321050c8ed77ac3d90ed6ba8809948f5cca797b80 Supply the disk reader for recipe loading.
    pub fn load(root: &Path) -> Result<Self, String> {
        Self::load_from(root, |path| read_json(root, path))
    }

    // verus-boundary 2b864dc2267bb157028b8dccda8f74577387ed76952c335825a23740d7f8fdfc Supply JSON, filesystem, ordered map and set observations to bind_asset, check_rows, path_conflict and the unit, collector, owner, frontend and consumer policies.
    pub(crate) fn load_from(
        root: &Path,
        read: impl Fn(&str) -> Result<Value, String>,
    ) -> Result<Self, String> {
        let recipe: Recipe = serde_json::from_value(read(CONFIG)?).map_err(error)?;
        match recipe_header(
            &recipe.schema,
            names(&recipe.manifests, true),
            names(&recipe.verification_operations, true),
            names(&recipe.rust_components, false),
            &recipe.rust_toolchain,
            recipe
                .tools
                .iter()
                .all(|(n, p)| !n.is_empty() && !p.is_empty() && !p.contains('\0')),
        ) {
            Header::Schema => return Err(error("unsupported release build schema")),
            Header::Inputs => {
                return Err(error("invalid manifests, operations, components or tools"));
            }
            Header::Valid => (),
        }
        for manifest in &recipe.manifests {
            no_symlink_parents(root, manifest)?;
        }
        let staging = &recipe.consumer_staging;
        let plan: ReleasePlan =
            serde_json::from_value(read(&staging.release_plan)?).map_err(error)?;
        if !release_plan(
            plan.schema == "chrono-release-plan/v1",
            plan.assets.len(),
            &plan.version,
        ) {
            return Err(error("unsupported or empty consumer release plan"));
        }
        let sources: Vec<_> = plan.assets.values().map(String::as_str).collect();
        for source in &sources {
            no_symlink_parents(root, source)?;
        }
        let host = read(&staging.host_config)?;
        let artifacts = host["artifacts"]
            .as_array()
            .ok_or_else(|| error("missing host artifacts"))?;
        let owners = artifacts
            .iter()
            .map(|row| {
                (
                    row["path"].as_str().map(str::as_bytes),
                    row["tracked"].as_bool(),
                )
            })
            .collect::<Vec<_>>();
        let mut rows = Vec::new();
        let mut bound_assets = BTreeSet::new();
        let mut destinations = Vec::<&str>::new();
        for binding in &staging.bindings {
            let source = bind_asset(
                plan.assets.get(&binding.asset),
                || bound_assets.insert(binding.asset.as_str()),
                || names(&binding.destinations, true),
            )
            .map_err(|why| match why {
                AssetError::Unknown => error("unknown consumer asset"),
                AssetError::DuplicateOrInvalid => {
                    error("duplicate consumer asset or invalid destinations")
                }
            })?;
            for destination in &binding.destinations {
                no_symlink_parents(root, destination)?;
                let owner = write_owner(&owners, destination.as_bytes(), false, false)
                    .ok_or_else(|| error("consumer destination needs one untracked artifact"))?;
                no_symlink_parents(
                    root,
                    artifacts[owner]["path"]
                        .as_str()
                        .unwrap()
                        .trim_end_matches('/'),
                )?;
                if path_conflict(destination, &[&destinations, &sources], overlaps) {
                    return Err(error("overlapping consumer destination"));
                }
                destinations.push(destination.as_str());
                rows.push(StageRow {
                    asset: binding.asset.clone(),
                    source: source.clone(),
                    destination: destination.clone(),
                });
            }
        }
        if !ordered_members(
            &bound_assets.into_iter().collect::<Vec<_>>(),
            &plan.assets.keys().map(String::as_str).collect::<Vec<_>>(),
        ) {
            return Err(error("release staging must cover every asset"));
        }
        let registered: BTreeMap<String, Vec<Method>> = registration_view(
            root,
            "execution-methods",
            &read(&recipe.projects)?,
            recipe.limits.unit_seconds,
        )?;
        if !unique_methods(&registered.values().map(Vec::len).collect::<Vec<_>>()) {
            return Err(error("ambiguous registered operation"));
        }
        let mut actions = BTreeMap::new();
        for operation in &recipe.verification_operations {
            let action = registered
                .get(operation)
                .and_then(|v| v.first())
                .ok_or_else(|| error(format!("unknown registered operation: {operation}")))?;
            if !invocation_valid(
                recipe.tools.contains_key(&action.tool),
                action.argv.iter().any(|a| a.contains('\0')),
            ) {
                return Err(error("invalid operation tool or argv"));
            }
            actions.insert(operation.clone(), action.clone());
        }
        let mut ids = BTreeSet::new();
        let mut builds = BTreeMap::new();
        let mut tests = BTreeMap::new();
        let mut handoffs = Vec::<&str>::new();
        for unit in &recipe.units {
            let (build, manifest, asset, operation) = match unit {
                Unit::Build {
                    manifest, asset, ..
                } => (
                    true,
                    recipe.manifests.contains(manifest),
                    plan.assets.contains_key(asset),
                    false,
                ),
                Unit::Verify { operation, .. } => (
                    false,
                    false,
                    false,
                    recipe.verification_operations.contains(operation),
                ),
            };
            match admit_unit(
                policy::delivery::job_id(unit.id().as_bytes()),
                unit.id().contains('.'),
                ids.insert(unit.id().to_owned()),
                build,
                unit.needs().len(),
                manifest,
                asset,
                operation,
            ) {
                Admission::InvalidId => return Err(error("invalid or duplicate release unit")),
                Admission::InvalidBuild => {
                    return Err(error(
                        "unknown build manifest/asset or nonempty build needs",
                    ));
                }
                Admission::InvalidOperation => return Err(error("unknown verification operation")),
                Admission::Build => {
                    builds.insert(unit.id(), unit);
                }
                Admission::Verify => {
                    tests.insert(unit.id(), unit);
                }
            }
            no_symlink_parents(root, unit.handoff())?;
            if path_conflict(
                unit.handoff(),
                &[&handoffs, &sources, &destinations],
                overlaps,
            ) {
                return Err(error("overlapping release handoff directory"));
            }
            handoffs.push(unit.handoff());
        }
        if !unit_inventory(
            same_members(
                builds.values().map(|u| match u {
                    Unit::Build { manifest, .. } => manifest.as_str(),
                    _ => unreachable!(),
                }),
                recipe.manifests.iter().map(String::as_str),
            ),
            same_members(
                builds.values().map(|u| u.asset().unwrap()),
                plan.assets.keys().map(String::as_str),
            ),
            same_members(
                tests.values().map(|u| u.operation().unwrap()),
                recipe.verification_operations.iter().map(String::as_str),
            ),
        ) {
            return Err(error(
                "units must cover each manifest, asset and unfiltered operation exactly once",
            ));
        }
        for unit in tests.values() {
            if !verification_inputs(
                names(unit.needs(), false),
                policy::delivery::text_fields(
                    &unit
                        .needs()
                        .iter()
                        .map(|n| {
                            (
                                builds.get_key_value(n.as_str()).map(|(key, _)| *key),
                                n.as_str(),
                            )
                        })
                        .collect::<Vec<_>>(),
                ),
            ) {
                return Err(error(
                    "verification needs must be unique declared build units",
                ));
            }
        }
        let collector = &recipe.collector;
        if !collector_binding(
            policy::delivery::job_id(collector.id.as_bytes()),
            collector.id.contains('.'),
            ids.contains(&collector.id),
            same_members(
                collector.needs.iter().map(String::as_str),
                ids.iter().map(String::as_str),
            ),
            plan.assets.contains_key(&collector.package_asset),
        ) {
            return Err(error(
                "collector needs exact build/test membership and package asset",
            ));
        }
        no_symlink_parents(root, &collector.dependency_metadata)?;
        if path_conflict(&collector.dependency_metadata, &[&handoffs], overlaps) {
            return Err(error("collector metadata overlaps handoff"));
        }
        ids.insert(collector.id.clone());
        let units = ids.iter().map(String::as_str).collect::<Vec<_>>();
        if !capacity(
            ordered_members(
                &units,
                &recipe
                    .unit_costs
                    .keys()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
            ),
            recipe.unit_costs.values().all(|s| !s.is_empty()),
            recipe.units.len(),
            recipe.local_workers,
            recipe.limits.unit_seconds,
            recipe.limits.platform_seconds,
        ) {
            return Err(error(
                "release units need exact costs and positive limits/workers",
            ));
        }
        let platforms = recipe
            .native_jobs
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>();
        check_rows(&platforms, |_, platform| {
            let bindings = &recipe.native_jobs[*platform];
            if !registered_jobs(
                ordered_members(
                    &units,
                    &bindings.keys().map(String::as_str).collect::<Vec<_>>(),
                ),
                names(&bindings.values().cloned().collect::<Vec<_>>(), true),
            ) {
                return Err(error(
                    "native jobs need explicit exact unique unit bindings",
                ));
            }
            Ok(())
        })?;
        if !ordered_members(
            &recipe
                .native_frontends
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            &platforms,
        ) {
            return Err(error("native frontends need exact platform membership"));
        }
        let business_jobs: BTreeSet<_> = recipe
            .native_jobs
            .values()
            .flat_map(|bindings| bindings.values())
            .collect();
        let mut frontend_jobs = BTreeSet::new();
        for frontend in recipe.native_frontends.values() {
            if !frontend_binding(
                policy::delivery::job_id(frontend.job.as_bytes()),
                business_jobs.contains(&frontend.job),
                frontend_jobs.insert(&frontend.job),
                !frontend.cost.trim().is_empty(),
                frontend
                    .bootstrap_profile
                    .starts_with(".chrono-harness/ci/"),
                overlaps(&frontend.executable, &frontend.bootstrap_report),
                path_conflict(
                    &frontend.directory,
                    &[&handoffs, &destinations, &sources],
                    overlaps,
                ),
                overlaps(&frontend.directory, &collector.dependency_metadata),
            ) {
                return Err(error("invalid or overlapping native frontend binding"));
            }
            for relative in [
                &frontend.directory,
                &frontend.executable,
                &frontend.bootstrap_report,
                &frontend.bootstrap_profile,
            ] {
                no_symlink_parents(root, relative)?;
            }
            for relative in [&frontend.executable, &frontend.bootstrap_report] {
                no_symlink_parents(root, &format!("{}/{relative}", frontend.directory))?;
            }
        }
        for (operation, directories) in &recipe.failure_evidence {
            if !actions.contains_key(operation) || !names(directories, true) {
                return Err(error("invalid failure evidence operation or directories"));
            }
            let paths = directories.iter().map(String::as_str).collect::<Vec<_>>();
            check_rows(&paths, |index, directory| {
                let relative = directory
                    .strip_suffix('/')
                    .ok_or_else(|| error("failure evidence needs directories ending in /"))?;
                no_symlink_parents(root, relative)?;
                if write_owner(
                    &owners,
                    directory.as_bytes(),
                    true,
                    path_conflict(relative, &[&paths[..index]], overlaps),
                )
                .is_none()
                {
                    return Err(error(
                        "failure evidence needs nonoverlapping untracked artifact owners",
                    ));
                }
                Ok(())
            })?;
        }
        if !policy::delivery::text_fields(
            &recipe
                .verification_consumers
                .keys()
                .map(|n| {
                    (
                        tests.get_key_value(n.as_str()).map(|(key, _)| *key),
                        n.as_str(),
                    )
                })
                .collect::<Vec<_>>(),
        ) {
            return Err("E_RELEASE_CONSUMPTION: unknown verification unit".into());
        }
        let mut contracts = BTreeMap::new();
        for (name, unit) in &tests {
            let mut assets: Vec<_> = unit
                .needs()
                .iter()
                .map(|n| builds[n.as_str()].asset().unwrap())
                .collect();
            assets.sort_unstable();
            let contract = recipe.verification_consumers.get(*name);
            let observed = consumption(
                contract.is_some(),
                assets.len(),
                contract.is_some_and(|c| !c.need.trim().is_empty()),
                contract.is_some_and(|c| names(&c.release_assets, false)),
                contract.is_some_and(|c| {
                    same_members(
                        c.release_assets.iter().map(String::as_str),
                        assets.iter().copied(),
                    )
                }),
            );
            let (status, need, findings) = match observed {
                Consumption::Reject => {
                    return Err(format!(
                        "E_RELEASE_CONSUMPTION: execution dependencies differ from consumer assets: {name}"
                    ));
                }
                Consumption::Declared => ("declared", contract.map(|c| c.need.as_str()), vec![]),
                Consumption::Unused => ("unverified", None, vec![]),
                Consumption::Missing => {
                    ("unverified", None, vec!["W_RELEASE_CONSUMPTION_UNVERIFIED"])
                }
            };
            contracts.insert(name.to_string(),json!({"operation":unit.operation(),"needs":unit.needs(),"release_assets":assets,"need":need,"status":status,"findings":findings}));
        }
        Ok(Self {
            recipe,
            plan,
            actions,
            staging: rows,
            contracts,
        })
    }

    // verus-boundary 2241671e9dfead6417becbb9cb5ee6887df71b3b8f68c2f5b419b9fef7aa1614 Look up the unit by its decoded registry key.
    pub fn unit(&self, id: &str) -> Result<&Unit, String> {
        self.recipe
            .units
            .iter()
            .find(|u| u.id() == id)
            .ok_or_else(|| error(format!("unknown explicit release unit: {id}")))
    }

    /// 只观察当前 scope 实际需要的工具与 manifest；汇总不解析 Rust 绑定。
    // verus-boundary cb6daa385b4d5001bc682b8d75c7df4a78971a2b9e83d0fb1f4f3dc1fac3c715 Resolve the requested program names against native platform tool paths.
    pub fn tools(
        &self,
        root: &Path,
        scope: Scope<'_>,
    ) -> Result<BTreeMap<String, PathBuf>, String> {
        let mut required = BTreeSet::from(["git"]);
        let invocation = match scope {
            Scope::Collect => Invocation::Collect,
            Scope::Unit(id) => {
                let unit = self.unit(id)?;
                match unit {
                    Unit::Build { manifest, .. } => {
                        if !no_symlink_parents(root, manifest)?.is_file() {
                            return Err(error(format!("missing release manifest: {manifest}")));
                        }
                    }
                    Unit::Verify { operation, .. } => {
                        required.insert(&self.actions[operation].tool);
                    }
                }
                unit.invocation()
            }
        };
        let rust_required = policy::requires_rust(&invocation);
        if rust_required {
            required.insert("rustup");
        }
        required
            .into_iter()
            .filter(|name| needs_prepare_binding(rust_required, matches!(*name, "cargo" | "rustc")))
            .map(|name| {
                let program = self
                    .recipe
                    .tools
                    .get(name)
                    .ok_or_else(|| error(format!("missing tool binding: {name}")))?;
                Ok((name.to_owned(), resolve_program(root, program, None)?))
            })
            .collect()
    }
}
