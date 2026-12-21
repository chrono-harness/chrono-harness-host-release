//! 在登记消费路径暂存已验资产；观察记录真实身份与失败，不代填成功。
#[cfg(verus_keep_ghost)]
use super::same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::same_text;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub open spec fn selected_rows<B>(observations: Seq<Option<B>>) -> Seq<B>
    decreases observations.len(),
{
    if observations.len() == 0 { seq![] } else {
        let prefix = selected_rows(observations.drop_last());
        match observations.last() { Some(binding) => prefix.push(binding), None => prefix }
    }
}

#[verifier::prophetic]
pub open spec fn first_stage_error<'a,R,B,F>(rows: &'a [R], read:F, i:int, error:String, prefix: Seq<Option<B>>) -> bool
    where F: Fn(&'a R) -> Result<Option<B>,String>,
{
    0 <= i < rows.len() && read.ensures((&rows[i],),Err(error))
        && prefix.len() == i
        && forall|j:int| 0 <= j < i ==> #[trigger] read.ensures((&rows[j],),Ok(prefix[j]))
}

/// Reject unknown assets before decoding. Preserve the order and multiplicity
/// of every selected destination, stopping at the first invalid identity.
pub(crate) fn select_bindings<'a,R,B,F>(known: bool, rows: &'a [R], read: F)
    -> (result: Result<Vec<B>,String>)
    where F: Fn(&'a R) -> Result<Option<B>,String>,
    requires known ==> forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],)),
    ensures
        !known ==> (result matches Err(e) && e@ == "E_RELEASE_STAGING: unknown selected release asset"@),
        result matches Ok(bindings) ==> known && exists|values: Seq<Option<B>>|
            values.len() == rows.len() && bindings@ == #[trigger] selected_rows(values)
            && forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.ensures((&rows[i],),Ok(values[i])),
        known && result.is_err() ==> exists|i:int, p:Seq<Option<B>>| #[trigger]
            first_stage_error::<R,B,F>(rows,read,i,result->Err_0,p),
{
    if !known { return Err("E_RELEASE_STAGING: unknown selected release asset".to_string()); }
    let mut bindings = Vec::new();
    let mut i = 0;
    let ghost mut values = Seq::<Option<B>>::empty();
    while i < rows.len()
        invariant known, i <= rows.len(), values.len() == i,
            bindings@ == selected_rows(values),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] read.requires((&rows[j],)),
            forall|j:int| 0 <= j < i ==> #[trigger] read.ensures((&rows[j],),Ok(values[j])),
        decreases rows.len() - i,
    {
        let observed = read(&rows[i]);
        assert(read.ensures((&rows[i as int],),observed));
        let next = match observed {
            Err(e) => {
                let failed: Result<Vec<B>,String> = Err(e);
                assert(read.ensures((&rows[i as int],),Err(failed->Err_0)));
                assert(first_stage_error::<R,B,F>(rows,read,i as int,failed->Err_0,values));
                return failed;
            },
            Ok(value) => value,
        };
        if let Some(binding) = next { bindings.push(binding); }
        proof {
            let extended = values.push(next);
            assert(extended.drop_last() =~= values);
            assert(extended.last() == next);
            assert(bindings@ == selected_rows(extended));
            values = extended;
        }
        i += 1;
    }
    let result: Result<Vec<B>,String> = Ok(bindings);
    assert((result->Ok_0)@ == selected_rows(values));
    result
}

pub fn selected_source(path: Option<&str>, source: &str, explicit_null: bool) -> (ok: bool)
    ensures ok == (explicit_null && match path { Some(p) => p@ == source@, None => false }),
{
    match path { Some(p) => explicit_null && same_text(p, source), None => false }
}

pub fn copied_member(digest: &str, expected: &str, size: u64, expected_size: u64) -> (valid: bool)
    ensures valid == (digest@ == expected@ && size == expected_size),
{
    size == expected_size && same_text(digest, expected)
}
}
#[cfg(not(verus_keep_ghost))]
use crate::{
    recipe::Loaded,
    transport::{self, ExecutableIdentity},
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::Write,
    os::unix::fs::PermissionsExt,
    path::Path,
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 64d1d8ff45a63c6b4ba59559310b5d784feec5a2be7046b9fddd5865398f42d9 Format staging errors.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_STAGING: {message}")
}

#[cfg(not(verus_keep_ghost))]
struct Binding {
    asset: String,
    source: String,
    destination: String,
    expected: ExecutableIdentity,
}

#[cfg(not(verus_keep_ghost))]
pub struct Staging {
    release_plan: String,
    host_config: String,
    bindings: Vec<Binding>,
    observations: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
impl Staging {
    /// assets 来自所选 build 原件；只取这些资产登记的消费目的地。
    // verus-boundary b9282382a2e26bae30c6bb18ea504dcd3b09dd00cf2777a79b1a76901a9356aa Supply the plan key comparison to select_bindings and decode the selected JSON identities through selected_source.
    pub fn selected(loaded: &Loaded, assets: &Value) -> Result<Self, String> {
        let assets = assets
            .as_object()
            .ok_or_else(|| error("missing selected asset vector"))?;
        let known = crate::verified_recipe::delivery::text_fields(
            &assets
                .keys()
                .map(|id| {
                    (
                        loaded
                            .plan
                            .assets
                            .get_key_value(id)
                            .map(|(key, _)| key.as_str()),
                        id.as_str(),
                    )
                })
                .collect::<Vec<_>>(),
        );
        let bindings = select_bindings(known, &loaded.staging, |row| {
            let Some(asset) = assets.get(&row.asset) else {
                return Ok(None);
            };
            let identity = &asset["identity"];
            if !selected_source(
                identity["path"].as_str(),
                &row.source,
                identity.get("error") == Some(&Value::Null),
            ) {
                return Err(error("selected source identity differs from release plan"));
            }
            Ok(Some(Binding {
                asset: row.asset.clone(),
                source: row.source.clone(),
                destination: row.destination.clone(),
                expected: ExecutableIdentity::from_receipt(identity)?,
            }))
        })?;
        Ok(Self {
            release_plan: loaded.recipe.consumer_staging.release_plan.clone(),
            host_config: loaded.recipe.consumer_staging.host_config.clone(),
            bindings,
            observations: Vec::new(),
        })
    }

    /// 调用方用原 git 过程核这些字面路径未被跟踪，再暂存。
    // verus-boundary 49833709e41f5a9a5d1e8c3329fbaf27296e00f9f1bf89bd8d3a24874a820e52 Project the registered destination paths for native staging.
    pub fn destinations(&self) -> Vec<&str> {
        self.bindings
            .iter()
            .map(|b| b.destination.as_str())
            .collect()
    }

    // verus-boundary 4c7b3271982cf78b28b23c407911f8470ffedbbb04ae364dd334efcaf1c4e305 Copy files to registered paths and record filesystem results.
    pub fn copy(&self, root: &Path) -> Result<(), String> {
        for binding in &self.bindings {
            if transport::observe(root, &binding.source)? != binding.expected {
                return Err(error("selected source changed before staging"));
            }
            let source = crate::files::no_symlink_parents(root, &binding.source)?;
            copy_member(root, &source, &binding.destination, &binding.expected)?;
        }
        Ok(())
    }

    /// 即使某个路径读取失败，也保留全部可取得的观察；调用方保留原 child 结果。
    // verus-boundary b894e35de0482b70f5be166901cae175d06d3d8e8fd4191b0b0205ff53afbc2d Observe the actual staged executable metadata.
    pub fn observe(&mut self, root: &Path, phase: &str, operation: Option<&str>) -> bool {
        let mut files = BTreeMap::new();
        let mut matches = true;
        for binding in &self.bindings {
            for path in [&binding.source, &binding.destination] {
                let observed=files.entry(path.as_str()).or_insert_with(|| match transport::observe(root,path) {
                    Ok(identity)=>identity.receipt(path),
                    Err(failure)=>json!({"path":path,"sha256":null,"size":null,"mode":null,"error":failure}),
                });
                let expected = crate::receipt::StagedFile {
                    path,
                    digest: Some(&binding.expected.sha256),
                    size: Some(binding.expected.size),
                    mode: Some(u64::from(binding.expected.mode)),
                    clear: true,
                };
                matches &= crate::receipt::staged_identity(
                    &crate::receipt::staged_file(path, observed),
                    &expected,
                );
            }
        }
        self.observations.push(json!({"phase":phase,"operation":operation,"matches":matches,"files":files.values().collect::<Vec<_>>()}));
        matches
    }

    // verus-boundary 4254fdcff9b1b381cc39cb35da79b8cfdea39019f36d78ff3c326f22674c41ee Serialize the staging observations.
    pub fn receipt(&self) -> Value {
        let bindings:Vec<_>=self.bindings.iter().map(|b| json!({"asset":b.asset,"source":b.source,"destination":b.destination,"expected":b.expected.receipt(&b.source)})).collect();
        json!({"release_plan":self.release_plan,"host_config":self.host_config,"bindings":bindings,"observations":self.observations})
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1d44ade4004da519deb68cc9bcd715df32ef3cc23b0254b3b07ed1310bfb1da8 Stream the selected member and report copied_member mismatches.
pub(crate) fn copy_member(
    root: &Path,
    source: &Path,
    relative: &str,
    expected: &ExecutableIdentity,
) -> Result<(), String> {
    let destination = crate::files::prepare_publication(root, relative)?;
    let mut temporary = tempfile::NamedTempFile::new_in(
        destination
            .parent()
            .ok_or_else(|| error("missing destination parent"))?,
    )
    .map_err(error)?;
    let mut source = File::open(source).map_err(error)?;
    let (sha256, size) = crate::files::copy_hashed(&mut source, temporary.as_file_mut())?;
    if !copied_member(&sha256, &expected.sha256, size, expected.size) {
        return Err(error("source bytes changed during staging"));
    }
    temporary.as_file_mut().flush().map_err(error)?;
    temporary
        .as_file()
        .set_permissions(fs::Permissions::from_mode(expected.mode))
        .map_err(error)?;
    crate::files::no_symlink_parents(root, relative)?;
    temporary.persist(destination).map_err(error)?;
    Ok(())
}
