//! 在登记消费路径暂存已验资产；观察记录真实身份与失败，不代填成功。
#[cfg(verus_keep_ghost)]
use super::{
    receipt::{StagedFile, staged_identity},
    same_executable, same_text,
    transport::ExecutableIdentity,
};
#[cfg(not(verus_keep_ghost))]
use crate::{
    receipt::{StagedFile, staged_identity},
    verified_recipe::{same_executable, same_text},
};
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

pub(crate) struct Binding {
    pub(crate) asset: String,
    pub(crate) source: String,
    pub(crate) destination: String,
    pub(crate) expected: ExecutableIdentity,
}

pub struct Staging {
    release_plan: String,
    host_config: String,
    bindings: Vec<Binding>,
    #[cfg(not(verus_keep_ghost))]
    observations: Vec<Value>,
}

verus! {
impl Staging {
    pub closed spec fn targets(&self) -> Seq<Seq<char>> {
        Seq::new(self.bindings@.len(),|i:int| self.bindings@[i].destination@)
    }
    /// Keep every registered target, in order, including repeated sources.
    pub fn destinations(&self) -> (paths:Vec<&str>)
        ensures paths.len() == self.targets().len(),
            forall|i:int| 0 <= i < paths.len() ==> #[trigger] paths@[i]@ == self.targets()[i],
    {
        let mut paths = Vec::with_capacity(self.bindings.len());
        let mut i = 0;
        while i < self.bindings.len()
            invariant i <= self.bindings.len(), paths.len() == i,
                forall|j:int| 0 <= j < i ==> #[trigger] paths@[j]@ == self.bindings@[j].destination@,
            decreases self.bindings.len()-i,
        {
            paths.push(self.bindings[i].destination.as_str());
            i += 1;
        }
        paths
    }
}

pub(crate) open spec fn source_matches(actual:ExecutableIdentity, expected:ExecutableIdentity) -> bool {
    actual.sha256@ == expected.sha256@ && actual.size == expected.size && actual.mode == expected.mode
}

/// The copy callback may run only for this binding and a matching source.
pub(crate) fn copy_binding<'a,R,W>(b:&'a Binding, read:R, write:W)
    -> (out:Result<(),String>)
    where R:FnOnce(&'a String)->Result<ExecutableIdentity,String>,
          W:FnOnce(&'a String,&'a String,&'a ExecutableIdentity)->Result<(),String>,
    requires read.requires((&b.source,)),
        forall|id:ExecutableIdentity| #[trigger] read.ensures((&b.source,),Ok(id)) && source_matches(id,b.expected)
            ==> write.requires((&b.source,&b.destination,&b.expected)),
    ensures exists|observed:Result<ExecutableIdentity,String>| #[trigger] read.ensures((&b.source,),observed)
        && match observed {
            Err(e) => out == Err(e),
            Ok(id) => if source_matches(id,b.expected) {
                write.ensures((&b.source,&b.destination,&b.expected),out)
            } else { out matches Err(e) && e@ == "E_RELEASE_STAGING: selected source changed before staging"@ },
        },
{
    let observed = read(&b.source);
    assert(read.ensures((&b.source,),observed));
    let actual = observed?;
    let expected = &b.expected;
    if !same_executable(&actual.sha256,actual.size,actual.mode,&expected.sha256,expected.size,expected.mode) {
        return Err("E_RELEASE_STAGING: selected source changed before staging".to_string());
    }
    write(&b.source,&b.destination,expected)
}

#[cfg(verus_keep_ghost)]
pub(crate) type Reading = (Seq<char>,Option<Seq<char>>,Option<u64>,Option<u64>,bool);

pub(crate) open spec fn reading(file:StagedFile) -> Reading {
    (file.path@,match file.digest { Some(d) => Some(d@), None => None },file.size,file.mode,file.clear)
}

pub(crate) open spec fn expected(path:Seq<char>,id:ExecutableIdentity) -> Reading {
    (path,Some(id.sha256@),Some(id.size),Some(id.mode as u64),true)
}

/// One logical read per path occurrence. The adapter keeps the first JSON
/// observation of a repeated path and emits a single sorted file vector.
pub(crate) trait Snapshot<'a> {
    spec fn reads(&self) -> Seq<Reading>;
    fn file<'b>(&'b mut self,path:&'a str) -> (f:StagedFile<'b>)
        where 'a:'b,
        ensures f.path@ == path@, final(self).reads() == old(self).reads().push(reading(f));
}

fn inspect<'a,M:Snapshot<'a>>(io:&mut M,path:&'a str,id:&ExecutableIdentity) -> (ok:bool)
    ensures final(io).reads().len() == old(io).reads().len()+1,
        final(io).reads().drop_last() == old(io).reads(),
        final(io).reads().last().0 == path@,
        ok == (final(io).reads().last() == expected(path@,*id)),
{
    let file = io.file(path);
    let wanted = StagedFile {path,digest:Some(id.sha256.as_str()),size:Some(id.size),
        mode:Some(id.mode as u64),clear:true};
    let ok = staged_identity(&file,&wanted);
    assert(ok == (reading(file) == expected(path@,*id)));
    assert(io.reads().drop_last() =~= old(io).reads());
    ok
}

pub(crate) open spec fn paths_seen(rows:Seq<Binding>,n:int,start:Seq<Reading>,end:Seq<Reading>) -> bool {
    end.len() == start.len()+2*n && end.take(start.len() as int) == start &&
    forall|j:int| #![trigger end[start.len()+2*j]] 0 <= j < n ==> {
        let k = start.len()+2*j;
        end[k].0 == rows[j].source@ && end[k+1].0 == rows[j].destination@
    }
}

pub(crate) open spec fn intact(rows:Seq<Binding>,n:int,offset:int,end:Seq<Reading>) -> bool {
    forall|j:int| #![trigger end[offset+2*j]] 0 <= j < n ==> {
        let k = offset+2*j;
        end[k] == expected(rows[j].source@,rows[j].expected)
            && end[k+1] == expected(rows[j].destination@,rows[j].expected)
    }
}

pub(crate) fn snapshot<'a,M:Snapshot<'a>>(rows:&'a [Binding],io:&mut M) -> (ok:bool)
    ensures paths_seen(rows@,rows.len() as int,old(io).reads(),final(io).reads()),
        ok == intact(rows@,rows.len() as int,old(io).reads().len() as int,final(io).reads()),
{
    let ghost start = io.reads();
    let ghost offset = start.len() as int;
    let mut i = 0;
    let mut all_match = true;
    assert(start.take(offset) =~= start);
    while i < rows.len()
        invariant offset == start.len(), i <= rows.len(), paths_seen(rows@,i as int,start,io.reads()),
            all_match == intact(rows@,i as int,offset,io.reads()),
        decreases rows.len()-i,
    {
        let ghost before = io.reads();
        let b = &rows[i];
        let source = inspect(io,b.source.as_str(),&b.expected);
        let ghost mid = io.reads();
        let destination = inspect(io,b.destination.as_str(),&b.expected);
        let ghost after = io.reads();
        proof {
            assert(after.take(offset) =~= start) by {
                assert forall|j:int| 0 <= j < offset implies #[trigger] after.take(offset)[j] == start[j] by {
                    assert(before.take(offset)[j] == before[j]);
                }
            }
            assert(after[offset+2*i] == mid.last());
            assert(after[offset+2*i+1] == after.last());
            assert forall|j:int| 0 <= j < i implies
                #[trigger] after[offset+2*j] == before[offset+2*j]
                && after[offset+2*j+1] == before[offset+2*j+1] by {}
            assert(paths_seen(rows@,i+1,start,after));
            assert(intact(rows@,i as int,offset,before) == intact(rows@,i as int,offset,after));
            assert(intact(rows@,i+1,offset,after) == (all_match && source && destination)) by {
                if intact(rows@,i+1,offset,after) {
                    assert(after[offset+2*i] == expected(b.source@,b.expected));
                }
            }
        }
        all_match = all_match && source && destination;
        i += 1;
    }
    all_match
}
}

#[cfg(not(verus_keep_ghost))]
struct Files<'a, 'r> {
    root: &'r Path,
    files: BTreeMap<&'a str, Value>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Snapshot<'a> for Files<'a, '_> {
    // verus-boundary bf32265b2a14212f8e9cf2192143ecedc20d3a7c1bc70c3b607d632532ad4926 Cache the first filesystem observation or read error for each literal path and project its original fields.
    fn file<'b>(&'b mut self, path: &'a str) -> StagedFile<'b>
    where
        'a: 'b,
    {
        let observed =
            self.files
                .entry(path)
                .or_insert_with(|| match transport::observe(self.root, path) {
                    Ok(identity) => identity.receipt(path),
                    Err(failure) => {
                        json!({"path":path,"sha256":null,"size":null,"mode":null,"error":failure})
                    }
                });
        crate::receipt::staged_file(path, observed)
    }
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

    // verus-boundary 848b71ed971881a425cacaceb08a18ccad0301224097c501afdf81f7109b0a05 Supply source observations and guarded filesystem copies to check_rows and copy_binding.
    pub fn copy(&self, root: &Path) -> Result<(), String> {
        crate::recipe::check_rows(&self.bindings, |_, binding| {
            copy_binding(
                binding,
                |source| transport::observe(root, source),
                |source, destination, expected| {
                    let path = crate::files::no_symlink_parents(root, source)?;
                    copy_member(root, &path, destination, expected)
                },
            )
        })
    }

    /// 即使某个路径读取失败，也保留全部可取得的观察；调用方保留原 child 结果。
    // verus-boundary 5eae802e6009dd20af955a4c0b3451a8f242bce58b9c563515be5a881bc89633 Serialize the phase and complete snapshot in path order.
    pub fn observe(&mut self, root: &Path, phase: &str, operation: Option<&str>) -> bool {
        let mut view = Files {
            root,
            files: BTreeMap::new(),
        };
        let matches = snapshot(&self.bindings, &mut view);
        self.observations.push(json!({"phase":phase,"operation":operation,"matches":matches,"files":view.files.values().collect::<Vec<_>>()}));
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
