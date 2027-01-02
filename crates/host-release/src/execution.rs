//! 发布单元的真实执行：固定源码、原始操作、消费向量和原结果由本生产者发布。
#[cfg(verus_keep_ghost)]
use super::workflow_identity::{matches_at, segment};
#[cfg(not(verus_keep_ghost))]
use crate::identity::matches_at;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::{
    delivery::{elapsed_ns, span_within_limit},
    result_exit,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::{
    delivery::{elapsed_ns, span_within_limit},
    result_exit,
};

#[cfg(verus_keep_ghost)]
use super::{
    delivery as fields, native_delivery as package, process,
    receipt::Field,
    recipe::{self, Unit},
    requires_rust, same_executable,
    staging::Staging,
    transport,
};
#[cfg(not(verus_keep_ghost))]
use crate::{
    delivery as package,
    receipt::Field,
    verified_recipe::{delivery as fields, requires_rust, same_executable},
};
verus! {
pub fn import_asset(build: bool, selected: bool) -> (needed: bool)
    ensures needed == (build && selected),
{ build && selected }

pub fn consistent_compiler(requires_rust: bool, mismatch: bool) -> (ok: bool)
    ensures ok == (requires_rust ==> !mismatch),
{ !requires_rust || !mismatch }

/// The recipe key identifies the selection. Only its producing job can
/// identify a retained origin. A current job in a mixed run has no origin.
pub(crate) fn selected_source<'a,S,R,O,P,G>(unit:&'a Unit, recovery:Option<R>, select:P, get:G)
    -> (out:(S,Option<O>))
    where P:FnOnce(&'a str)->(S,&'a str), G:FnOnce(R,&'a str)->Option<O>,
    requires forall|id:&'a str| id@ == unit_id(*unit) ==> #[trigger] select.requires((id,)),
        forall|id:&'a str,pair:(S,&'a str)| id@ == unit_id(*unit) && recovery is Some
            && #[trigger] select.ensures((id,),pair) ==> get.requires((recovery.unwrap(),pair.1)),
    ensures exists|id:&'a str,pair:(S,&'a str)| id@ == unit_id(*unit)
        && #[trigger] select.ensures((id,),pair) && out.0 == pair.0
        && match recovery { None => out.1 == None, Some(r) => get.ensures((r,pair.1),out.1) },
{
    let id = unit.id();
    let pair = select(id);
    let origin = match recovery {
        Some(r) => get(r,pair.1),
        None => None,
    };
    (pair.0,origin)
}

pub(crate) open spec fn unit_id(unit:Unit) -> Seq<char> {
    match unit { Unit::Build{id,..} => id@, Unit::Verify{id,..} => id@ }
}

pub(crate) enum SelectedInput<V,L> {
    Build(V,String,L),
    Verification(V),
}

#[verifier::prophetic]
pub(crate) open spec fn from_source<'a,S,O,T,C,R>(unit:&'a Unit, source:(S,Option<O>),
    current:C, restored:R, out:Result<T,String>) -> bool
    where C:FnOnce(&'a Unit,S)->Result<T,String>, R:FnOnce(&'a Unit,O)->Result<T,String>,
{
    match source.1 {
        Some(o) => restored.ensures((unit,o),out),
        None => current.ensures((unit,source.0),out),
    }
}

/// Keep the unit phase on a failed read. Never retry a retained failure
/// against a current receipt. Project the key from the very original handed
/// to the pipeline, before it checks conflicts and records that input.
pub(crate) fn read_selected<'a,S,O,B,V,L,F,C,R,D,T,P,K>(
    unit:&'a Unit, phase:&mut String, source:(S,Option<O>),
    build:C, import:R, verify:D, restored:T, split:P, compiler:K)
    -> (out:Result<(SelectedInput<V,L>,Option<F>),String>)
    where C:FnOnce(&'a Unit,S)->Result<B,String>, R:FnOnce(&'a Unit,O)->Result<B,String>,
        D:FnOnce(&'a Unit,S)->Result<V,String>, T:FnOnce(&'a Unit,O)->Result<V,String>,
        P:FnOnce(B)->(V,String,L), K:FnOnce(&V)->Option<F>,
    requires
        unit is Build && source.1 is None ==> build.requires((unit,source.0)),
        unit is Build && source.1 is Some ==> import.requires((unit,source.1.unwrap())),
        unit is Verify && source.1 is None ==> verify.requires((unit,source.0)),
        unit is Verify && source.1 is Some ==> restored.requires((unit,source.1.unwrap())),
        forall|b:B| unit is Build && #[trigger] from_source(unit,source,build,import,Ok(b))
            ==> split.requires((b,)),
        forall|b:B,v:V,a:String,l:L| unit is Build && from_source(unit,source,build,import,Ok(b))
            && #[trigger] split.ensures((b,),(v,a,l)) ==> compiler.requires((&v,)),
        forall|v:V| unit is Verify && #[trigger] from_source(unit,source,verify,restored,Ok(v))
            ==> compiler.requires((&v,)),
    ensures
        final(phase)@ == (if unit is Build { "selected-build:"@ } else { "selected-verification:"@ })
            + unit_id(*unit),
        match unit {
            Unit::Build{..} => match out {
                Err(e) => from_source(unit,source,build,import,Err(e)),
                Ok((SelectedInput::Build(v,a,l),key)) => compiler.ensures((&v,),key)
                    && exists|b:B| #[trigger] from_source(unit,source,build,import,Ok(b))
                        && split.ensures((b,),(v,a,l)),
                _ => false,
            },
            Unit::Verify{..} => match out {
                Err(e) => from_source(unit,source,verify,restored,Err(e)),
                Ok((SelectedInput::Verification(v),key)) =>
                    from_source(unit,source,verify,restored,Ok(v)) && compiler.ensures((&v,),key),
                _ => false,
            },
        },
{
    let mut name = if unit.asset().is_some() {
        "selected-build:".to_string()
    } else {
        "selected-verification:".to_string()
    };
    name.push_str(unit.id());
    *phase = name;
    match unit {
        Unit::Build{..} => {
            let imported = match source.1 {
                Some(o) => import(unit,o)?,
                None => build(unit,source.0)?,
            };
            assert(from_source(unit,source,build,import,Ok(imported)));
            let (v,asset,lineage) = split(imported);
            let key = compiler(&v);
            Ok((SelectedInput::Build(v,asset,lineage),key))
        },
        Unit::Verify{..} => {
            let v = match source.1 {
                Some(o) => restored(unit,o)?,
                None => verify(unit,source.0)?,
            };
            assert(from_source(unit,source,verify,restored,Ok(v)));
            let key = compiler(&v);
            Ok((SelectedInput::Verification(v),key))
        },
    }
}

pub(crate) fn check_selected<'a,V,L,A,C>(item:&'a SelectedInput<V,L>,assets:A,check:C)
    -> (out:Result<(),String>)
    where C:FnOnce(&'a V,A)->Result<(),String>,
    requires item matches SelectedInput::Verification(v) ==> check.requires((v,assets)),
    ensures match item {
        SelectedInput::Verification(v) => check.ensures((v,assets),out),
        _ => out matches Err(e) && e@ == "E_RELEASE_EXECUTION: expected verification unit"@,
    },
{
    let SelectedInput::Verification(verified) = item else {
        return Err("E_RELEASE_EXECUTION: expected verification unit".to_string());
    };
    check(verified,assets)
}

/// JSON writes are external. Both branches retain the exact original under
/// the recipe id, even when the build asset or producing job has another name.
pub(crate) fn record_selected<'a,V,L,R,A,C>(unit:&'a Unit,item:SelectedInput<V,L>,report:R,
    asset:A, verification:C) -> (out:(&'a str,V))
    where A:FnOnce(R,String,L), C:FnOnce(R,&'a str,&V),
    requires item matches SelectedInput::Build(_,name,l) ==> asset.requires((report,name,l)),
        item matches SelectedInput::Verification(v) ==> forall|id:&'a str| id@ == unit_id(*unit)
            ==> #[trigger] verification.requires((report,id,&v)),
    ensures out.0@ == unit_id(*unit), match item {
        SelectedInput::Build(v,name,l) => out.1 == v && asset.ensures((report,name,l),()),
        SelectedInput::Verification(v) => out.1 == v && verification.ensures((report,out.0,&v),()),
    },
{
    let id = unit.id();
    let original = match item {
        SelectedInput::Build(v,name,lineage) => {
            asset(report,name,lineage);
            v
        },
        SelectedInput::Verification(v) => {
            verification(report,id,&v);
            v
        },
    };
    (id,original)
}

/// Proof-only history. The native adapter owns receipt decoding, filesystem
/// operations and commands. It may only record the input returned by read.
#[cfg(verus_keep_ghost)]
pub(crate) enum Event<F,T,S> {
    Read(Unit,Result<(T,Option<F>),String>),
    Check(T,Result<(),String>),
    Record(Unit,T),
    Select(Result<S,String>),
    Track(Seq<char>,Seq<Seq<char>>,Result<Vec<u8>,String>),
    Copy(S,Result<(),String>),
    Dependencies(Result<(),String>),
    Retain(Result<(),String>),
    Observe(S,Seq<char>,Option<Seq<char>>,bool,S),
    Save(S),
    Plan(Option<Seq<char>>,Result<Vec<String>,String>),
    Run(Seq<char>,Vec<String>,Option<Seq<char>>,Result<(),String>),
    Publish(Result<(),String>),
    Final(Result<(),String>),
}

pub(crate) open spec fn operation(op: Option<&str>) -> Option<Seq<char>> {
    match op { Some(s) => Some(s@), None => None }
}

pub(crate) trait Pipeline<F,T,S> {
    spec fn log(&self) -> Seq<Event<F,T,S>>;
    spec fn selected(&self) -> Set<Seq<char>>;
    spec fn local(&self) -> Option<F>;

    fn contains(&self,id:&str) -> (yes: bool)
        ensures yes == self.selected().contains(id@);
    fn fingerprint(&self) -> (v: Option<F>)
        ensures v == self.local();

    fn read(&mut self, unit:&Unit) -> (r: Result<(T,Option<F>),String>)
        ensures final(self).log() == old(self).log().push(Event::Read(*unit,r)),
            final(self).selected() == old(self).selected(), final(self).local() == old(self).local();

    fn check(&mut self, item:&T) -> (r: Result<(),String>)
        ensures final(self).log() == old(self).log().push(Event::Check(*item,r)),
            final(self).selected() == old(self).selected(), final(self).local() == old(self).local();

    fn record(&mut self, unit:&Unit, item:T)
        ensures final(self).log() == old(self).log().push(Event::Record(*unit,item)),
            final(self).selected() == old(self).selected(), final(self).local() == old(self).local();

    fn select_stage(&mut self) -> (r:Result<S,String>)
        ensures final(self).log() == old(self).log().push(Event::Select(r)), final(self).selected()==old(self).selected();
    fn tracking(&mut self,phase:&str,args:&[&str]) -> (r:Result<Vec<u8>,String>)
        ensures final(self).log() == old(self).log().push(Event::Track(phase@,arguments(args@),r)),
            final(self).selected()==old(self).selected();
    fn copy(&mut self,stage:&S) -> (r:Result<(),String>)
        ensures final(self).log() == old(self).log().push(Event::Copy(*stage,r)), final(self).selected()==old(self).selected();
    fn dependencies(&mut self) -> (r: Result<(),String>)
        ensures final(self).log() == old(self).log().push(Event::Dependencies(r)), final(self).selected()==old(self).selected();
    fn retain(&mut self) -> (r: Result<(),String>)
        ensures final(self).log() == old(self).log().push(Event::Retain(r));

    fn observe(&mut self, stage:&mut S, phase:&str, op:Option<&str>) -> (ok: bool)
        ensures final(self).log() == old(self).log().push(Event::Observe(*old(stage),phase@,operation(op),ok,*final(stage))),
            final(self).selected()==old(self).selected();
    fn save(&mut self, stage:&S)
        ensures final(self).log() == old(self).log().push(Event::Save(*stage)), final(self).selected()==old(self).selected();
    fn plan(&mut self, op:Option<&str>) -> (r: Result<Vec<String>,String>)
        ensures final(self).log() == old(self).log().push(Event::Plan(operation(op),r));
    fn run(&mut self, phase:&str, args:Vec<String>, op:Option<&str>) -> (r: Result<(),String>)
        ensures final(self).log() == old(self).log().push(Event::Run(phase@,args,operation(op),r));
    fn publish(&mut self) -> (r: Result<(),String>)
        ensures final(self).log() == old(self).log().push(Event::Publish(r));
    fn final_source(&mut self) -> (r: Result<(),String>)
        ensures final(self).log() == old(self).log().push(Event::Final(r));
}

pub(crate) open spec fn equal<F: Field>(a: Option<F>, b: Option<F>) -> bool {
    match (a,b) { (Some(x),Some(y)) => x.equals(&y), (None,None) => true, _ => false }
}

fn matches_fingerprint<F: Field>(a:&Option<F>, b:&Option<F>) -> (ok:bool)
    ensures ok == equal(*a,*b),
{
    match (a,b) { (Some(x),Some(y)) => x.agrees(y), (None,None) => true, _ => false }
}

pub(crate) open spec fn required(row: Unit, selected: Set<Seq<char>>, builds:bool) -> bool {
    match row {
        Unit::Build{id,..} => builds && selected.contains(id@),
        Unit::Verify{..} => !builds,
    }
}

/// Producers must supply a fingerprint and agree with the previous producer.
/// A verifier never replaces that fingerprint, even when it needs no Rust.
pub(crate) open spec fn conflict<F: Field>(row: Unit, previous:Option<F>, current:Option<F>)
    -> Option<Seq<char>>
{
    match row {
        Unit::Build{..} => if current is None {
            Some("E_RELEASE_EXECUTION: missing producer compiler fingerprint"@)
        } else if previous is Some && !equal(previous,current) {
            Some("E_RELEASE_EXECUTION: selected producer toolchain versions differ"@)
        } else { None },
        Unit::Verify{rust_toolchain,..} => if rust_toolchain && !equal(previous,current) {
            Some("E_RELEASE_EXECUTION: selected verification toolchain differs from producers"@)
        } else { None },
    }
}

#[cfg(verus_keep_ghost)]
pub(crate) type Log<F,T,S> = Seq<Event<F,T,S>>;

pub(crate) open spec fn step<F: Field,T,S>(row:Unit, selected:Set<Seq<char>>, builds:bool,
    before:Log<F,T,S>, previous:Option<F>, after:Log<F,T,S>, result:Result<Option<F>,String>) -> bool
{
    if !required(row,selected,builds) { after == before && result == Ok(previous) }
    else {
        exists|answer:Result<(T,Option<F>),String>| {
            let next = #[trigger] before.push(Event::Read(row,answer));
            match answer {
                Err(e) => after == next && result == Err(e),
                Ok((item,current)) => match conflict(row,previous,current) {
                    Some(message) => after == next && (result matches Err(e) && e@ == message),
                    None => if builds {
                        after == next.push(Event::Record(row,item)) && result == Ok(current)
                    } else {
                        (result matches Err(e) && after == next.push(Event::Check(item,Err(e)))) ||
                        (after == next.push(Event::Check(item,Ok(()))).push(Event::Record(row,item))
                            && result == Ok(previous))
                    },
                },
            }
        }
    }
}

fn next_input<F:Field,T,S,P:Pipeline<F,T,S>>(io:&mut P,row:&Unit,builds:bool, previous:Option<F>)
    -> (result:Result<Option<F>,String>)
    ensures step(*row,old(io).selected(),builds,old(io).log(),previous,final(io).log(),result),
        final(io).selected() == old(io).selected(), final(io).local() == old(io).local(),
{
    if builds {
        if !import_asset(row.asset().is_some(),io.contains(row.id())) { return Ok(previous); }
    } else if row.operation().is_none() { return Ok(previous); }
    let (item,current) = io.read(row)?;
    if builds {
        if current.is_none() {
            return Err("E_RELEASE_EXECUTION: missing producer compiler fingerprint".to_string());
        }
        if previous.is_some() && !matches_fingerprint(&previous,&current) {
            return Err("E_RELEASE_EXECUTION: selected producer toolchain versions differ".to_string());
        }
    } else if !consistent_compiler(requires_rust(&row.invocation()), !matches_fingerprint(&previous,&current)) {
        return Err("E_RELEASE_EXECUTION: selected verification toolchain differs from producers".to_string());
    }
    if !builds { io.check(&item)?; }
    io.record(row,item);
    Ok(if builds {current} else {previous})
}

#[cfg(verus_keep_ghost)]
type History<F,T,S> = Seq<(Log<F,T,S>,Option<F>)>;

/// One state per recipe position, including positions skipped by this pass.
pub(crate) open spec fn through<F:Field,T,S>(rows:Seq<Unit>, selected:Set<Seq<char>>, builds:bool,
    start:Log<F,T,S>, initial:Option<F>, n:int, end:Log<F,T,S>, last:Option<F>,
    history:History<F,T,S>) -> bool
{
    0 <= n <= rows.len() && history.len() == n+1
        && history[0] == (start,initial) && history[n] == (end,last)
        && forall|j:int| 0 <= j < n ==> step(rows[j],selected,builds,
            (#[trigger] history[j]).0,history[j].1,history[j+1].0,Ok(history[j+1].1))
}

pub(crate) open spec fn prefix<F:Field,T,S>(rows:Seq<Unit>, selected:Set<Seq<char>>, builds:bool,
    start:Log<F,T,S>, initial:Option<F>, n:int, end:Log<F,T,S>, last:Option<F>) -> bool
{
    exists|history:History<F,T,S>| through(rows,selected,builds,start,initial,n,end,last,history)
}

pub(crate) open spec fn scanned<F:Field,T,S>(rows:Seq<Unit>,selected:Set<Seq<char>>,builds:bool,
    start:Log<F,T,S>,initial:Option<F>,end:Log<F,T,S>,out:Result<Option<F>,String>) -> bool
{
    match out {
        Ok(last) => prefix(rows,selected,builds,start,initial,rows.len() as int,end,last),
        Err(e) => exists|i:int,prev:Log<F,T,S>,f:Option<F>| 0 <= i < rows.len()
            && #[trigger] prefix(rows,selected,builds,start,initial,i,prev,f)
            && step(rows[i],selected,builds,prev,f,end,Err(e)),
    }
}

fn inputs<F:Field,T,S,P:Pipeline<F,T,S>>(io:&mut P,rows:&[Unit],builds:bool,initial:Option<F>)
    -> (out:Result<Option<F>,String>)
    ensures scanned(rows@,old(io).selected(),builds,old(io).log(),initial,final(io).log(),out),
        final(io).selected() == old(io).selected(), final(io).local() == old(io).local(),
{
    let mut i=0usize;
    let mut last=initial;
    let ghost mut history=seq![(io.log(),initial)];
    assert(through(rows@,io.selected(),builds,old(io).log(),initial,0,io.log(),last,history));
    while i<rows.len()
        invariant i<=rows.len(), io.selected()==old(io).selected(), io.local()==old(io).local(),
            through(rows@,io.selected(),builds,old(io).log(),initial,i as int,io.log(),last,history),
        decreases rows.len()-i,
    {
        let ghost before=io.log();
        let ghost prev=last;
        assert(prefix(rows@,io.selected(),builds,old(io).log(),initial,i as int,before,prev));
        last=next_input(io,&rows[i],builds,last)?;
        assert(step(rows@[i as int],io.selected(),builds,before,prev,io.log(),Ok(last)));
        proof {
            let next=history.push((io.log(),last));
            assert forall|j:int| 0 <= j < i+1 implies step(rows@[j],io.selected(),builds,
                (#[trigger] next[j]).0,next[j].1,next[j+1].0,Ok(next[j+1].1)) by {
                assert(next[j] == history[j]);
                if j < i { assert(next[j+1] == history[j+1]); }
                else { assert(next[j+1] == (io.log(),last)); }
            }
            history=next;
        }
        i+=1;
    }
    assert(prefix(rows@,io.selected(),builds,old(io).log(),initial,i as int,io.log(),last));
    Ok(last)
}

/// The collector compares decoded values but keeps the file's original
/// spelling. A file error precedes the lookup of the current needs.
pub(crate) fn checked_dependencies<'a,V:Field,D,N>(
    source:&'a str, raw:&'a [u8], decode:D, needs:N,
) -> (out:Result<(&'a str,&'a [u8]),String>)
    where D:Fn(&'a [u8])->Result<V,String>,
        N:FnOnce(&'static str)->Result<&'a [u8],String>,
    requires decode.requires((raw,)),
        forall|file:V| #[trigger] decode.ensures((raw,),Ok(file))
            ==> needs.requires(("CHRONO_RELEASE_DEPENDENCIES",)),
        forall|bytes:&'a [u8]| #[trigger] needs.ensures(("CHRONO_RELEASE_DEPENDENCIES",),Ok(bytes))
            ==> decode.requires((bytes,)),
    ensures (out matches Err(e) && decode.ensures((raw,),Err(e)))
        || exists|file:V| #[trigger] decode.ensures((raw,),Ok(file)) && (
            (out matches Err(e) && needs.ensures(("CHRONO_RELEASE_DEPENDENCIES",),Err(e)))
            || exists|bytes:&'a [u8]| #[trigger] needs.ensures(("CHRONO_RELEASE_DEPENDENCIES",),Ok(bytes))
                && ((out matches Err(e) && decode.ensures((bytes,),Err(e)))
                    || exists|current:V| #[trigger] decode.ensures((bytes,),Ok(current)) &&
                        if file.equals(&current) { out == Ok((source,raw)) }
                        else { out matches Err(e)
                            && e@ == "E_RELEASE_EXECUTION: native current dependency metadata differs from selected downloads"@ }
                )
        ),
{
    let file = decode(raw)?;
    let bytes = needs("CHRONO_RELEASE_DEPENDENCIES")?;
    let current = decode(bytes)?;
    if !file.agrees(&current) {
        return Err("E_RELEASE_EXECUTION: native current dependency metadata differs from selected downloads".to_string());
    }
    Ok((source,raw))
}

/// Bind the declaration to the bytes sent to the newly created file. A
/// failed write or flush leaves the original error and no declaration.
pub(crate) fn retain_dependencies<'a,T,C,W,F,R>(
    checked:Result<(&'a str,&'a [u8]),String>, create:C, write:W, flush:F, record:R,
) -> (out:Result<(),String>)
    where C:FnOnce(&'static str)->Result<T,String>, W:FnOnce(&T,&'a [u8])->Result<(),String>,
        F:FnOnce(&T)->Result<(),String>, R:FnOnce(&'a str,&'static str,&'a [u8]),
    requires checked is Ok ==> create.requires(("dependency-file.json",)),
        forall|f:T| checked is Ok
            && #[trigger] create.ensures(("dependency-file.json",),Ok(f))
            ==> write.requires((&f,checked.unwrap().1)),
        forall|f:T| checked is Ok
            && #[trigger] create.ensures(("dependency-file.json",),Ok(f))
            && write.ensures((&f,checked.unwrap().1),Ok(())) ==> flush.requires((&f,)),
        forall|f:T| checked is Ok
            && #[trigger] create.ensures(("dependency-file.json",),Ok(f))
            && write.ensures((&f,checked.unwrap().1),Ok(())) && flush.ensures((&f,),Ok(()))
            ==> record.requires((checked.unwrap().0,"dependency-file.json",checked.unwrap().1)),
    ensures match checked {
        Err(e) => out == Err(e),
        Ok((source,raw)) => (out matches Err(e) && create.ensures(("dependency-file.json",),Err(e)))
            || exists|f:T| #[trigger] create.ensures(("dependency-file.json",),Ok(f)) && (
                (out matches Err(e) && write.ensures((&f,raw),Err(e)))
                || (write.ensures((&f,raw),Ok(())) && flush.ensures((&f,),out)
                    && (out is Ok ==> record.ensures((source,"dependency-file.json",raw),())))
            ),
    },
{
    let (source,raw) = checked?;
    let name = "dependency-file.json";
    let file = create(name)?;
    write(&file,raw)?;
    flush(&file)?;
    record(source,name,raw);
    Ok(())
}

pub(crate) open spec fn collected<F:Field,T,S>(rows:Seq<Unit>, start:Log<F,T,S>,
    selected:Set<Seq<char>>, key:Option<F>, end:Log<F,T,S>,out:Result<(),String>) -> bool
{
    (out matches Err(e) && end == start.push(Event::Dependencies(Err(e))))
        || {
            let next = start.push(Event::Dependencies(Ok(())));
            (out matches Err(e) && scanned(rows,selected,false,next,key,end,Err(e)))
                || exists|done:Log<F,T,S>,last:Option<F>|
                    #[trigger] scanned(rows,selected,false,next,key,done,Ok(last))
                    && end == done.push(Event::Retain(out))
        }
}

fn collect<F:Field,T,S,P:Pipeline<F,T,S>>(io:&mut P,rows:&[Unit],key:Option<F>) -> (out:Result<(),String>)
    ensures collected(rows@,old(io).log(),old(io).selected(),key,final(io).log(),out),
{
    io.dependencies()?;
    inputs(io,rows,false,key)?;
    io.retain()
}

pub(crate) open spec fn arguments(args:Seq<&str>) -> Seq<Seq<char>> {
    Seq::new(args.len(),|i:int| args[i]@)
}

pub(crate) open spec fn literals(targets:Seq<Seq<char>>) -> Seq<Seq<char>> {
    seq!["--literal-pathspecs"@,"ls-files"@,"-z"@,"--"@] + targets
}

pub(crate) fn literal_args<'a>(targets:&[&'a str]) -> (args:Vec<&'a str>)
    ensures arguments(args@) == literals(arguments(targets@)),
{
    let mut args = vec!["--literal-pathspecs","ls-files","-z","--"];
    let mut i = 0;
    while i < targets.len()
        invariant i <= targets.len(), args.len() == i+4,
            args@[0]@ == "--literal-pathspecs"@, args@[1]@ == "ls-files"@, args@[2]@ == "-z"@, args@[3]@ == "--"@,
            forall|j:int| 0 <= j < i ==> #[trigger] args@[j+4] == targets@[j],
        decreases targets.len()-i,
    {
        args.push(targets[i]);
        i += 1;
    }
    assert(arguments(args@) =~= literals(arguments(targets@))) by {
        assert forall|j:int| 0 <= j < args.len() implies
            #[trigger] arguments(args@)[j] == literals(arguments(targets@))[j] by {
            if j >= 4 { assert(args@[(j-4)+4] == targets@[j-4]); }
        }
    }
    args
}

pub(crate) open spec fn tracked<F,T>(start:Log<F,T,Staging>,stage:Staging,
    end:Log<F,T,Staging>,out:Result<(),String>) -> bool
{
    if stage.targets().len() == 0 { end == start && out == Ok(()) }
    else {
        exists|read:Result<Vec<u8>,String>| end == #[trigger] start.push(
            Event::Track("consumer-tracking"@,literals(stage.targets()),read))
            && match read {
                Err(e) => out == Err(e),
                Ok(bytes) => if bytes.len() == 0 { out == Ok(()) }
                    else { out matches Err(e) && e@ == "E_RELEASE_EXECUTION: release consumer destination is tracked by Git"@ },
            }
    }
}

pub(crate) fn check_targets<F,T,P:Pipeline<F,T,Staging>>(io:&mut P,stage:&Staging) -> (out:Result<(),String>)
    ensures tracked(old(io).log(),*stage,final(io).log(),out), final(io).selected()==old(io).selected(),
{
    let paths = stage.destinations();
    if paths.is_empty() { return Ok(()); }
    assert(arguments(paths@) =~= stage.targets());
    let args = literal_args(&paths);
    let read = io.tracking("consumer-tracking",&args);
    assert(io.log() == old(io).log().push(Event::Track("consumer-tracking"@,literals(stage.targets()),read)));
    if !read?.is_empty() {
        return Err("E_RELEASE_EXECUTION: release consumer destination is tracked by Git".to_string());
    }
    Ok(())
}

pub(crate) open spec fn saved_copy<F,T,S>(start:Log<F,T,S>,stage:S,
    end:Log<F,T,S>,out:Result<S,String>) -> bool
{
    exists|copied:Result<(),String>,ok:bool,last:S| end == #[trigger] start.push(Event::Copy(stage,copied))
        .push(Event::Observe(stage,"staged"@,None,ok,last)).push(Event::Save(last)) &&
        match copied {
            Err(e) => out == Err(e),
            Ok(()) => if ok { out == Ok(last) }
                else { out matches Err(e) && e@ == "E_RELEASE_EXECUTION: release staging identity mismatch"@ },
        }
}

/// Keep the first copy error, but never discard a partial filesystem observation.
pub(crate) fn copy_and_record<F,T,S,P:Pipeline<F,T,S>>(io:&mut P,stage:S) -> (out:Result<S,String>)
    ensures saved_copy(old(io).log(),stage,final(io).log(),out), final(io).selected()==old(io).selected(),
{
    let mut current = stage;
    let copied = io.copy(&current);
    let ok = io.observe(&mut current,"staged",None);
    io.save(&current);
    assert(io.log() == old(io).log().push(Event::Copy(stage,copied))
        .push(Event::Observe(stage,"staged"@,None,ok,current)).push(Event::Save(current)));
    copied?;
    if !ok {
        return Err("E_RELEASE_EXECUTION: release staging identity mismatch".to_string());
    }
    Ok(current)
}

pub(crate) open spec fn staged<F,T>(start:Log<F,T,Staging>,end:Log<F,T,Staging>,
    out:Result<Staging,String>) -> bool
{
    (out matches Err(e) && end == start.push(Event::Select(Err(e)))) ||
    exists|stage:Staging| {
        let ready = #[trigger] start.push(Event::Select(Ok(stage)));
        (out matches Err(e) && tracked(ready,stage,end,Err(e))) ||
        exists|checked:Log<F,T,Staging>| #[trigger] tracked(ready,stage,checked,Ok(()))
            && saved_copy(checked,stage,end,out)
    }
}

fn stage<F,T,P:Pipeline<F,T,Staging>>(io:&mut P) -> (out:Result<Staging,String>)
    ensures staged(old(io).log(),final(io).log(),out), final(io).selected()==old(io).selected(),
{
    let selected = io.select_stage()?;
    check_targets(io,&selected)?;
    copy_and_record(io,selected)
}

pub(crate) open spec fn prepared<F:Field,T>(rows:Seq<Unit>, start:Log<F,T,Staging>,
    selected:Set<Seq<char>>, local:Option<F>, package:bool, rust:bool,
    end:Log<F,T,Staging>,out:Result<Staging,String>) -> bool
{
    (out matches Err(e) && scanned(rows,selected,true,start,None,end,Err(e))) ||
    exists|built:Log<F,T,Staging>,key:Option<F>|
        #[trigger] scanned(rows,selected,true,start,None,built,Ok(key)) &&
        if package && key is None {
            end==built && (out matches Err(e) && e@ == "E_RELEASE_EXECUTION: collector has no selected producers"@)
        } else if !package && rust && key is Some && !equal(key,local) {
            end==built && (out matches Err(e) && e@ == "E_RELEASE_EXECUTION: verification toolchain differs from selected producers"@)
        } else if !package {
            staged(built,end,out)
        } else {
            (out matches Err(e) && staged(built,end,Err(e))) ||
                exists|stage:Staging,after:Log<F,T,Staging>| #[trigger] staged(built,after,Ok(stage)) && {
                    match out {
                        Err(e) => collected(rows,after,selected,key,end,Err(e)),
                        Ok(s) => s==stage && collected(rows,after,selected,key,end,Ok(())),
                    }
                }
        }
}

fn prepare<F:Field,T,P:Pipeline<F,T,Staging>>(io:&mut P,rows:&[Unit],package:bool,rust:bool) -> (out:Result<Staging,String>)
    ensures prepared(rows@,old(io).log(),old(io).selected(),old(io).local(),package,rust,final(io).log(),out),
{
    let key = inputs(io,rows,true,None)?;
    if package {
        if key.is_none() {
            return Err("E_RELEASE_EXECUTION: collector has no selected producers".to_string());
        }
    } else if rust && key.is_some() && !matches_fingerprint(&key,&io.fingerprint()) {
        return Err("E_RELEASE_EXECUTION: verification toolchain differs from selected producers".to_string());
    }
    let stage = stage(io)?;
    if package {
        collect(io,rows,key)?;
    }
    Ok(stage)
}

pub(crate) open spec fn finished<F,T,S>(log:Log<F,T,S>, package:bool, end:Log<F,T,S>,out:Result<(),String>) -> bool {
    if package {
        (out matches Err(e) && end == log.push(Event::Publish(Err(e))))
        || end == log.push(Event::Publish(Ok(()))).push(Event::Final(out))
    } else { end == log.push(Event::Final(out)) }
}

pub(crate) open spec fn job_name(package:bool) -> Seq<char> { if package { "package"@ } else { "verification"@ } }
pub(crate) open spec fn after_phase(package:bool) -> Seq<char> { if package { "after-package"@ } else { "after-verification"@ } }
pub(crate) open spec fn attempted<F,T,S>(log:Log<F,T,S>, stage:S, args:Vec<String>,
    op:Option<Seq<char>>, end:Log<F,T,S>,out:Result<(),String>) -> bool
{
    let package = op is None;
    let phase = job_name(package);
    let after = after_phase(package);
    exists|result:Result<(),String>, intact:bool, last:S| {
        let saved = #[trigger] log.push(Event::Run(phase,args,op,result))
            .push(Event::Observe(stage,after,op,intact,last)).push(Event::Save(last));
        match result {
            Err(e) => end == saved && out == Err(e),
            Ok(()) => if !intact {
                end == saved && (out matches Err(e) && e@ == if package {
                    "E_RELEASE_EXECUTION: changed consumer after package"@
                } else { "E_RELEASE_EXECUTION: changed release consumer after verification"@ })
            } else { finished(saved,package,end,out) },
        }
    }
}

fn attempt<F,T,S,P:Pipeline<F,T,S>>(io:&mut P,stage:S,args:Vec<String>,op:Option<&str>)
    -> (out:Result<(),String>)
    ensures attempted(old(io).log(),stage,args,operation(op),final(io).log(),out),
{
    let mut stage=stage;
    let package=op.is_none();
    let ghost before=io.log();
    let ghost initial=stage;
    let result=io.run(if package {"package"} else {"verification"},args,op);
    // The observation and its receipt survive a child failure. That original
    // error takes precedence over any concurrent change to staged files.
    let intact=io.observe(&mut stage,if package {"after-package"} else {"after-verification"},op);
    io.save(&stage);
    assert(io.log() == before.push(Event::Run(job_name(package),args,operation(op),result))
        .push(Event::Observe(initial,after_phase(package),operation(op),intact,stage))
        .push(Event::Save(stage)));
    result?;
    if !intact {
        return Err(if package {
            "E_RELEASE_EXECUTION: changed consumer after package".to_string()
        } else {
            "E_RELEASE_EXECUTION: changed release consumer after verification".to_string()
        });
    }
    if package { io.publish()?; }
    io.final_source()
}

/// Resolve verification argv before observing files. A package plan writes
/// to disk and therefore cannot be prepared before the snapshot succeeds.
pub(crate) open spec fn consumed<F,T,S>(start:Log<F,T,S>,stage:S,op:Option<Seq<char>>,
    end:Log<F,T,S>,out:Result<(),String>) -> bool
{
    if op is None {
        exists|next:S,ok:bool| {
            let ready = #[trigger] start.push(Event::Observe(stage,"before-package"@,op,ok,next));
            if !ok {
                end==ready.push(Event::Save(next)) && (out matches Err(e) &&
                    e@ == "E_RELEASE_EXECUTION: changed consumer before package"@)
            } else {
                (out matches Err(e) && end == ready.push(Event::Plan(op,Err(e)))) ||
                exists|args:Vec<String>| attempted(#[trigger] ready.push(Event::Plan(op,Ok(args))),next,args,op,end,out)
            }
        }
    } else {
        (out matches Err(e) && end == start.push(Event::Plan(op,Err(e)))) ||
        exists|args:Vec<String>,next:S,ok:bool| {
            let ready = #[trigger] start.push(Event::Plan(op,Ok(args)))
                .push(Event::Observe(stage,"before-verification"@,op,ok,next));
            if !ok {
                end==ready.push(Event::Save(next)) && (out matches Err(e) &&
                    e@ == "E_RELEASE_EXECUTION: changed consumer before verification"@)
            } else { attempted(ready,next,args,op,end,out) }
        }
    }
}

fn consume<F,T,S,P:Pipeline<F,T,S>>(io:&mut P, stage:S,op:Option<&str>)
    -> (out:Result<(),String>)
    ensures consumed(old(io).log(),stage,operation(op),final(io).log(),out),
{
    let mut stage=stage;
    let args=if op.is_none() {
        if !io.observe(&mut stage,"before-package",op) {
            io.save(&stage);
            return Err("E_RELEASE_EXECUTION: changed consumer before package".to_string());
        }
        io.plan(op)?
    } else {
        let argv=io.plan(op)?;
        if !io.observe(&mut stage,"before-verification",op) {
            io.save(&stage);
            return Err("E_RELEASE_EXECUTION: changed consumer before verification".to_string());
        }
        argv
    };
    attempt(io,stage,args,op)
}

pub(crate) fn run_selected<F:Field,T,P:Pipeline<F,T,Staging>>(io:&mut P, rows:&[Unit], op:Option<&str>,rust:bool)
    -> (out:Result<(),String>)
    ensures
        (out matches Err(e) && prepared(rows@,old(io).log(),old(io).selected(),old(io).local(),
            op is None,rust,final(io).log(),Err(e)))
        || exists|ready:Log<F,T,Staging>,stage:Staging| #[trigger] prepared(rows@,old(io).log(),
            old(io).selected(),old(io).local(),op is None,rust,ready,Ok(stage))
            && consumed(ready,stage,operation(op),final(io).log(),out),
{
    let stage = prepare(io,rows,op.is_none(),rust)?;
    consume(io,stage,op)
}
/// Preserve the original map insertion order, including the dependency before
/// any stream. The adapter projects fields but never chooses a stream.
pub(crate) type Original<'a,T> = (&'a str,&'a T);

#[verifier::prophetic]
pub(crate) open spec fn stream_prefix<'a,T,F>(rows:&'a [T], get:F,
    files:Seq<[Original<'a,T>;2]>) -> bool
    where F:Fn(&'a T,&'static str)->(Option<&'a str>,&'a T)
{
    files.len() <= rows.len() && forall|i:int| #![trigger files[i]] 0 <= i < files.len() ==> {
        let pair = files[i];
        get.ensures((&rows[i],"stdout"),(Some(pair[0].0),pair[0].1))
        && get.ensures((&rows[i],"stderr"),(Some(pair[1].0),pair[1].1))
    }
}

#[verifier::prophetic]
pub(crate) open spec fn missing_stream<'a,T,F>(row:&'a T,get:F) -> bool
    where F:Fn(&'a T,&'static str)->(Option<&'a str>,&'a T)
{
    (exists|v:&'a T| #[trigger] get.ensures((row,"stdout"),(None,v)))
    || ((exists|name:&'a str,t:&'a T| #[trigger] get.ensures((row,"stdout"),(Some(name),t)))
        && (exists|v:&'a T| #[trigger] get.ensures((row,"stderr"),(None,v))))
}

#[verifier::prophetic]
pub(crate) open spec fn stream_failure<'a,T,F>(rows:&'a [T],get:F) -> bool
    where F:Fn(&'a T,&'static str)->(Option<&'a str>,&'a T)
{
    exists|prefix:Seq<[Original<'a,T>;2]>| #[trigger] stream_prefix(rows,get,prefix)
        && prefix.len() < rows.len() && missing_stream(&rows[prefix.len() as int],get)
}

pub(crate) fn original_files<'a,T,F>(dependency:(Option<&'a str>,&'a T),
    processes:Option<&'a [T]>, get:F)
    -> (out:Result<(Original<'a,T>,Vec<[Original<'a,T>;2]>),String>)
    where F:Fn(&'a T,&'static str)->(Option<&'a str>,&'a T),
    requires processes matches Some(rows) ==> forall|i:int| 0 <= i < rows.len() ==>
        #[trigger] get.requires((&rows[i],"stdout")),
        processes matches Some(rows) ==> forall|i:int| 0 <= i < rows.len() ==>
        #[trigger] get.requires((&rows[i],"stderr")),
    ensures match (dependency.0,processes) {
        (None,_) => out matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing original dependency path"@,
        (_,None) => out matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing original processes"@,
        (Some(path),Some(rows)) => match out {
            Ok((dep,files)) => dep == (path,dependency.1) && files.len() == rows.len()
                && stream_prefix(rows,get,files@),
            Err(e) => e@ == "E_RELEASE_EXECUTION: missing original stream path"@
                && stream_failure(rows,get),
        },
    },
{
    let Some(path) = dependency.0 else {
        return Err("E_RELEASE_EXECUTION: missing original dependency path".to_string());
    };
    let Some(rows) = processes else {
        return Err("E_RELEASE_EXECUTION: missing original processes".to_string());
    };
    let mut files:Vec<[Original<'a,T>;2]> = Vec::new();
    while files.len() < rows.len()
        invariant processes == Some(rows), dependency.0 == Some(path), stream_prefix(rows,get,files@),
            forall|i:int| 0 <= i < rows.len() ==> #[trigger] get.requires((&rows[i],"stdout")),
            forall|i:int| 0 <= i < rows.len() ==> #[trigger] get.requires((&rows[i],"stderr")),
        decreases rows.len()-files.len(),
    {
        let row = &rows[files.len()];
        let first = get(row,"stdout");
        assert(get.ensures((row,"stdout"),first));
        let Some(stdout) = first.0 else {
            assert(get.ensures((row,"stdout"),(None,first.1)));
            assert(stream_failure(rows,get)) by {
                assert(missing_stream(row,get));
                assert(stream_prefix(rows,get,files@));
            }
            return Err("E_RELEASE_EXECUTION: missing original stream path".to_string());
        };
        let second = get(row,"stderr");
        assert(get.ensures((row,"stderr"),second));
        let Some(stderr) = second.0 else {
            assert(get.ensures((row,"stdout"),(Some(stdout),first.1)));
            assert(get.ensures((row,"stderr"),(None,second.1)));
            assert(stream_failure(rows,get)) by {
                assert(missing_stream(row,get));
                assert(stream_prefix(rows,get,files@));
            }
            return Err("E_RELEASE_EXECUTION: missing original stream path".to_string());
        };
        files.push([(stdout,first.1),(stderr,second.1)]);
    }
    Ok(((path,dependency.1),files))
}

pub(crate) fn original_frontend<T,F>(present:bool,seconds:u64,read:F)
    -> (out:Result<Option<T>,String>)
    where F:FnOnce(u64)->Result<T,String>,
    requires present ==> read.requires((seconds,)),
    ensures if present {
        match out {
            Ok(Some(files)) => read.ensures((seconds,),Ok(files)),
            Ok(None) => false,
            Err(e) => read.ensures((seconds,),Err(e)),
        }
    } else { out == Ok(None) },
{
    if !present { return Ok(None); }
    Ok(Some(read(seconds)?))
}

pub(crate) fn frontend_entry<F>(name:&str,insert:F) -> (out:Result<(),String>)
    where F:FnOnce(String)->bool,
    requires forall|s:String| s@ == "frontend/"@ + name@ ==> #[trigger] insert.requires((s,)),
    ensures exists|s:String| #[trigger] s@ == "frontend/"@ + name@ && (
        (insert.ensures((s,),true) && out == Ok(()))
        || (insert.ensures((s,),false) && (out matches Err(e)
            && e@ == "E_RELEASE_EXECUTION: duplicate original frontend evidence path"@))),
{
    let mut key = "frontend/".to_string();
    key.push_str(name);
    if insert(key) { Ok(()) }
    else { Err("E_RELEASE_EXECUTION: duplicate original frontend evidence path".to_string()) }
}

/// The copy completes (including flush) before its measured identity can
/// authorize the original declaration. An I/O failure keeps its message.
pub(crate) fn copy_original<'a,T,F>(name:&'a str,record:&'a T,hash:Option<&str>,size:Option<u64>,copy:F)
    -> (out:Result<(),String>)
    where F:FnOnce(&'a str,&'a T)->Result<(String,u64),String>,
    requires copy.requires((name,record)),
    ensures (out matches Err(e) && copy.ensures((name,record),Err(e)))
        || exists|v:(String,u64)| #[trigger] copy.ensures((name,record),Ok(v)) && (
            if (hash matches Some(s) && s@ == v.0@) && size == Some(v.1) { out == Ok(()) }
            else { out matches Err(e)
                && e@ == "E_RELEASE_EXECUTION: original selected evidence changed during retention"@ }),
{
    let (sha,len) = copy(name,record)?;
    if !fields::text_fields(&[(hash,sha.as_str())]) || size != Some(len) {
        return Err("E_RELEASE_EXECUTION: original selected evidence changed during retention".to_string());
    }
    Ok(())
}

/// Compare the JSON identity fields as-is, including null. The selected
/// platform may exist without a usable member object.
pub(crate) fn package_members<'a,T:Field>(schema:Option<&str>, actual:[&T;3], pinned:[&T;3],
    count:usize, selected:bool, members:Option<&'a [&'a str]>, planned:&[&str])
    -> (out:Result<&'a [&'a str],String>)
    ensures if !fields::text_pair((schema,"chrono-release/v1")) || count != 1 || !selected
        || !(forall|i:int| 0 <= i < 3 ==> actual@[i].equals(pinned@[i])) {
        out matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package source/version/platform mismatch"@
    } else {
        match members {
            None => out matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing final package assets"@,
            Some(keys) => if package::same_inventory(keys,planned) { out == Ok(keys) }
                else { out matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package asset membership mismatch"@ },
        }
    },
{
    let valid = package_matches(fields::text_fields(&[(schema,"chrono-release/v1")]),
        actual[0].agrees(pinned[0]),actual[1].agrees(pinned[1]),actual[2].agrees(pinned[2]),count,selected);
    assert forall|i:int| valid && 0 <= i < 3 implies actual@[i].equals(pinned@[i]) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    if !valid {
        return Err("E_RELEASE_EXECUTION: final package source/version/platform mismatch".to_string());
    }
    let Some(keys) = members else { return Err("E_RELEASE_EXECUTION: missing final package assets".to_string()); };
    if !recipe::ordered_members(keys,planned) {
        return Err("E_RELEASE_EXECUTION: final package asset membership mismatch".to_string());
    }
    Ok(keys)
}

/// The manifest has unique keys and the native directory supplies distinct
/// names. Appending one fixed suffix preserves distinctness and cannot name
/// release.json. Requiring the exact count excludes additional files.
pub(crate) open spec fn complete_package(members:&[&str],platform:&str,
    names:Set<Seq<char>>,count:usize) -> bool
{
    count == members.len()+1 && names.contains("release.json"@)
    && forall|i:int| 0 <= i < members.len() ==>
        names.contains(#[trigger] members@[i]@ + "-"@ + platform@)
}

pub(crate) fn package_files<N:recipe::preview::Names>(members:&[&str],platform:&str,
    files:&N,count:usize) -> (ok:bool)
    ensures ok == complete_package(members,platform,files.keys(),count),
{
    if count == 0 || count-1 != members.len() || !files.has("release.json") { return false; }
    let mut i = 0;
    while i < members.len()
        invariant i <= members.len(), count == members.len()+1, files.keys().contains("release.json"@),
            forall|j:int| 0 <= j < i ==> files.keys().contains(#[trigger] members@[j]@ + "-"@ + platform@),
        decreases members.len()-i,
    {
        let name = package::package_name(members[i],platform);
        if !files.has(&name) {
            assert(!files.keys().contains(members@[i as int]@ + "-"@ + platform@));
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) open spec fn packed_identity(declared:package::AssetRecord,name:Seq<char>,
    actual:transport::ExecutableIdentity,expected:transport::ExecutableIdentity) -> bool
{
    package::matches_file(declared,name,actual.sha256@,actual.size)
        && actual.sha256@ == expected.sha256@ && actual.size == expected.size && actual.mode == expected.mode
}

/// A wrong filename takes priority over filesystem and receipt errors.
/// Return the observation itself, not a reconstruction from either input.
pub(crate) fn packed_asset<'a,O,R>(asset:&'a str,platform:&str,declared:package::AssetRecord,observe:O,read:R)
    -> (out:Result<(String,transport::ExecutableIdentity),String>)
    where O:FnOnce(&str)->Result<transport::ExecutableIdentity,String>,
          R:FnOnce(&'a str)->Result<transport::ExecutableIdentity,String>,
    requires forall|s:&str| s@ == asset@ + "-"@ + platform@ && fields::text_pair((declared.0,s))
        ==> #[trigger] observe.requires((s,)),
        forall|s:&str,v:transport::ExecutableIdentity| s@ == asset@ + "-"@ + platform@
            && fields::text_pair((declared.0,s)) && #[trigger] observe.ensures((s,),Ok(v)) ==> read.requires((asset,)),
    ensures exists|s:&str| #[trigger] s@ == asset@ + "-"@ + platform@ && (
        if !fields::text_pair((declared.0,s)) {
            out matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package asset filename mismatch"@
        } else {
            (out matches Err(e) && observe.ensures((s,),Err(e)))
            || exists|a:transport::ExecutableIdentity| #[trigger] observe.ensures((s,),Ok(a)) && (
                (out matches Err(e) && read.ensures((asset,),Err(e)))
                || exists|b:transport::ExecutableIdentity| #[trigger] read.ensures((asset,),Ok(b))
                    && if packed_identity(declared,s@,a,b) {
                        out matches Ok(v) && v.0@ == s@ && v.1 == a
                    } else { out matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package asset byte/mode mismatch"@ })
        }),
{
    let name = package::package_name(asset,platform);
    let path = name.as_str();
    if !fields::text_fields(&[(declared.0,path)]) {
        return Err("E_RELEASE_EXECUTION: final package asset filename mismatch".to_string());
    }
    let observed = observe(path);
    assert(observe.ensures((path,),observed));
    let a = observed?;
    let b = read(asset)?;
    if !same_executable(&a.sha256,a.size,a.mode,&b.sha256,b.size,b.mode)
        || !fields::text_fields(&[(declared.1,a.sha256.as_str())]) || declared.2 != Some(a.size) {
        return Err("E_RELEASE_EXECUTION: final package asset byte/mode mismatch".to_string());
    }
    Ok((name,a))
}

pub(crate) fn assembled_package<'a,N:recipe::preview::Names,A,F,M>(members:&[&'a str],
    platform:&str,files:&N,count:usize,inspect:F,manifest:M)
    -> (out:Result<((String,u64),Vec<(&'a str,A)>),String>)
    where F:Fn(&'a str)->Result<A,String>, M:FnOnce(&'static str)->Result<(String,u64),String>,
    requires forall|i:int| 0 <= i < members.len() && complete_package(members,platform,files.keys(),count)
        ==> #[trigger] inspect.requires((members[i],)),
        complete_package(members,platform,files.keys(),count)
            && (forall|i:int| 0 <= i < members.len() ==> #[trigger] package::asset_read(inspect,members[i]))
            ==> manifest.requires(("release.json",)),
    ensures if !complete_package(members,platform,files.keys(),count) {
        out matches Err(e) && e@ == "E_RELEASE_EXECUTION: final package file membership mismatch"@
    } else {
        match out {
            Err(e) => package::inventory_error(inspect,members@,e)
                || (manifest.ensures(("release.json",),Err(e)) && forall|i:int| 0 <= i < members.len()
                    ==> #[trigger] package::asset_read(inspect,members[i])),
            Ok((identity,rows)) => rows.len() == members.len()
                && manifest.ensures(("release.json",),Ok(identity))
                && forall|i:int| 0 <= i < members.len() ==> (#[trigger] rows@[i]).0 == members[i]
                    && inspect.ensures((members[i],),Ok(rows@[i].1)),
        }
    },
{
    if !package_files(members,platform,files,count) {
        return Err("E_RELEASE_EXECUTION: final package file membership mismatch".to_string());
    }
    let rows = package::read_inventory(members,inspect)?;
    assert forall|i:int| 0 <= i < members.len() implies #[trigger] package::asset_read(inspect,members[i]) by {
        assert(inspect.ensures((members[i],),Ok(rows@[i].1)));
    }
    let identity = manifest("release.json")?;
    Ok((identity,rows))
}

pub(crate) open spec fn verification_call(args:Vec<String>, tool:String, options:&[String]) -> bool {
    args.len() == options.len() + 1 && args@[0]@ == tool@
        && forall|i:int| 0 <= i < options.len() ==> args@[i+1]@ == #[trigger] options@[i]@
}

/// A verification action needs its registered tool and options. Only the
/// collector may write the plan and start the package command.
pub(crate) fn selected_plan<'a,'b,V,K>(op:Option<&'a str>, verify:V, pack:K)
    -> (out:Result<Vec<String>,String>)
    where V:FnOnce(&'a str)->Result<(String,&'b [String]),String>,
        K:FnOnce()->Result<Vec<String>,String>,
    requires op matches Some(key) ==> verify.requires((key,)),
        op is None ==> pack.requires(()),
    ensures match op {
        None => pack.ensures((),out),
        Some(key) => (out matches Err(e) && verify.ensures((key,),Err(e)))
            || exists|row:(String,&'b [String])| #[trigger] verify.ensures((key,),Ok(row))
                && (out matches Ok(args) && verification_call(args,row.0,row.1)),
    },
{
    if let Some(key) = op {
        let (tool,options) = verify(key)?;
        return Ok(verification_args(tool,options));
    }
    pack()
}

pub(crate) open spec fn pack_call(args:Vec<String>, program:String, root:String, plan:String, package:String) -> bool {
    args.len() == 8 && args@[0] == program && args@[1]@ == "pack"@
        && args@[2]@ == "--root"@ && args@[3] == root
        && args@[4]@ == "--plan"@ && args@[5] == plan
        && args@[6]@ == "--output"@ && args@[7] == package
}

pub(crate) fn pack_args<P,F>(program:&P,root:&P,plan:&P,package:&P,text:F)
    -> (out:Result<Vec<String>,String>)
    where F:Fn(&P)->Result<String,String>,
    requires text.requires((program,)), text.requires((root,)), text.requires((plan,)), text.requires((package,)),
    ensures (out matches Err(e) && text.ensures((program,),Err(e)))
        || exists|p:String| #[trigger] text.ensures((program,),Ok(p)) && (
            (out matches Err(e) && text.ensures((root,),Err(e)))
            || exists|r:String| #[trigger] text.ensures((root,),Ok(r)) && (
                (out matches Err(e) && text.ensures((plan,),Err(e)))
                || exists|f:String| #[trigger] text.ensures((plan,),Ok(f)) && (
                    (out matches Err(e) && text.ensures((package,),Err(e)))
                    || exists|d:String| #[trigger] text.ensures((package,),Ok(d))
                        && (out matches Ok(args) && pack_call(args,p,r,f,d))))),
{
    let p = text(program)?;
    let r = text(root)?;
    let f = text(plan)?;
    let d = text(package)?;
    Ok(vec![p,"pack".to_string(),"--root".to_string(),r,
        "--plan".to_string(),f,"--output".to_string(),d])
}

/// The registered executable must resolve before a missing version can fail.
/// The writer returns the path it wrote. No argv is built on a write error.
pub(crate) fn pack_plan<'a,P,L,W,A>(asset:&'a str,version:Option<&'a str>,locate:L,write:W,args:A)
    -> (out:Result<Vec<String>,String>)
    where L:FnOnce(&'a str)->Result<P,String>,
        W:FnOnce(&'static str,&'a str)->Result<P,String>,
        A:FnOnce(P,P,&'static str)->Result<Vec<String>,String>,
    requires locate.requires((asset,)),
        version matches Some(v) ==> forall|p:P| #[trigger] locate.ensures((asset,),Ok(p))
            ==> write.requires(("release-plan.json",v)),
        forall|p:P,v:&'a str,f:P| #[trigger] locate.ensures((asset,),Ok(p)) && version == Some(v)
            && #[trigger] write.ensures(("release-plan.json",v),Ok(f)) ==> args.requires((p,f,"package")),
    ensures (out matches Err(e) && locate.ensures((asset,),Err(e)))
        || exists|p:P| #[trigger] locate.ensures((asset,),Ok(p)) && match version {
            None => out matches Err(e) && e@ == "E_RELEASE_EXECUTION: missing resolved release version"@,
            Some(v) => (out matches Err(e) && write.ensures(("release-plan.json",v),Err(e)))
                || exists|f:P| #[trigger] write.ensures(("release-plan.json",v),Ok(f))
                    && args.ensures((p,f,"package"),out),
        },
{
    let program = locate(asset)?;
    let Some(v) = version else {
        return Err("E_RELEASE_EXECUTION: missing resolved release version".to_string());
    };
    let file = write("release-plan.json",v)?;
    args(program,file,"package")
}

/// Destination resolution (including links) precedes the collision check.
/// Do not even resolve the source after a collision.
pub(crate) fn move_member<'a,P,D,C,M>(name:&'a str, destination:D, occupied:C, rename:M)
    -> (out:Result<(),String>)
    where D:FnOnce(&'a str)->Result<P,String>, C:FnOnce(&P)->bool,
        M:FnOnce(&'a str,P)->Result<(),String>,
    requires destination.requires((name,)),
        forall|p:P| #[trigger] destination.ensures((name,),Ok(p)) ==> occupied.requires((&p,)),
        forall|p:P| #[trigger] destination.ensures((name,),Ok(p)) && occupied.ensures((&p,),false)
            ==> rename.requires((name,p)),
    ensures (out matches Err(e) && destination.ensures((name,),Err(e)))
        || exists|p:P| #[trigger] destination.ensures((name,),Ok(p)) && (
            (occupied.ensures((&p,),true) && (out matches Err(e)
                && e@ == "E_RELEASE_EXECUTION: package output collision"@))
            || (occupied.ensures((&p,),false) && rename.ensures((name,p),out))),
{
    let target = destination(name)?;
    if occupied(&target) {
        return Err("E_RELEASE_EXECUTION: package output collision".to_string());
    }
    rename(name,target)
}

/// Unlike read-only validation, successful moves have observable effects
/// even if a later member fails. Record their exact order in the proof.
#[cfg(verus_keep_ghost)]
pub(crate) enum OutputEvent<T> {
    Move(Seq<char>,Result<(),String>),
    Remove(Result<(),String>),
    Record(T),
}

pub(crate) trait PackageOutput<T> {
    spec fn events(&self) -> Seq<OutputEvent<T>>;
    fn transfer(&mut self,name:&str) -> (r:Result<(),String>)
        ensures final(self).events() == old(self).events().push(OutputEvent::Move(name@,r));
    fn remove(&mut self) -> (r:Result<(),String>)
        ensures final(self).events() == old(self).events().push(OutputEvent::Remove(r));
    fn record(&mut self,identity:T)
        ensures final(self).events() == old(self).events().push(OutputEvent::Record(identity));
}

pub(crate) open spec fn moved<T>(before:Seq<OutputEvent<T>>, names:Seq<String>, n:int) -> Seq<OutputEvent<T>> {
    before.push(OutputEvent::Move("release.json"@,Ok(())))
        + Seq::new(n as nat, |i:int| OutputEvent::Move(names[i]@,Ok(())))
}

pub(crate) open spec fn handed_off<T>(before:Seq<OutputEvent<T>>, names:Seq<String>, identity:T,
    after:Seq<OutputEvent<T>>, out:Result<(),String>) -> bool
{
    let complete = moved(before,names,names.len() as int);
    match out {
        Err(e) => after == before.push(OutputEvent::Move("release.json"@,Err(e)))
            || (exists|i:int| 0 <= i < names.len() && after ==
                (#[trigger] moved(before,names,i)).push(OutputEvent::Move(names[i]@,Err(e))))
            || after == complete.push(OutputEvent::Remove(Err(e))),
        Ok(()) => after == complete.push(OutputEvent::Remove(Ok(()))).push(OutputEvent::Record(identity)),
    }
}

pub(crate) fn publish_output<T,P:PackageOutput<T>>(io:&mut P,
    checked:Result<(T,Option<Vec<String>>),String>) -> (out:Result<(),String>)
    ensures match checked {
        Err(e) => final(io).events() == old(io).events() && out == Err(e),
        Ok((_,None)) => final(io).events() == old(io).events() && (out matches Err(e)
            && e@ == "E_RELEASE_EXECUTION: missing package asset vector"@),
        Ok((id,Some(names))) => handed_off(old(io).events(),names@,id,final(io).events(),out),
    },
{
    let (identity,paths) = checked?;
    let Some(names) = paths else {
        return Err("E_RELEASE_EXECUTION: missing package asset vector".to_string());
    };
    let ghost before = io.events();
    io.transfer("release.json")?;
    assert(io.events() =~= moved(before,names@,0));
    let mut i = 0;
    while i < names.len()
        invariant i <= names.len(), io.events() == moved(before,names@,i as int),
            before == old(io).events(), checked == Ok((identity,Some(names))),
        decreases names.len()-i,
    {
        let result = io.transfer(names[i].as_str());
        assert(io.events() == moved(before,names@,i as int).push(OutputEvent::Move(names@[i as int]@,result)));
        result?;
        assert(io.events() =~= moved(before,names@,i+1)) by {
            let prev = moved(before,names@,i as int);
            let next = moved(before,names@,i+1);
            assert forall|j:int| 0 <= j < next.len() implies #[trigger] next[j] == io.events()[j] by {
                if j < prev.len() {
                    assert(next[j] == prev[j]);
                } else {
                    assert(next[j] == OutputEvent::Move(names@[i as int]@,Ok(())));
                }
            }
        }
        i += 1;
    }
    io.remove()?;
    io.record(identity);
    Ok(())
}

/// Use the same monotonic start for every command in the unit. The wire
/// timeout retains nanoseconds; only the command metadata rounds up.
pub(crate) struct Budget {
    pub seconds: u64,
    pub nanos: u32,
    pub ceiling: u64,
}

pub(crate) open spec fn time_left(unit:u64, platform:u64, elapsed:u64, fraction:u32) -> int {
    let limit = if unit < platform { unit } else { platform };
    (limit - elapsed) * 1000000000 - fraction
}

pub(crate) fn command_budget(argv:&[String], unit:u64, platform:u64, elapsed:u64, fraction:u32)
    -> (out:Result<Budget,String>)
    requires fraction < 1000000000,
    ensures if argv.len() == 0 {
        out matches Err(e) && e@ == "E_RELEASE_EXECUTION: empty release command"@
    } else if time_left(unit,platform,elapsed,fraction) <= 0 {
        out matches Err(e) && e@ == "E_RELEASE_EXECUTION: registered release unit span exhausted"@
    } else {
        out matches Ok(b) && b.nanos < 1000000000
            && b.seconds * 1000000000 + b.nanos == time_left(unit,platform,elapsed,fraction)
            && b.ceiling == b.seconds + (if b.nanos > 0 { 1int } else { 0int })
    },
{
    if argv.len() == 0 {
        return Err("E_RELEASE_EXECUTION: empty release command".to_string());
    }
    let limit = if unit < platform { unit } else { platform };
    if elapsed >= limit {
        return Err("E_RELEASE_EXECUTION: registered release unit span exhausted".to_string());
    }
    let ceiling = limit - elapsed;
    if fraction == 0 {
        Ok(Budget { seconds:ceiling, nanos:0, ceiling })
    } else {
        Ok(Budget { seconds:ceiling-1, nanos:1000000000-fraction, ceiling })
    }
}

/// The descriptor entry is never forwarded, even with an undecodable value.
pub(crate) fn child_entry<'a>(key:Option<&'a str>, value:Option<&'a str>, descriptors:&str)
    -> (out:Result<Option<(&'a str,&'a str)>,String>)
    ensures match key {
        None => out matches Err(e) && e@ == "E_RELEASE_EXECUTION: non UTF-8 release environment key"@,
        Some(k) => if k@ == descriptors@ { out == Ok(None) } else { match value {
            None => out matches Err(e) && e@ == "E_RELEASE_EXECUTION: non UTF-8 release environment value"@,
            Some(v) => out == Ok(Some((k,v))),
        }},
    },
{
    let Some(k) = key else {
        return Err("E_RELEASE_EXECUTION: non UTF-8 release environment key".to_string());
    };
    if str::eq(k,descriptors) { return Ok(None); }
    let Some(v) = value else {
        return Err("E_RELEASE_EXECUTION: non UTF-8 release environment value".to_string());
    };
    Ok(Some((k,v)))
}

/// Only pack needs the registered Git directory. Keep missing Git distinct
/// from a path with no parent, and retain every old search entry in order.
pub(crate) fn package_path<P,G,S>(phase:&str, lookup:G, split:S)
    -> (out:Result<Option<Vec<P>>,String>)
    where G:FnOnce(&'static str)->Option<Option<P>>, S:FnOnce(&'static str)->Vec<P>,
    requires phase@ == "package"@ ==> lookup.requires(("git",)),
        forall|p:P| phase@ == "package"@ && #[trigger] lookup.ensures(("git",),Some(Some(p)))
            ==> split.requires(("PATH",)),
    ensures if phase@ != "package"@ { out == Ok(None) } else {
        match out {
            Err(e) => (lookup.ensures(("git",),None)
                && e@ == "E_RELEASE_EXECUTION: registered release Git tool is missing"@)
                || (lookup.ensures(("git",),Some(None))
                && e@ == "E_RELEASE_EXECUTION: registered release Git tool has no parent"@),
            Ok(None) => false,
            Ok(Some(paths)) => exists|parent:P, rest:Vec<P>|
                #[trigger] lookup.ensures(("git",),Some(Some(parent))) && #[trigger] split.ensures(("PATH",),rest)
                && paths@ == seq![parent] + rest@,
        }
    },
{
    if !str::eq(phase,"package") { return Ok(None); }
    let Some(parent) = lookup("git") else {
        return Err("E_RELEASE_EXECUTION: registered release Git tool is missing".to_string());
    };
    let Some(first) = parent else {
        return Err("E_RELEASE_EXECUTION: registered release Git tool has no parent".to_string());
    };
    let mut paths = vec![first];
    let mut prior = split("PATH");
    paths.append(&mut prior);
    Ok(Some(paths))
}

/// Proof-only order. Failure evidence (including its own diagnostics) goes
/// before the process record, then transport errors in producer/stream order.
#[cfg(verus_keep_ghost)]
pub(crate) enum JournalEvent<R> {
    Failure(Seq<char>,Option<Seq<char>>,i32,Seq<String>,Seq<u8>,Seq<u8>,R,String,R),
    Record(R),
    Errors(Seq<char>,Seq<String>),
}

pub(crate) trait Journal<R> {
    spec fn events(&self) -> Seq<JournalEvent<R>>;
    fn failure(&mut self, phase:&str, op:Option<&str>, code:i32, argv:&[String],
        stdout:&[u8], stderr:&[u8], record:R) -> (v:(String,R))
        ensures final(self).events() == old(self).events().push(JournalEvent::Failure(
            phase@,operation(op),code,argv@,stdout@,stderr@,record,v.0,v.1));
    fn record(&mut self, record:R)
        ensures final(self).events() == old(self).events().push(JournalEvent::Record(record));
    fn errors(&mut self, component:&str, failures:&[String])
        ensures final(self).events() == old(self).events().push(JournalEvent::Errors(component@,failures@));
}

pub(crate) type ChildFailure = (String,i32,String);

pub(crate) open spec fn recorded<R>(before:Seq<JournalEvent<R>>, record:R,
    captured:process::CapturedProcess) -> Seq<JournalEvent<R>>
{
    before.push(JournalEvent::Record(record))
        .push(JournalEvent::Errors("original process transport"@,captured.failures@))
        .push(JournalEvent::Errors("original process transport"@,captured.stdout.failures@))
        .push(JournalEvent::Errors("original process transport"@,captured.stderr.failures@))
}

pub(crate) fn complete_command<R,J:Journal<R>>(io:&mut J, child:&mut Option<ChildFailure>,
    phase:&str, op:Option<&str>, argv:&[String], captured:process::CapturedProcess, record:R)
    -> (out:Result<Vec<u8>,String>)
    ensures
        match captured.child_exit {
            Some(code) if code != 0 => final(child).is_some() && final(child).unwrap().0@ == phase@
                && final(child).unwrap().1 == code && exists|saved:R|
                    final(io).events() == #[trigger] recorded(old(io).events().push(
                        JournalEvent::Failure(phase@,operation(op),code,argv@,captured.stdout.bytes@,
                            captured.stderr.bytes@,record,final(child).unwrap().2,saved)),saved,captured),
            _ => *final(child) == *old(child) && final(io).events() == recorded(old(io).events(),record,captured),
        },
        if captured.child_exit == Some(0i32) && captured.captured() {
            out == Ok(captured.stdout.bytes)
        } else {
            out matches Err(e) && e@ == match *final(child) {
                Some(f) => f.2@,
                None => "E_RELEASE_EXECUTION: original process or output transport failed"@,
            }
        },
{
    let mut record = record;
    if let Some(code) = captured.child_exit {
        if code != 0 {
            let (message,saved) = io.failure(phase,op,code,argv,&captured.stdout.bytes,
                &captured.stderr.bytes,record);
            *child = Some((phase.to_string(),code,message));
            record = saved;
        }
    }
    let ghost prior = io.events();
    io.record(record);
    let component = "original process transport";
    io.errors(component,&captured.failures);
    io.errors(component,&captured.stdout.failures);
    io.errors(component,&captured.stderr.failures);
    assert(io.events() == recorded(prior,record,captured));
    if !captured.passed() {
        return Err(match child {
            Some(f) => f.2.as_str().to_string(),
            None => "E_RELEASE_EXECUTION: original process or output transport failed".to_string(),
        });
    }
    Ok(captured.stdout.bytes)
}

/// A dirty status is a verdict only after both identity reads. A Git or
/// decoding error still wins, and the failing command keeps its own phase.
#[cfg(verus_keep_ghost)]
pub(crate) enum SourceEvent {
    Status(Seq<char>,Seq<&'static str>,Result<Vec<u8>,String>),
    Identity(Seq<char>,Seq<&'static str>,Result<String,String>),
}

pub(crate) trait SourceRead {
    spec fn reads(&self) -> Seq<SourceEvent>;
    fn status(&mut self, phase:&str, args:&[&'static str]) -> (r:Result<Vec<u8>,String>)
        ensures final(self).reads() == old(self).reads().push(SourceEvent::Status(phase@,args@,r));
    fn identity(&mut self, phase:&str, args:&[&'static str]) -> (r:Result<String,String>)
        ensures final(self).reads() == old(self).reads().push(SourceEvent::Identity(phase@,args@,r));
}

pub(crate) struct SourceCheck {
    pub status:Vec<u8>,
    pub commit:String,
    pub tree:String,
}

pub(crate) open spec fn status_read(r:Result<Vec<u8>,String>) -> SourceEvent {
    SourceEvent::Status("source-clean-final"@,seq!["status","--porcelain","--untracked-files=normal"],r)
}
pub(crate) open spec fn commit_read(r:Result<String,String>) -> SourceEvent {
    SourceEvent::Identity("source-final"@,seq!["rev-parse","HEAD"],r)
}
pub(crate) open spec fn tree_read(r:Result<String,String>) -> SourceEvent {
    SourceEvent::Identity("tree-final"@,seq!["rev-parse","HEAD^{tree}"],r)
}

pub(crate) fn read_source<S:SourceRead>(io:&mut S) -> (out:Result<SourceCheck,String>)
    ensures ({
        let before = old(io).reads();
        let after = final(io).reads();
        match out {
            Err(e) => after == before.push(status_read(Err(e)))
                || (exists|clean:Vec<u8>| after == before.push(#[trigger] status_read(Ok(clean))).push(commit_read(Err(e))))
                || (exists|clean:Vec<u8>, id:String| after == before.push(#[trigger] status_read(Ok(clean)))
                    .push(#[trigger] commit_read(Ok(id))).push(tree_read(Err(e)))),
            Ok(c) => after == before.push(status_read(Ok(c.status)))
                .push(commit_read(Ok(c.commit))).push(tree_read(Ok(c.tree))),
        }
    }),
{
    let status = io.status("source-clean-final",&["status","--porcelain","--untracked-files=normal"]);
    assert(io.reads() == old(io).reads().push(status_read(status)));
    let status = status?;
    let commit = io.identity("source-final",&["rev-parse","HEAD"]);
    assert(io.reads() == old(io).reads().push(status_read(Ok(status))).push(commit_read(commit)));
    let commit = commit?;
    let tree = io.identity("tree-final",&["rev-parse","HEAD^{tree}"])?;
    Ok(SourceCheck { status, commit, tree })
}

pub(crate) fn fixed_source(read:Result<SourceCheck,String>,commit:Option<&str>,tree:Option<&str>)
    -> (out:Result<(),String>)
    ensures match read {
        Err(e) => out == Err(e),
        Ok(c) => if c.status.len() == 0 && operation(commit) == Some(c.commit@)
            && operation(tree) == Some(c.tree@) { out == Ok(()) }
            else { out matches Err(e) && e@ == "E_RELEASE_EXECUTION: fixed release source changed during unit"@ }
    },
{
    let c = read?;
    if !c.status.is_empty() || !fields::text_fields(&[(commit,c.commit.as_str()),(tree,c.tree.as_str())]) {
        return Err("E_RELEASE_EXECUTION: fixed release source changed during unit".to_string());
    }
    Ok(())
}

/// The clock and OS values are external. Keep preparation errors ahead of
/// launch and bind the complete argument tail and both timeout projections.
pub(crate) fn launch<'a,E,P,T,Env,Path,Run>(argv:&'a [String],phase:&'a str,
    unit:u64, platform:u64, elapsed:u64, fraction:u32, env:Env, path:Path, run:Run)
    -> (out:Result<T,String>)
    where Env:FnOnce()->Result<E,String>, Path:FnOnce(&'a str)->Result<P,String>,
        Run:FnOnce(&'a String,&'a [String],Budget,E,P)->Result<T,String>,
    requires fraction < 1000000000,
        argv.len() > 0 && time_left(unit,platform,elapsed,fraction) > 0 ==> env.requires(()),
        forall|e:E| argv.len() > 0 && time_left(unit,platform,elapsed,fraction) > 0
            && #[trigger] env.ensures((),Ok(e)) ==> path.requires((phase,)),
        forall|tail:&'a [String], b:Budget, e:E, p:P| argv.len() > 0
            && time_left(unit,platform,elapsed,fraction) > 0 && env.ensures((),Ok(e))
            && path.ensures((phase,),Ok(p)) && tail@ == argv@.subrange(1,argv.len() as int)
            && b.nanos < 1000000000
            && b.seconds * 1000000000 + b.nanos == time_left(unit,platform,elapsed,fraction)
            && b.ceiling == b.seconds + (if b.nanos == 0 { 0int } else { 1int })
            ==> #[trigger] run.requires((&argv@[0],tail,b,e,p)),
    ensures if argv.len() == 0 {
        out matches Err(e) && e@ == "E_RELEASE_EXECUTION: empty release command"@
    } else if time_left(unit,platform,elapsed,fraction) <= 0 {
        out matches Err(e) && e@ == "E_RELEASE_EXECUTION: registered release unit span exhausted"@
    } else {
        (out matches Err(e) && env.ensures((),Err(e)))
        || exists|vars:E| #[trigger] env.ensures((),Ok(vars)) && (
            (out matches Err(e) && path.ensures((phase,),Err(e)))
            || exists|p:P, b:Budget, args:&'a [String]| path.ensures((phase,),Ok(p))
                && #[trigger] run.ensures((&argv@[0],args,b,vars,p),out)
                && args@ == argv@.subrange(1,argv.len() as int)
                && b.nanos < 1000000000
                && b.seconds * 1000000000 + b.nanos == time_left(unit,platform,elapsed,fraction)
                && b.ceiling == b.seconds + (if b.nanos == 0 { 0int } else { 1int }))
    },
{
    let budget = command_budget(argv,unit,platform,elapsed,fraction)?;
    let variables = env()?;
    let search = path(phase)?;
    run(&argv[0],vstd::slice::slice_subrange(argv,1,argv.len()),budget,variables,search)
}

pub fn package_matches(schema: bool, version: bool, commit: bool, tree: bool,
    count: usize, platform: bool) -> (ok: bool)
    ensures ok == (schema && version && commit && tree && count == 1 && platform),
{
    count == 1 && platform && schema && version && commit && tree
}

/// The producer and reader agree on the exact recipe version, including the space
/// separating it from the compiler build metadata.
pub(crate) open spec fn compiler_matches(raw: Seq<u8>, version: Seq<u8>) -> bool {
    segment(raw, 0, "rustc ".spec_bytes()) && segment(raw, 6, version)
        && 6 + version.len() < raw.len() && raw[(6 + version.len()) as int] == 32
}

pub(crate) fn compiler_version(raw: &[u8], version: &[u8]) -> (accepted: bool)
    ensures accepted == compiler_matches(raw@, version@),
{
    matches_at(raw, 0, "rustc ".as_bytes()) && matches_at(raw, 6, version)
        && raw.len() - 6 > version.len() && raw[6 + version.len()] == 32
}

pub(crate) open spec fn installed(argv: Seq<String>, components: Seq<String>, i: int) -> bool {
    argv[6+2*i]@ == "--component"@ && argv[7+2*i]@ == components[i]@
}

pub(crate) open spec fn install_prefix(argv: Seq<String>, rustup: &str,
    version: &str, components: Seq<String>, n: int) -> bool {
    0 <= n <= components.len() && argv.len() == 6 + 2*n
        && argv[0]@ == rustup@ && argv[1]@ == "toolchain"@ && argv[2]@ == "install"@
        && argv[3]@ == version@ && argv[4]@ == "--profile"@ && argv[5]@ == "minimal"@
        && forall|i:int| 0 <= i < n ==> #[trigger] installed(argv, components, i)
}

pub(crate) fn install_args(rustup: &str, version: &str, components: &[String]) -> (args: Vec<String>)
    ensures install_prefix(args@,rustup,version,components@,components.len() as int),
{
    let mut args = vec![rustup.to_string(), "toolchain".to_string(), "install".to_string(),
        version.to_string(), "--profile".to_string(), "minimal".to_string()];
    let mut i = 0;
    while i < components.len()
        invariant install_prefix(args@,rustup,version,components@,i as int),
        decreases components.len() - i,
    {
        let ghost before = args@;
        args.push("--component".to_string());
        args.push(components[i].as_str().to_string());
        assert forall|j:int| 0 <= j <= i implies #[trigger] installed(args@,components@,j) by {
            if j < i { assert(installed(before,components@,j)); }
        }
        assert(install_prefix(args@,rustup,version,components@,i+1));
        i += 1;
    }
    args
}

/// The producer and the reader use the same recipe to form the full argv.
pub(crate) fn build_args(cargo: String, manifest: &str) -> (args: Vec<String>)
    ensures args.len() == 6, args@[0]@ == cargo@, args@[1]@ == "build"@,
        args@[2]@ == "--release"@, args@[3]@ == "--locked"@,
        args@[4]@ == "--manifest-path"@, args@[5]@ == manifest@,
{
    vec![cargo, "build".to_string(), "--release".to_string(), "--locked".to_string(),
        "--manifest-path".to_string(), manifest.to_string()]
}

pub(crate) fn verification_args(tool: String, options: &[String]) -> (args: Vec<String>)
    ensures verification_call(args, tool, options),
{
    let mut args = vec![tool];
    let mut i = 0;
    while i < options.len()
        invariant i <= options.len(), args.len() == i + 1, args@[0]@ == tool@,
            forall|j:int| 0 <= j < i ==> args@[j + 1]@ == #[trigger] options@[j]@,
        decreases options.len() - i,
    {
        args.push(options[i].as_str().to_string());
        i += 1;
    }
    args
}

pub(crate) fn selector_args(rustup: &str, version: &str, tool: &str) -> (args: Vec<String>)
    ensures args.len() == 5, args@[0]@ == rustup@, args@[1]@ == "which"@,
        args@[2]@ == "--toolchain"@, args@[3]@ == version@, args@[4]@ == tool@,
{
    vec![rustup.to_string(), "which".to_string(), "--toolchain".to_string(),
        version.to_string(), tool.to_string()]
}

pub(crate) fn version_args(path: &str) -> (args: Vec<String>)
    ensures args.len() == 2, args@[0]@ == path@, args@[1]@ == "--version"@,
{
    vec![path.to_string(), "--version".to_string()]
}

/// Selection and version receipts both use this order.
pub fn compiler_names() -> (names: [&'static str; 2])
    ensures names[0]@ == "cargo"@, names[1]@ == "rustc"@,
        names[0] == "cargo", names[1] == "rustc",
{
    ["cargo", "rustc"]
}

/// Recovery counts once. Only an original produced in this run can
/// move the clock earlier, even if a retained unit ran much longer ago.
pub(crate) open spec fn next_start(previous:u64, reused:bool, start:Option<u64>)
    -> Result<u64,Seq<char>>
{
    if reused { Ok(previous) }
    else if start is None { Err("E_RELEASE_EXECUTION: missing original start"@) }
    else if start.unwrap() < previous { Ok(start.unwrap()) }
    else { Ok(previous) }
}

#[verifier::prophetic]
pub(crate) open spec fn clock_step<'a,O,J,R>(recovery:Option<(u64,&'a O)>,
    id:&'a str, start:Option<u64>, job:J, has:R, previous:u64, out:Result<u64,Seq<char>>) -> bool
    where J:Fn(&'a str)->&'a str, R:Fn(&'a O,&'a str)->bool,
{
    match recovery {
        None => out == next_start(previous,false,start),
        Some((_,origins)) => exists|name:&'a str,reused:bool|
            job.ensures((id,),name) && #[trigger] has.ensures((origins,name),reused)
                && out == next_start(previous,reused,start),
    }
}

pub(crate) fn original_start<'a,O,J,R>(recovery:Option<(u64,&'a O)>, id:&'a str,
    start:Option<u64>, job:&J, has:&R, previous:u64) -> (out:Result<u64,String>)
    where J:Fn(&'a str)->&'a str, R:Fn(&'a O,&'a str)->bool,
    requires recovery is Some ==> job.requires((id,)),
        forall|name:&'a str| recovery is Some && job.ensures((id,),name)
            ==> #[trigger] has.requires((recovery.unwrap().1,name)),
    ensures clock_step(recovery,id,start,*job,*has,previous,
        match out { Ok(n) => Ok(n), Err(e) => Err(e@) }),
{
    if let Some((_,origins)) = recovery {
        let name = job(id);
        let reused = has(origins,name);
        if reused { return Ok(previous); }
    }
    let Some(ns) = start else {
        return Err("E_RELEASE_EXECUTION: missing original start".to_string());
    };
    Ok(if ns < previous { ns } else { previous })
}

/// In map order, bind every copied result to its unit and the exact
/// original passed to the filesystem. The clock history is proof-only.
#[verifier::prophetic]
pub(crate) open spec fn retained_prefix<'a,O,T,V,J,R,C>(recovery:Option<(u64,&'a O)>,
    rows:Seq<(&'a str,&'a T,Option<u64>)>, job:J, has:R, seconds:u64, copy:C,
    times:Seq<u64>, files:Seq<(&'a str,V)>) -> bool
    where J:Fn(&'a str)->&'a str, R:Fn(&'a O,&'a str)->bool,
        C:Fn(&'a str,&'a T,u64)->Result<V,String>,
{
    files.len() <= rows.len() && times.len() == files.len()+1
    && times[0] == (if recovery is Some { recovery.unwrap().0 } else { u64::MAX })
    && forall|i:int| 0 <= i < files.len() ==> {
        let row = rows[i];
        (#[trigger] files[i]).0 == row.0
        && clock_step(recovery,row.0,row.2,job,has,times[i],Ok(times[i+1]))
        && copy.ensures((row.0,row.1,seconds),Ok(files[i].1))
    }
}

pub(crate) fn retain_originals<'a,O,T,V,J,R,C>(recovery:Option<(u64,&'a O)>,
    rows:&[(&'a str,&'a T,Option<u64>)], job:J, has:R, seconds:u64, copy:C)
    -> (out:Result<(u64,Vec<(&'a str,V)>),String>)
    where J:Fn(&'a str)->&'a str, R:Fn(&'a O,&'a str)->bool,
        C:Fn(&'a str,&'a T,u64)->Result<V,String>,
    requires
        forall|i:int| recovery is Some && 0 <= i < rows.len() ==> #[trigger] job.requires((rows@[i].0,)),
        forall|name:&'a str| recovery is Some ==> #[trigger] has.requires((recovery.unwrap().1,name)),
        forall|i:int| 0 <= i < rows.len() ==> #[trigger] copy.requires((rows@[i].0,rows@[i].1,seconds)),
    ensures match out {
        Ok((start,files)) => files.len() == rows.len() && exists|times:Seq<u64>|
            #[trigger] retained_prefix(recovery,rows@,job,has,seconds,copy,times,files@)
            && times.last() == start,
        Err(e) => exists|times:Seq<u64>,files:Seq<(&'a str,V)>|
            #[trigger] retained_prefix(recovery,rows@,job,has,seconds,copy,times,files)
            && files.len() < rows.len() && {
                let row = rows@[files.len() as int];
                clock_step(recovery,row.0,row.2,job,has,times.last(),Err(e@))
                || ((exists|n:u64| clock_step(recovery,row.0,row.2,job,has,times.last(),Ok(n)))
                    && copy.ensures((row.0,row.1,seconds),Err(e)))
            },
    },
{
    let mut start = match recovery { Some((n,_)) => n, None => u64::MAX };
    let ghost mut times = seq![start];
    let mut files:Vec<(&'a str,V)> = Vec::new();
    let mut i = 0;
    while i < rows.len()
        invariant i == files.len(), i <= rows.len(), times.last() == start,
            retained_prefix(recovery,rows@,job,has,seconds,copy,times,files@),
            forall|j:int| recovery is Some && 0 <= j < rows.len() ==> #[trigger] job.requires((rows@[j].0,)),
            forall|name:&'a str| recovery is Some ==> #[trigger] has.requires((recovery.unwrap().1,name)),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] copy.requires((rows@[j].0,rows@[j].1,seconds)),
        decreases rows.len()-i,
    {
        let (id,original,ns) = rows[i];
        let next = original_start(recovery,id,ns,&job,&has,start)?;
        let result = copy(id,original,seconds);
        assert(copy.ensures((id,original,seconds),result));
        let value = result?;
        let ghost prior = files@;
        files.push((id,value));
        proof {
            let extended = times.push(next);
            assert forall|j:int| 0 <= j < files.len() implies {
                let row = rows@[j];
                (#[trigger] files@[j]).0 == row.0
                && clock_step(recovery,row.0,row.2,job,has,extended[j],Ok(extended[j+1]))
                && copy.ensures((row.0,row.1,seconds),Ok(files@[j].1))
            } by {
                if j < i { assert(files@[j] == prior[j]); }
                else { assert(files@[j] == (id,value)); }
            }
            times = extended;
        }
        start = next;
        i += 1;
    }
    assert(exists|t:Seq<u64>| #[trigger] retained_prefix(recovery,rows@,job,has,seconds,copy,t,files@)
        && t.last() == start) by {
        assert(retained_prefix(recovery,rows@,job,has,seconds,copy,times,files@));
    }
    Ok((start,files))
}

pub enum UnitFailure {
    Child,
    Operation,
    Timestamp,
    UnitSpan,
    PlatformSpan,
}

pub struct UnitCompletion {
    pub failure: Option<UnitFailure>,
    pub platform_span: Option<u64>,
}

pub open spec fn first_failure(child_failed:bool, operation_failed:bool, finished:Option<u64>,
    started:u64, platform_started:Option<u64>, unit_seconds:u64, platform_seconds:u64)
    -> Option<UnitFailure>
{
    if child_failed { Some(UnitFailure::Child) }
    else if operation_failed { Some(UnitFailure::Operation) }
    else if finished is None { Some(UnitFailure::Timestamp) }
    else if finished.unwrap() < started
        || finished.unwrap() as int - started as int > unit_seconds as int * 1000000000
        { Some(UnitFailure::UnitSpan) }
    else if platform_started is Some && (finished.unwrap() < platform_started.unwrap()
        || finished.unwrap() as int - platform_started.unwrap() as int > platform_seconds as int * 1000000000)
        { Some(UnitFailure::PlatformSpan) }
    else { None }
}

pub fn unit_completion(
    child_failed: bool, operation_failed: bool, finished: Option<u64>,
    started: u64, platform_started: Option<u64>, unit_seconds: u64, platform_seconds: u64,
) -> (completion: UnitCompletion)
    ensures
        completion.platform_span == match (platform_started, finished) {
            (Some(p), Some(f)) if p <= f => Some((f - p) as u64),
            _ => None,
        },
        completion.failure == first_failure(child_failed,operation_failed,finished,started,
            platform_started,unit_seconds,platform_seconds),
{
    let platform_span = match (platform_started, finished) {
        (Some(p), Some(f)) => elapsed_ns(p, f),
        _ => None,
    };
    let failure = if child_failed {
        Some(UnitFailure::Child)
    } else if operation_failed {
        Some(UnitFailure::Operation)
    } else if let Some(finished) = finished {
        if !span_within_limit(elapsed_ns(started, finished), unit_seconds) {
            Some(UnitFailure::UnitSpan)
        } else if platform_started.is_some() && !span_within_limit(platform_span, platform_seconds) {
            Some(UnitFailure::PlatformSpan)
        } else {
            None
        }
    } else {
        Some(UnitFailure::Timestamp)
    };
    UnitCompletion { failure, platform_span }
}

/// Only successful commands supply bytes for decoding. Transport errors and
/// child diagnostics retain their original text.
pub fn command_text<F>(output: Result<Vec<u8>, String>, decode: F) -> (out: Result<String, String>)
    where F: FnOnce(Vec<u8>) -> Result<String, String>,
    requires output is Ok ==> decode.requires((output.unwrap(),)),
    ensures match output {
        Err(e) => out == Err(e),
        Ok(bytes) => decode.ensures((bytes,), out),
    },
{
    decode(output?)
}

pub(crate) fn required_binding<'a>(value: Option<&'a str>, name: &str) -> (out: Result<&'a str, String>)
    ensures match value {
        Some(text) if text@.len() > 0 => out == Ok(text),
        _ => out is Err && out.unwrap_err()@ == "E_RELEASE_EXECUTION: missing original "@ + name@ + " binding"@,
    },
{
    if let Some(text) = value {
        if !text.is_empty() { return Ok(text); }
    }
    let mut message = "E_RELEASE_EXECUTION: missing original ".to_string();
    message.push_str(name);
    message.push_str(" binding");
    Err(message)
}

pub(crate) fn execution_path(value: Option<&str>) -> (out: Result<String, String>)
    ensures match value {
        Some(text) => out is Ok && out.unwrap()@ == text@,
        None => out is Err && out.unwrap_err()@ == "E_RELEASE_EXECUTION: non UTF-8 execution path"@,
    },
{
    match value {
        Some(text) => Ok(text.to_string()),
        None => Err("E_RELEASE_EXECUTION: non UTF-8 execution path".to_string()),
    }
}

/// Loading failure does not open an execution scope.
pub(crate) fn loaded_scope<L, R>(loaded: Result<L, String>, run: R) -> (out: Result<i32, String>)
    where R: FnOnce(L) -> Result<i32, String>,
    requires loaded is Ok ==> run.requires((loaded.unwrap(),)),
    ensures match loaded {
        Err(e) => out == Err(e),
        Ok(recipe) => run.ensures((recipe,), out),
    },
{
    run(loaded?)
}

/// Beginning creates the state that owns completion. Context failure still
/// reaches completion on that state, but cannot start the selected units.
pub(crate) fn run_scope<S, L, C, U, F>(begun: Result<S, String>, context: C, units: U, finish: F)
    -> (out: Result<i32, String>)
    where C: FnOnce(S) -> (S, Result<L, String>),
        U: FnOnce(S, L) -> (S, Result<(), String>),
        F: FnOnce(S, Result<(), String>) -> i32,
    requires
        begun is Ok ==> context.requires((begun.unwrap(),)),
        forall|s:S, l:L| begun is Ok && #[trigger] context.ensures((begun.unwrap(),), (s, Ok(l)))
            ==> units.requires((s, l)),
        forall|s:S, e:String| begun is Ok && #[trigger] context.ensures((begun.unwrap(),), (s, Err(e)))
            ==> finish.requires((s, Err(e))),
        forall|s:S, l:L, next:S, result:Result<(),String>| begun is Ok
            && #[trigger] context.ensures((begun.unwrap(),), (s, Ok(l)))
            && #[trigger] units.ensures((s,l), (next,result)) ==> finish.requires((next,result)),
    ensures match begun {
        Err(e) => out == Err(e),
        Ok(start) => out matches Ok(code) && (
            (exists|s:S, e:String| #[trigger] context.ensures((start,), (s,Err(e)))
                && finish.ensures((s,Err(e)), code))
            || (exists|s:S, l:L, next:S, result:Result<(),String>|
                #[trigger] context.ensures((start,), (s,Ok(l)))
                && #[trigger] units.ensures((s,l), (next,result))
                && finish.ensures((next,result), code))),
    },
{
    let start = begun?;
    let (state, lineage) = context(start);
    assert(context.ensures((start,), (state,lineage)));
    match lineage {
        Err(e) => {
            let code = finish(state, Err(e));
            assert(finish.ensures((state,Err(e)), code));
            Ok(code)
        },
        Ok(lineage) => {
            let (next, outcome) = units(state, lineage);
            assert(units.ensures((state,lineage), (next,outcome)));
            let code = finish(next, outcome);
            assert(finish.ensures((next,outcome), code));
            Ok(code)
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
pub(crate) struct SecondaryFailure {
    pub(crate) phase: String,
    pub(crate) component: String,
    pub(crate) message: String,
}

pub(crate) struct SecondaryFailures {
    pub(crate) rows: Vec<SecondaryFailure>,
}

impl SecondaryFailures {
    pub(crate) fn new() -> (out: Self)
        ensures out.rows@ == Seq::<SecondaryFailure>::empty(),
    {
        Self { rows: Vec::new() }
    }

    pub(crate) fn append(&mut self, phase: String, component: String, message: String)
        ensures final(self).rows@ == old(self).rows@.push(SecondaryFailure { phase, component, message }),
    {
        self.rows.push(SecondaryFailure { phase, component, message });
    }

    pub(crate) fn take(&mut self) -> (out: Option<Vec<SecondaryFailure>>)
        ensures
            final(self).rows@.len() == 0,
            match out {
                None => old(self).rows@.len() == 0,
                Some(rows) => rows.len() > 0 && rows@ == old(self).rows@,
            },
    {
        if self.rows.len() == 0 {
            return None;
        }
        let mut rows = Vec::new();
        std::mem::swap(&mut rows, &mut self.rows);
        Some(rows)
    }
}

/// A failed parent creation or exclusive open prevents writing the file.
pub(crate) fn persist_file<P, F, D, O, W>(path: P, parent: Option<P>, create: D, open: O, write: W)
    -> (out: Result<(), String>)
    where D: FnOnce(P) -> Result<(),String>, O: FnOnce(P) -> Result<F,String>,
        W: FnOnce(F) -> Result<(),String>,
    requires parent is Some ==> create.requires((parent.unwrap(),)),
        (parent is None || create.ensures((parent.unwrap(),),Ok(()))) ==> open.requires((path,)),
        forall|file:F| (parent is None || create.ensures((parent.unwrap(),),Ok(())))
            && open.ensures((path,),Ok(file)) ==> #[trigger] write.requires((file,)),
    ensures (parent is Some && (out matches Err(e) && create.ensures((parent.unwrap(),),Err(e))))
        || ((parent is None || create.ensures((parent.unwrap(),),Ok(()))) && (
            (out matches Err(e) && open.ensures((path,),Err(e))) ||
            exists|file:F| #[trigger] open.ensures((path,),Ok(file)) && write.ensures((file,),out))),
{
    if let Some(directory) = parent {
        let made = create(directory);
        assert(create.ensures((directory,),made));
        made?;
    }
    let opened = open(path);
    assert(open.ensures((path,),opened));
    write(opened?)
}

/// An observation error takes precedence over conversion to the receipt width.
pub(crate) fn receipt_timestamp(observed: Result<u128, String>) -> (out: Result<u64, String>)
    ensures match observed {
        Err(e) => out == Err(e),
        Ok(ns) if ns <= u64::MAX as u128 => out == Ok(ns as u64),
        Ok(_) => out matches Err(e)
            && e@ == "E_RELEASE_EXECUTION: out of range integral type conversion attempted"@,
    },
{
    let ns = observed?;
    if ns > u64::MAX as u128 {
        return Err("E_RELEASE_EXECUTION: out of range integral type conversion attempted".to_string());
    }
    Ok(ns as u64)
}

/// A missing endpoint omits the field. A backwards pair emits an explicit
/// null. An earlier operation error never suppresses an observed span.
pub(crate) fn receipt_completion(child:bool, operation:bool, finished:Option<u64>,
    started:u64, platform:Option<u64>, unit_seconds:u64, platform_seconds:u64)
    -> (out:(Option<UnitFailure>,Option<Option<u64>>))
    ensures out.0 == first_failure(child,operation,finished,started,platform,unit_seconds,platform_seconds),
        out.1 == match (platform,finished) {
            (Some(p),Some(f)) => Some(if p <= f { Some((f-p) as u64) } else { None }),
            _ => None,
        },
{
    let result = unit_completion(child,operation,finished,started,platform,unit_seconds,platform_seconds);
    let field = if finished.is_some() && platform.is_some() { Some(result.platform_span) } else { None };
    (result.failure,field)
}

/// A scope may complete successfully with no failing child.
pub fn unit_exit(child: Option<i32>, failed: bool, receipt_written: bool) -> (code: i32)
    requires child is Some ==> -127 <= child.unwrap() <= 255,
    ensures code == match child {
        Some(n) if n > 0 => n,
        Some(n) if n < 0 => (128 - n) as i32,
        _ => if failed || !receipt_written { 2i32 } else { 0i32 },
    },
{
    result_exit(Some(child.unwrap_or(0)), failed || !receipt_written)
}
}
#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, no_symlink_parents};
#[cfg(not(verus_keep_ghost))]
use crate::{
    evidence, frontend, process,
    receipt::{self, Kind, Lineage, Verified},
    recipe::{self, Loaded, Scope, Unit},
    staging::Staging,
    transport, verified_recipe as policy,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs::{self, OpenOptions},
    io::Write,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

#[cfg(not(verus_keep_ghost))]
pub type Environment = BTreeMap<OsString, OsString>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary dc3cefc21ab89bcc0ec53c014ddf95f1cb84ae6b2c1ebcc2cdba8f4deac4cedf Format the native release execution error.
fn error(message: impl std::fmt::Display) -> String {
    format!("E_RELEASE_EXECUTION: {message}")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ff2bba5d16c35c3633b550e488b470e2dca576621831667e3853f621f856c005 Supply the clock observation and native diagnostic to receipt_timestamp.
fn timestamp() -> Result<u64, String> {
    let observed = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .map_err(error);
    receipt_timestamp(observed)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary beeb03dc8f797b3269aa16c3220298bf302e2f85db4d2f31fc55435eda123bfd Convert OS environment and path values to receipt text.
fn env<'a>(environment: &'a Environment, name: &str) -> Result<&'a str, String> {
    let value = environment
        .get(std::ffi::OsStr::new(name))
        .and_then(|s| s.to_str());
    required_binding(value, name)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 971d12c06fffb0ccfefb0ed135d64764d5a0fb11758d01b28ef96157b7933f29 Convert OS environment and path values to receipt text.
fn path_text(path: &Path) -> Result<String, String> {
    execution_path(path.to_str())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 42bebc9dd371ee64bd130de9197974d820e692781fc44536f916dbbc96634c2f Serialize the unit report to the filesystem.
fn write_json(path: &Path, value: &Value) -> Result<(), String> {
    persist_file(
        path,
        path.parent(),
        |parent| fs::create_dir_all(parent).map_err(error),
        |path| {
            OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)
                .map_err(error)
        },
        |mut file| {
            serde_json::to_writer_pretty(&mut file, value).map_err(error)?;
            file.write_all(b"\n")
                .and_then(|()| file.flush())
                .map_err(error)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dc4571df78466b470dbc7c08fd11d7a02c9e6111ca048a69eccd497c7b70ac2a Observe executable metadata and original bytes from disk.
fn executable(path: &Path) -> Result<Value, String> {
    let metadata = fs::metadata(path).map_err(error)?;
    let mode = metadata.permissions().mode() & 0o7777;
    if !path.is_absolute()
        || !policy::executable_file(metadata.is_file(), mode)
        || metadata.len() == 0
    {
        return Err(error("not a regular executable"));
    }
    let (sha256, size) = file_identity(path)?;
    Ok(json!({"path":path_text(path)?,"sha256":sha256,"size":size,"mode":mode}))
}

#[cfg(not(verus_keep_ghost))]
struct Execution<'a> {
    root: PathBuf,
    output: PathBuf,
    loaded: &'a Loaded,
    scope: Scope<'a>,
    tools: BTreeMap<String, PathBuf>,
    environment: Environment,
    report: Value,
    secondary_failures: SecondaryFailures,
    recovery: Option<recipe::preview::Recovery>,
    phase: String,
    child_failure: Option<(String, i32, String)>,
    started: Instant,
}

#[cfg(not(verus_keep_ghost))]
impl Journal<Value> for Execution<'_> {
    // verus-boundary 6944ee1297b60d4b475c69b80fa3744fdbffdbef597a58dd110e70a5b597f2b8 Format the child diagnostic, retain native evidence and project its receipt fields.
    fn failure(
        &mut self,
        phase: &str,
        operation: Option<&str>,
        code: i32,
        argv: &[String],
        stdout: &[u8],
        stderr: &[u8],
        mut record: Value,
    ) -> (String, Value) {
        let message = error(format!("original {phase} process exited {code}: {argv:?}"));
        let directories = operation
            .and_then(|op| self.loaded.recipe.failure_evidence.get(op))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let retained =
            evidence::retain(&self.root, &self.output, phase, directories, stdout, stderr);
        if let Some(value) = retained.nested {
            record["failure_evidence"] = value;
        }
        if let Some(value) = retained.registered {
            record["registered_failure_evidence"] = value;
        }
        for failure in retained.failures {
            self.secondary("failure evidence", failure);
        }
        (message, record)
    }

    // verus-boundary 7271750265cd49f591ec45be03c2e62eb9393677cde8fbd11c583ccf27667b4b Append the native process JSON to the unit receipt.
    fn record(&mut self, record: Value) {
        self.report["processes"]
            .as_array_mut()
            .expect("producer-owned processes")
            .push(record);
    }

    // verus-boundary 6615a4722d0a4182b7ac19dad00c32eda8a11f7a6a02e9f1994eba9e745d8a95 Write each secondary failure to the JSON report and diagnostic stream.
    fn errors(&mut self, component: &str, failures: &[String]) {
        for failure in failures {
            self.secondary(component, failure);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl SourceRead for Execution<'_> {
    // verus-boundary f69e45302a3a209f483f1b806ec71e07a6f9937872d0e4aa945fe63e5f498b76 Observe raw Git status bytes through the unit runner.
    fn status(&mut self, phase: &str, args: &[&'static str]) -> Result<Vec<u8>, String> {
        self.git(phase, args)
    }

    // verus-boundary fa19078e4d656a8ca023e2af8e234324cef0680be02119d69f740dbb1a79c081 Decode the Git output as UTF-8 and trim the identity from the process owner.
    fn identity(&mut self, phase: &str, args: &[&'static str]) -> Result<String, String> {
        String::from_utf8(self.git(phase, args)?)
            .map(|s| s.trim().to_owned())
            .map_err(error)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Execution<'a> {
    // verus-boundary 02e46d7dd3b167e623c54b3940f74862a5ec4f8a2ba694fb9b986e93e896390a Open the native output and receipt files and resolve the selected tools.
    fn begin(
        root: &Path,
        output: &Path,
        loaded: &'a Loaded,
        scope: Scope<'a>,
        mut environment: Environment,
    ) -> Result<Self, String> {
        let started = Instant::now();
        let root = fs::canonicalize(root).map_err(error)?;
        let output = if output.is_absolute() {
            output.to_owned()
        } else {
            std::env::current_dir().map_err(error)?.join(output)
        };
        match fs::symlink_metadata(&output) {
            Ok(_) => return Err(error("release output already exists")),
            Err(failure) if failure.kind() == std::io::ErrorKind::NotFound => {}
            Err(failure) => return Err(error(failure)),
        }
        let tools = loaded.tools(&root, scope)?;
        let (unit, requires_rust) = match scope {
            Scope::Collect => (
                serde_json::to_value(&loaded.recipe.collector).map_err(error)?,
                false,
            ),
            Scope::Unit(id) => {
                let unit = loaded.unit(id)?;
                (unit.value(), policy::requires_rust(&unit.invocation()))
            }
        };
        if requires_rust {
            environment.insert(
                "RUSTUP_TOOLCHAIN".into(),
                loaded.recipe.rust_toolchain.clone().into(),
            );
            environment.insert("CARGO_PROFILE_RELEASE_STRIP".into(), "symbols".into());
            if let Some(incremental) = loaded.recipe.rust_incremental {
                environment.insert(
                    "CARGO_INCREMENTAL".into(),
                    if incremental { "1" } else { "0" }.into(),
                );
            }
        }
        let observations: BTreeMap<_, _> = [
            "PATH",
            "RUSTUP_TOOLCHAIN",
            "CARGO_INCREMENTAL",
            "CARGO_PROFILE_RELEASE_STRIP",
            "SDKROOT",
            "MACOSX_DEPLOYMENT_TARGET",
            "CARGO_TARGET_DIR",
            "RUSTFLAGS",
        ]
        .into_iter()
        .map(|name| {
            (
                name,
                environment
                    .get(std::ffi::OsStr::new(name))
                    .map(|v| v.to_string_lossy().into_owned()),
            )
        })
        .collect();
        let mut report = json!({"schema":"chrono-release-unit/v1","unit":unit,"status":"failed","started_ns":timestamp()?,"finished_ns":null,"context":null,"lineage":null,"environment":observations,"processes":[],"failure":null,"selected":{},"assets":{}});
        let contracts = match scope {
            Scope::Collect => json!(loaded.contracts),
            Scope::Unit(id) => loaded
                .contracts
                .get(id)
                .map(|contract| json!({id:contract}))
                .unwrap_or_else(|| json!({})),
        };
        for (id, contract) in contracts
            .as_object()
            .ok_or_else(|| error("invalid dependency contracts"))?
        {
            for finding in contract["findings"]
                .as_array()
                .ok_or_else(|| error("invalid consumer findings"))?
            {
                eprintln!(
                    "{}: {id} selects release assets without a consumer explanation",
                    finding
                        .as_str()
                        .unwrap_or("W_RELEASE_CONSUMPTION_UNVERIFIED")
                );
            }
        }
        report["dependency_contracts"] = contracts;
        if let Scope::Unit(id) = scope {
            if let Some(operation) = loaded.unit(id)?.operation() {
                report["action_tool"] = json!(loaded.actions[operation].tool);
            }
        }
        Ok(Self {
            root,
            output,
            loaded,
            scope,
            tools,
            environment,
            report,
            secondary_failures: SecondaryFailures::new(),
            recovery: None,
            phase: "source-identity".into(),
            child_failure: None,
            started,
        })
    }

    // verus-boundary e66279ddd2a6c217e3da935df9f9ee62f3f2cc2dc9aded1fa64de6a236c7343a Append auxiliary error details to the native receipt.
    fn secondary(&mut self, component: &str, message: impl std::fmt::Display) {
        let message = message.to_string();
        self.secondary_failures
            .append(self.phase.clone(), component.to_owned(), message.clone());
        let _ = writeln!(
            std::io::stderr(),
            "release unit {component} failed: {message}"
        );
    }

    // verus-boundary ba95c2c2717592e8fd967919c07052fab2350b8a44ed6bce28c408d8ebb24fa5 Supply clock, OS environment, path codecs, process observation and receipt to launch and complete_command.
    fn run(
        &mut self,
        phase: &str,
        argv: Vec<String>,
        operation: Option<&str>,
    ) -> Result<Vec<u8>, String> {
        self.phase = phase.into();
        let limits = &self.loaded.recipe.limits;
        let elapsed = self.started.elapsed();
        let captured = launch(
            &argv,
            phase,
            limits.unit_seconds,
            limits.platform_seconds,
            elapsed.as_secs(),
            elapsed.subsec_nanos(),
            || {
                let mut vars = BTreeMap::new();
                for (key, value) in &self.environment {
                    if let Some((key, value)) =
                        child_entry(key.to_str(), value.to_str(), crate::observed::DESCRIPTORS)?
                    {
                        vars.insert(key.to_owned(), value.to_owned());
                    }
                }
                Ok(vars)
            },
            |name| {
                package_path(
                    name,
                    |tool| self.tools.get(tool).map(|p| p.parent().map(Path::to_owned)),
                    |key| {
                        self.environment
                            .get(std::ffi::OsStr::new(key))
                            .into_iter()
                            .flat_map(std::env::split_paths)
                            .collect()
                    },
                )?
                .map(|paths| {
                    std::env::join_paths(paths)
                        .map(|path| path.to_string_lossy().into_owned())
                        .map_err(error)
                })
                .transpose()
            },
            |program, args, budget, mut env, path| {
                if let Some(path) = path {
                    env.insert("PATH".into(), path);
                }
                let command = crate::observed::CommandSpec {
                    program: program.clone(),
                    args: args.to_vec(),
                    env,
                    timeout_seconds: budget.ceiling,
                    output_limit_bytes: crate::observed::MAX_OUTPUT_BYTES,
                };
                let index = self.report["processes"]
                    .as_array()
                    .expect("producer-owned processes")
                    .len();
                process::execute(
                    &self.root,
                    &command,
                    &self.output,
                    index,
                    Duration::new(budget.seconds, budget.nanos),
                    std::io::stdout(),
                    std::io::stderr(),
                )
            },
        )?;
        let record = captured.receipt(phase, operation);
        let mut child = self.child_failure.take();
        let result = complete_command(self, &mut child, phase, operation, &argv, captured, record);
        self.child_failure = child;
        result
    }

    // verus-boundary 2aacf5d42a4b9667389c5b336f9dc01534249dad83522737b46f57b16864bac1 Run the configured process and retain the actual command, streams and exit.
    fn git(&mut self, phase: &str, args: &[&str]) -> Result<Vec<u8>, String> {
        let argv = std::iter::once(path_text(&self.tools["git"])?)
            .chain(args.iter().map(|s| (*s).to_owned()))
            .collect();
        self.run(phase, argv, None)
    }

    // verus-boundary 7126d77a5ff837806a8576118e10ce120f752e1ff51cde6fe35c0292ece7bffa Run the configured process and retain the actual command, streams and exit.
    fn text_run(&mut self, phase: &str, argv: Vec<String>) -> Result<String, String> {
        command_text(self.run(phase, argv, None), |bytes| {
            String::from_utf8(bytes)
                .map(|s| s.trim().to_owned())
                .map_err(error)
        })
    }

    // verus-boundary 17952c165909eddc9924e54345052594771e3e53f9e4168310d779fb903574cc Obtain the actual Git, host, compiler and workflow observations for the receipt.
    fn context(&mut self) -> Result<Lineage, String> {
        let source = String::from_utf8(self.git("source-identity", &["rev-parse", "HEAD"])?)
            .map_err(error)?
            .trim()
            .to_owned();
        let tree = String::from_utf8(self.git("source-tree", &["rev-parse", "HEAD^{tree}"])?)
            .map_err(error)?
            .trim()
            .to_owned();
        if !crate::verified_recipe::delivery::valid_release_oid(source.as_bytes())
            || !crate::verified_recipe::delivery::valid_release_oid(tree.as_bytes())
        {
            return Err(error("invalid source identity"));
        }
        if !self
            .git(
                "source-clean",
                &["status", "--porcelain", "--untracked-files=normal"],
            )?
            .is_empty()
        {
            return Err(error("release source must be a fixed clean candidate"));
        }
        let mut inputs = BTreeMap::new();
        for name in [
            recipe::CONFIG,
            &self.loaded.recipe.projects,
            &self.loaded.recipe.consumer_staging.release_plan,
            &self.loaded.recipe.consumer_staging.host_config,
        ] {
            inputs.insert(
                name,
                file_identity(&no_symlink_parents(&self.root, name)?)?.0,
            );
        }
        let tools: BTreeMap<_, _> = self
            .tools
            .iter()
            .map(|(name, path)| Ok((name, executable(path)?)))
            .collect::<Result<_, String>>()?;
        let mut producer = executable(&std::env::current_exe().map_err(error)?)?;
        producer
            .as_object_mut()
            .expect("executable identity")
            .remove("path");
        let system = match std::env::consts::OS {
            "macos" => "Darwin",
            "linux" => "Linux",
            other => other,
        };
        self.report["execution_tools"] = json!(tools);
        self.report["context"] = json!({"source_commit":source,"source_tree":tree,"system":system,"machine":std::env::consts::ARCH,"recipe":inputs,"producer":producer,"rust_toolchain":self.loaded.recipe.rust_toolchain,"rust_components":self.loaded.recipe.rust_components});
        self.report["context"]["release_identity"] = serde_json::to_value(
            crate::identity::resolve(&self.loaded.plan.version, &source, &tree, &self.environment)?,
        )
        .map_err(error)?;
        let local = self
            .environment
            .get(std::ffi::OsStr::new("CHRONO_RELEASE_LOCAL"))
            .is_some_and(|s| s == "1");
        let lineage = Lineage {
            kind: if local { Kind::Local } else { Kind::Github },
            run_id: env(&self.environment, "CHRONO_RELEASE_RUN")?.into(),
            attempt: env(&self.environment, "CHRONO_RELEASE_ATTEMPT")?.into(),
            job: env(&self.environment, "CHRONO_RELEASE_JOB")?.into(),
        };
        lineage.validate()?;
        let raw = env(&self.environment, "CHRONO_RELEASE_DEPENDENCIES")?
            .as_bytes()
            .to_vec();
        self.recovery = recipe::preview::Recovery::from_needs(
            &self.root,
            self.loaded,
            &lineage,
            &raw,
            &self.report["context"],
        )?;
        let selected = if let Some(recovery) = &self.recovery {
            let retained = recovery
                .origins
                .iter()
                .map(|(job, origin)| (job.clone(), origin.selection.clone()))
                .collect();
            let selected =
                receipt::select_retained(self.loaded, self.scope, &lineage, &raw, &retained)?;
            self.report["retained_selections"] = json!(retained);
            self.report["retained_origins"] = json!(recovery.origins);
            selected
        } else {
            receipt::select(self.loaded, self.scope, &lineage, &raw)?
        };
        fs::create_dir_all(&self.output).map_err(error)?;
        let path = self.output.join("dependency-context.json");
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(error)?;
        file.write_all(&raw)
            .and_then(|()| file.flush())
            .map_err(error)?;
        self.report["dependency_input"] = json!({"path":"dependency-context.json","size":raw.len(),"sha256":crate::files::sha256(&raw),"source":if local {"local-outcomes"} else {"native-needs"}});
        self.report["lineage"] = json!(lineage);
        self.report["selected"] = json!(selected.units);
        self.report["frontend_selection"] = json!(selected.frontend);
        if let Some(selected) = &selected.frontend {
            self.phase = "frontend-source".into();
            let declared = frontend::declaration(self.loaded, selected)?;
            let directory = no_symlink_parents(&self.root, &declared.directory)?;
            let source = crate::bootstrap::SourceObservation {
                commit: Some(source),
                tree: Some(tree),
                dirty: Some(false),
                error: None,
            };
            frontend::validate(
                &self.root,
                &directory,
                declared,
                &crate::bootstrap::native_platform(self.loaded.recipe.limits.unit_seconds)?,
                &source,
                selected,
                Some(&std::env::current_exe().map_err(error)?),
                self.loaded.recipe.limits.unit_seconds,
            )?;
            let files = frontend::retain_metadata(
                &directory,
                &self.output.join("frontend"),
                self.loaded.recipe.limits.unit_seconds,
            )?;
            let mut reference = files["frontend.json"].clone();
            reference["path"] = json!("frontend/frontend.json");
            self.report["frontend_input"] = reference;
        }
        Ok(lineage)
    }

    // verus-boundary ea27a51fd436d3d45d9bf147c3909a820ac8833ec3ea8cb60bf5b4b787ba09f8 Resolve native executable paths and capture the shared install, selector and version invocations for compiler_version.
    fn toolchain(&mut self) -> Result<(), String> {
        let cfg = &self.loaded.recipe;
        let rustup = path_text(&self.tools["rustup"])?;
        let argv = install_args(&rustup, &cfg.rust_toolchain, &cfg.rust_components);
        self.run("toolchain-install", argv, None)?;
        let mut active = BTreeMap::new();
        for name in compiler_names() {
            let path = self.text_run(
                "compiler-executable",
                selector_args(&rustup, &self.loaded.recipe.rust_toolchain, name),
            )?;
            let path = PathBuf::from(path);
            active.insert(name, executable(&path)?);
            self.tools.insert(name.into(), path);
        }
        let rustc = &self.tools["rustc"];
        self.environment
            .insert("RUSTC".into(), rustc.as_os_str().into());
        self.report["environment"]["RUSTC"] = json!(rustc);
        let tools = self.report["execution_tools"]
            .as_object_mut()
            .expect("prepared release executable identities");
        for (name, identity) in &active {
            tools.insert((*name).into(), identity.clone());
        }
        let mut versions = BTreeMap::new();
        for name in compiler_names() {
            versions.insert(
                name,
                self.text_run(
                    "compiler-version",
                    version_args(&path_text(&self.tools[name])?),
                )?,
            );
        }
        if !compiler_version(
            versions["rustc"].as_bytes(),
            self.loaded.recipe.rust_toolchain.as_bytes(),
        ) {
            return Err(error("unexpected compiler"));
        }
        self.report["toolchain"] = json!({"versions":versions,"tools":self.report["execution_tools"],"active_compilers":active});
        Ok(())
    }

    // verus-boundary b3543f55c99be1370f831db0f667415101fe8c27666d5c1e275285f611c29c30 Supply the observed Git reads and the two pinned JSON values to fixed_source.
    fn final_source(&mut self) -> Result<(), String> {
        let observed = read_source(self);
        let context = &self.report["context"];
        fixed_source(
            observed,
            context["source_commit"].as_str(),
            context["source_tree"].as_str(),
        )
    }

    // verus-boundary 8a441ac15f41a1152cb811282230fe959b68b0b3e474c7a013d7838f6a0833fe Read the clock, serialize receipt_completion fields, format diagnostics and publish the receipt for unit_exit.
    fn finish(mut self, outcome: Result<(), String>) -> i32 {
        let operation_failure = outcome.err();
        let child_failure = self.child_failure.take();
        if let Some((_, _, original)) = &child_failure {
            if let Some(extra) = operation_failure
                .as_ref()
                .filter(|extra| *extra != original)
            {
                self.secondary("post-child operation", extra);
            }
        }
        let timestamp = timestamp();
        if let Err(diagnostic) = &timestamp {
            self.secondary("finish timestamp", diagnostic);
        }
        let finished = timestamp.as_ref().ok().copied();
        let started = self.report["started_ns"].as_u64().expect("producer start");
        let platform_started = self.report["platform_started_ns"].as_u64();
        let limits = &self.loaded.recipe.limits;
        let (cause, platform_span) = receipt_completion(
            child_failure.is_some(),
            operation_failure.is_some(),
            finished,
            started,
            platform_started,
            limits.unit_seconds,
            limits.platform_seconds,
        );
        if let Some(span) = platform_span {
            self.report["platform_span_ns"] = json!(span);
        }
        let child = child_failure.as_ref().map(|(_, code, _)| *code);
        let failure = match cause {
            Some(UnitFailure::Child) => {
                let (phase, _, message) = child_failure.expect("observed failing child");
                self.phase = phase;
                Some(message)
            }
            Some(UnitFailure::Operation) => operation_failure,
            Some(UnitFailure::Timestamp) => timestamp.err(),
            Some(UnitFailure::UnitSpan) => {
                self.phase = "unit-span".into();
                Some(error("registered release unit span exceeded"))
            }
            Some(UnitFailure::PlatformSpan) => {
                self.phase = "platform-span".into();
                Some(error("registered release platform span exceeded"))
            }
            None => None,
        };
        self.report["finished_ns"] = json!(finished);
        self.report["status"] = json!(if failure.is_some() {
            "failed"
        } else {
            "passed"
        });
        if let Some(message) = &failure {
            self.report["failure"] =
                json!({"phase":self.phase,"message":message,"exit_code":child});
            let _ = writeln!(std::io::stderr(), "{message}");
        }
        if let Some(records) = self.secondary_failures.take() {
            self.report["secondary_failures"] = json!(records);
        }
        let retained = write_json(&self.output.join("receipt.json"), &self.report);
        if let Err(failure) = &retained {
            self.secondary("receipt publication", failure);
            let _ = writeln!(
                std::io::stderr(),
                "cannot retain release unit evidence: {failure}"
            );
        }
        unit_exit(child, failure.is_some(), retained.is_ok())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5854c2408e1ece22ea290357811f223837d7166f598805fc74e8267419137f4b Project receipt fields into the ordered declaration map and supply metadata, source validation and exclusive file copies.
fn retain_original(
    output: &Path,
    id: &str,
    verified: &Verified,
    timeout_seconds: u64,
) -> Result<Value, String> {
    let target = output.join("originals").join(id);
    fs::create_dir_all(&target).map_err(error)?;
    let source = no_symlink_parents(&verified.directory, "receipt.json")?;
    let mut declarations = BTreeMap::from([(
        "receipt.json".to_owned(),
        json!({"path":"receipt.json","sha256":verified.sha256,"size":fs::metadata(&source).map_err(error)?.len()}),
    )]);
    let dependency = &verified.receipt["dependency_input"];
    let (input, streams) = original_files(
        (dependency["path"].as_str(), dependency),
        verified.receipt["processes"].as_array().map(Vec::as_slice),
        |process, stream| {
            let record = &process[stream];
            (record["path"].as_str(), record)
        },
    )?;
    for (name, record) in std::iter::once(input).chain(streams.into_iter().flatten()) {
        declarations.insert(name.to_owned(), record.clone());
    }
    let metadata = original_frontend(
        verified.receipt["frontend_input"].is_object(),
        timeout_seconds,
        |seconds| frontend::metadata_files(&verified.directory.join("frontend"), seconds),
    )?;
    for (name, mut declaration) in metadata.into_iter().flatten() {
        frontend_entry(&name, |key| {
            declaration["path"] = json!(key);
            declarations.insert(key, declaration).is_none()
        })?;
    }
    let files: Vec<_> = declarations.iter().collect();
    recipe::check_rows(&files, |_, &(name, declaration)| {
        copy_original(
            name,
            declaration,
            declaration["sha256"].as_str(),
            declaration["size"].as_u64(),
            |name, record| {
                let source = receipt::original(&verified.directory, record)?;
                let destination = crate::files::prepare_publication(&target, name)?;
                let mut input = fs::File::open(source).map_err(error)?;
                let mut output = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(destination)
                    .map_err(error)?;
                let copied = crate::files::copy_hashed(&mut input, &mut output)?;
                output.flush().map_err(error)?;
                Ok(copied)
            },
        )
    })?;
    Ok(json!(declarations))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 82bf873b502e96c1ce2f4687cb9069eddd22b8b2acdf3d9d5cae2a586134ace6 Supply the platform, JSON fields, ordered map keys, directory entries and measured identities and serialize the verified observations.
fn package_identity(output: &Path, loaded: &Loaded, report: &Value) -> Result<Value, String> {
    let release = recipe::read_json(output, "release.json")?;
    let context = &report["context"];
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let platforms = release["platforms"].as_object();
    let members = &release["platforms"][&platform];
    let keys = members
        .as_object()
        .map(|map| map.keys().map(String::as_str).collect::<Vec<_>>());
    let planned = loaded
        .plan
        .assets
        .keys()
        .map(String::as_str)
        .collect::<Vec<_>>();
    let assets = package_members(
        release["schema"].as_str(),
        [
            &release["version"],
            &release["source_commit"],
            &release["source_tree"],
        ],
        [
            &context["release_identity"]["version"],
            &context["source_commit"],
            &context["source_tree"],
        ],
        platforms.map_or(0, |p| p.len()),
        platforms.is_some_and(|p| p.contains_key(&platform)),
        keys.as_deref(),
        &planned,
    )?;
    let actual = fs::read_dir(output)
        .map_err(error)?
        .map(|entry| {
            entry.map_err(error).and_then(|entry| {
                entry
                    .file_name()
                    .into_string()
                    .map_err(|_| error("non UTF-8 package member"))
            })
        })
        .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
    let ((digest, _), rows) = assembled_package(
        assets,
        &platform,
        &actual,
        actual.len(),
        |asset| {
            let record = &members[asset];
            packed_asset(
                asset,
                &platform,
                (
                    record["file"].as_str(),
                    record["sha256"].as_str(),
                    record["size"].as_u64(),
                ),
                |name| transport::observe(output, name),
                |key| {
                    transport::ExecutableIdentity::from_receipt(&report["assets"][key]["identity"])
                },
            )
        },
        |name| file_identity(&output.join(name)),
    )?;
    let observations: BTreeMap<_, _> = rows
        .into_iter()
        .map(|(key, (name, identity))| (key, identity.receipt(&name)))
        .collect();
    Ok(json!({"release_sha256":digest,"assets":observations}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96534dcf2d251b9db8a2dcc2977c4ef4c6f0cf8fa59f8667788310097ac4ea60 Resolve the unit scope, run the original build path and pass the selected recipe to run_selected.
fn units(execution: &mut Execution<'_>, lineage: &Lineage) -> Result<(), String> {
    let loaded = execution.loaded;
    if let Scope::Unit(id) = execution.scope {
        let unit = loaded.unit(id)?;
        if policy::requires_rust(&unit.invocation()) {
            execution.toolchain()?;
        }
        if let Unit::Build {
            manifest, asset, ..
        } = unit
        {
            execution.run(
                "build",
                build_args(path_text(&execution.tools["cargo"])?, manifest),
                None,
            )?;
            let source = &loaded.plan.assets[asset];
            let packed = transport::pack(
                &execution.root,
                source,
                &execution.output.join("executable.tar"),
            )?;
            execution.report["assets"] = json!({asset:packed.executable.receipt(source)});
            execution.report["transport"] = packed.archive.receipt();
            return execution.final_source();
        }
    }
    let selected: BTreeMap<String, receipt::Selection> =
        serde_json::from_value(execution.report["selected"].clone()).map_err(error)?;
    let (op, rust) = match execution.scope {
        Scope::Collect => (None, false),
        Scope::Unit(id) => {
            let unit = loaded.unit(id)?;
            let operation = unit
                .operation()
                .ok_or_else(|| error("expected verification unit"))?;
            (Some(operation), policy::requires_rust(&unit.invocation()))
        }
    };
    let mut pipeline = Selected {
        execution,
        lineage,
        selected,
        originals: BTreeMap::new(),
    };
    run_selected(&mut pipeline, &loaded.recipe.units, op, rust)
}
#[cfg(not(verus_keep_ghost))]
struct Output<'a> {
    package: PathBuf,
    output: &'a Path,
    report: &'a mut Value,
}

#[cfg(not(verus_keep_ghost))]
impl PackageOutput<Value> for Output<'_> {
    // verus-boundary afecc63516a0f6ab285ef020da9b9090106210f4c1ca0ca079ae2004156dcb29 Supply checked paths, destination metadata and the native rename for move_member.
    fn transfer(&mut self, name: &str) -> Result<(), String> {
        move_member(
            name,
            |key| no_symlink_parents(self.output, key),
            |path| fs::symlink_metadata(path).is_ok(),
            |key, target| {
                fs::rename(no_symlink_parents(&self.package, key)?, target).map_err(error)
            },
        )
    }

    // verus-boundary 926e5b50775aceb33b23459180d48e2c1cdd35b0b8aed71275416973b7096fce Remove the emptied staging directory and report the filesystem error.
    fn remove(&mut self) -> Result<(), String> {
        fs::remove_dir(&self.package).map_err(error)
    }

    // verus-boundary 456d7f8c3ff0ef861a46640cc80ef1ae2dc8933e585944978c5db22432e08248 Serialize the exact identity into the execution report.
    fn record(&mut self, identity: Value) {
        self.report["package"] = identity;
    }
}

#[cfg(not(verus_keep_ghost))]
struct Selected<'a, 'b> {
    execution: &'a mut Execution<'b>,
    lineage: &'a Lineage,
    selected: BTreeMap<String, receipt::Selection>,
    originals: BTreeMap<String, Verified>,
}
#[cfg(not(verus_keep_ghost))]
type Input = SelectedInput<Verified, Value>;
#[cfg(not(verus_keep_ghost))]
impl Pipeline<Value, Input, Staging> for Selected<'_, '_> {
    // verus-boundary 0551b6f7bd3b7f1f0d38172141a61ae279ef5800135c3462c4d7b060c2e348d5 Look up a unit in the decoded original dependency selection.
    fn contains(&self, id: &str) -> bool {
        self.selected.contains_key(id)
    }

    // verus-boundary 0a839cb382e8877693f2249577cd252e9644ef6dac312e0259f98673ceaef8c2 Project this job's observed tools through the same compiler fingerprint as imported receipts.
    fn fingerprint(&self) -> Option<Value> {
        Verified {
            directory: self.execution.output.clone(),
            receipt: self.execution.report.clone(),
            sha256: String::new(),
        }
        .compiler_fingerprint()
    }

    // verus-boundary 178eef477919009fde85fcd686cfe73eb4c81e071f3cc842113ea1bc0cc4e51d Project the selected and retained maps, receipt readers and JSON fingerprint for selected_source and read_selected.
    fn read(&mut self, unit: &Unit) -> Result<(Input, Option<Value>), String> {
        let execution = &mut *self.execution;
        let source = selected_source(
            unit,
            execution.recovery.as_ref(),
            |id| {
                let selection = &self.selected[id];
                (selection, selection.job.as_str())
            },
            |r, job| r.origins.get(job).map(|origin| (r, origin)),
        );
        let loaded = execution.loaded;
        let root = &execution.root;
        let context = &execution.report["context"];
        read_selected(
            unit,
            &mut execution.phase,
            source,
            |row, selection| {
                receipt::import_build(loaded, root, context, self.lineage, row, selection)
            },
            |row, (r, origin)| r.import(root, loaded, row, origin),
            |row, selection| receipt::read(loaded, root, context, self.lineage, row, selection),
            |row, (r, origin)| r.verified(row, origin),
            |b| (b.original, b.asset, b.lineage),
            Verified::compiler_fingerprint,
        )
    }

    // verus-boundary eb978213c37eecdb6bb2ddbce0bc7325bd86ed4146fcd1e81dfaec49cb5be7a9 Supply the asset JSON and the loaded plan for check_selected.
    fn check(&mut self, item: &Input) -> Result<(), String> {
        check_selected(item, &self.execution.report["assets"], |v, assets| {
            receipt::verify_consumption(self.execution.loaded, v, assets)
        })
    }

    // verus-boundary 718b071d5be9799b9edb379522a0d720e6030d6eb4d6a3875d31db4435bc4fc5 Serialize the selected fields and keep the original returned by record_selected in the native map.
    fn record(&mut self, unit: &Unit, item: Input) {
        let (id, original) = record_selected(
            unit,
            item,
            &mut self.execution.report,
            |report, name, lineage| report["assets"][&name] = lineage,
            |report, id, verified| {
                if report.get("verifications").is_none() {
                    report["verifications"] = json!({});
                }
                report["verifications"][id] =
                    json!({"receipt_sha256":verified.sha256,"selection":self.selected[id]});
            },
        );
        self.originals.insert(id.to_owned(), original);
    }

    // verus-boundary 007a1797d25585ac8cb4a29095d24dba0b45f037e2e8d1164d55132f9824281b Decode the selected asset JSON and recipe through Staging::selected.
    fn select_stage(&mut self) -> Result<Staging, String> {
        Staging::selected(self.execution.loaded, &self.execution.report["assets"])
    }

    // verus-boundary b96bb3baf2e25738913bea40f214a3a6838d5c788dfe909afd9047b7bc6007fc Forward the literal pathspec and return the original Git output.
    fn tracking(&mut self, phase: &str, args: &[&str]) -> Result<Vec<u8>, String> {
        self.execution.git(phase, args)
    }

    // verus-boundary bf79c48f81d44422e9301b0facf2fee06d2c67a02adcfb3114247b3608d8196d Supply the physical checkout root for the selected copies.
    fn copy(&mut self, stage: &Staging) -> Result<(), String> {
        stage.copy(&self.execution.root)
    }

    // verus-boundary 52129d27e65a7c8cccb854efbee0784186635659c7a50e306855b481a1d648f9 Supply the registered file, JSON decoder, environment, file operations and receipt projection to checked_dependencies and retain_dependencies.
    fn dependencies(&mut self) -> Result<(), String> {
        let execution = &mut *self.execution;
        let metadata = &execution.loaded.recipe.collector.dependency_metadata;
        let raw = fs::read(no_symlink_parents(&execution.root, metadata)?).map_err(error)?;
        let checked = checked_dependencies(metadata, &raw, crate::codec::json, |key| {
            env(&execution.environment, key).map(str::as_bytes)
        });
        retain_dependencies(
            checked,
            |name| {
                OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(execution.output.join(name))
                    .map_err(error)
            },
            |mut file, bytes| file.write_all(bytes).map_err(error),
            |mut file| file.flush().map_err(error),
            |source, name, bytes| {
                execution.report["dependency_file"] = json!({
                    "path":name, "size":bytes.len(), "sha256":crate::files::sha256(bytes), "source_path":source
                });
            },
        )
    }

    // verus-boundary 53c9d117f582acb03eb5b1a188f2a8694594d68150508ed6ca1bf33bf59fe3f7 Project ordered original receipts, job lookups and file copies for retain_originals and serialize its completed result.
    fn retain(&mut self) -> Result<(), String> {
        let execution = &mut *self.execution;
        let selected = &self.selected;
        let rows = self
            .originals
            .iter()
            .map(|(id, original)| {
                (
                    id.as_str(),
                    original,
                    original.receipt["started_ns"].as_u64(),
                )
            })
            .collect::<Vec<_>>();
        let (started, files) = retain_originals(
            execution
                .recovery
                .as_ref()
                .map(|r| (r.started_ns, &r.origins)),
            &rows,
            |id| selected[id].job.as_str(),
            |origins, job| origins.contains_key(job),
            execution.loaded.recipe.limits.unit_seconds,
            |id, original, seconds| retain_original(&execution.output, id, original, seconds),
        )?;
        let retained: BTreeMap<_, _> = files.into_iter().collect();
        execution.report["originals"] = json!(retained);
        execution.report["platform_started_ns"] = json!(started);
        Ok(())
    }

    // verus-boundary 10d8c8b35db7c0850a1ec3a8cb39a7d24db4c2a40cd1ab82848c82a20ba56a12 Observe staged files and modes for the requested phase and operation.
    fn observe(&mut self, stage: &mut Staging, phase: &str, op: Option<&str>) -> bool {
        stage.observe(&self.execution.root, phase, op)
    }

    // verus-boundary 5af1de18e1cd9eaa902c8d01dc4a497b3c87508ceafa603b34fd7adee414fc2e Serialize staged file observations into the native execution receipt.
    fn save(&mut self, stage: &Staging) {
        self.execution.report["consumer_staging"] = stage.receipt();
    }

    // verus-boundary b129352abf5b6f0d7a86f24ec45d2e72031e300a8ba16e5a75847fbad3863ee6 Supply registered actions, paths and JSON fields to selected_plan and write the versioned plan.
    fn plan(&mut self, op: Option<&str>) -> Result<Vec<String>, String> {
        let execution = &*self.execution;
        let loaded = execution.loaded;
        selected_plan(
            op,
            |operation| {
                let action = &loaded.actions[operation];
                Ok((
                    path_text(&execution.tools[&action.tool])?,
                    action.argv.as_slice(),
                ))
            },
            || {
                pack_plan(
                    &loaded.recipe.collector.package_asset,
                    execution.report["context"]["release_identity"]["version"].as_str(),
                    |asset| no_symlink_parents(&execution.root, &loaded.plan.assets[asset]),
                    |file, version| {
                        let path = execution.output.join(file);
                        let mut plan = loaded.plan.clone();
                        plan.version = version.to_owned();
                        write_json(&path, &serde_json::to_value(plan).map_err(error)?)?;
                        Ok(path)
                    },
                    |program, file, directory| {
                        pack_args(
                            &program,
                            &execution.root,
                            &file,
                            &execution.output.join(directory),
                            |p| path_text(p),
                        )
                    },
                )
            },
        )
    }

    // verus-boundary 9cb477e497a48d9d265c85f80de052fd6d7a8f45731c06864d2146be99e87bc8 Run a registered child while preserving the original streams and exit.
    fn run(&mut self, phase: &str, args: Vec<String>, op: Option<&str>) -> Result<(), String> {
        self.execution.run(phase, args, op).map(|_| ())
    }

    // verus-boundary 0b6b8ae0ce4235dff94b8c5ef3fcb4be62bb5de348c30abe971922825e7987fe Project the verified JSON identity and its asset paths in map order for publish_output.
    fn publish(&mut self) -> Result<(), String> {
        let execution = &mut *self.execution;
        let package = execution.output.join("package");
        execution.phase = "package-identity".into();
        let checked =
            package_identity(&package, execution.loaded, &execution.report).map(|identity| {
                let paths = identity["assets"].as_object().map(|assets| {
                    assets
                        .values()
                        .map(|v| v["path"].as_str().expect("observed asset path").to_owned())
                        .collect()
                });
                (identity, paths)
            });
        publish_output(
            &mut Output {
                package,
                output: &execution.output,
                report: &mut execution.report,
            },
            checked,
        )
    }

    // verus-boundary 88bd335b8e05732082ae7c44b3b0c981403ef78cecaf9993425b35466ed7e05a Read final Git status, commit and tree via the original execution adapter.
    fn final_source(&mut self) -> Result<(), String> {
        self.execution.final_source()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f175cd451dd585fc938fa14eaa8eb4157a6aa1e725fc38d00791807b85aea16 Adapt the selected unit and host environment to the native runner.
pub fn scoped(
    root: &Path,
    output: &Path,
    scope: Scope<'_>,
    environment: Environment,
) -> Result<i32, String> {
    loaded_scope(Loaded::load(root), |loaded| {
        run_scope(
            Execution::begin(root, output, &loaded, scope, environment),
            |mut execution| {
                let lineage = execution.context();
                (execution, lineage)
            },
            |mut execution, lineage| {
                let outcome = units(&mut execution, &lineage);
                (execution, outcome)
            },
            Execution::finish,
        )
    })
}
