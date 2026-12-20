//! 发布配方的实际判断；文件、进程和原生 metadata 解码由各自 IO 边界供应。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "bootstrap.rs"]
pub mod bootstrap;
#[cfg(verus_keep_ghost)]
#[path = "codec.rs"]
pub mod codec;
#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub mod command;
#[cfg(verus_keep_ghost)]
#[path = "committed.rs"]
pub mod committed;
#[cfg(verus_keep_ghost)]
#[path = "evidence.rs"]
pub mod evidence;
#[cfg(verus_keep_ghost)]
#[path = "execution.rs"]
pub mod execution;
#[cfg(verus_keep_ghost)]
#[path = "files.rs"]
pub mod files;
#[cfg(verus_keep_ghost)]
#[path = "frontend.rs"]
pub mod frontend;
#[cfg(verus_keep_ghost)]
#[path = "local.rs"]
pub mod local;
#[cfg(verus_keep_ghost)]
#[path = "receipt.rs"]
pub mod receipt;
#[cfg(verus_keep_ghost)]
#[path = "recipe.rs"]
pub mod recipe;
#[cfg(verus_keep_ghost)]
#[path = "registrations.rs"]
pub mod registrations;
#[path = "release_document.rs"]
pub mod release_document;
#[path = "source_history.rs"]
pub mod source_history;
#[cfg(verus_keep_ghost)]
#[path = "staging.rs"]
pub mod staging;
#[cfg(verus_keep_ghost)]
#[path = "transport.rs"]
pub mod transport;
#[cfg(not(verus_keep_ghost))]
pub use crate::{execution, frontend, receipt, recipe, staging};

#[cfg(verus_keep_ghost)]
#[path = "delivery.rs"]
pub mod native_delivery;
#[cfg(verus_keep_ghost)]
#[path = "publication.rs"]
pub mod publication;

#[cfg(verus_keep_ghost)]
#[path = "observed.rs"]
pub mod observed;
#[cfg(verus_keep_ghost)]
#[path = "process.rs"]
pub mod process;
#[cfg(verus_keep_ghost)]
#[path = "template_run.rs"]
pub mod template_run;

#[path = "template_build.rs"]
pub mod template_build;

#[path = "compatible_update.rs"]
pub mod compatible_update;

#[path = "template_plan.rs"]
pub mod template_plan;

#[path = "template_publish.rs"]
pub mod template_publish;

#[path = "version_order.rs"]
pub mod version_order;

#[path = "component_cli.rs"]
pub mod component_cli;

#[path = "component_pin.rs"]
pub mod component_pin;

#[path = "roadmap.rs"]
pub mod roadmap;

#[path = "verified_delivery.rs"]
pub mod delivery;
#[cfg(verus_keep_ghost)]
#[path = "identity.rs"]
pub mod workflow_identity;

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

pub fn require(observed: bool, message: &str) -> (result: Result<(), String>)
    ensures result.is_ok() == observed,
        !observed ==> result.unwrap_err()@ == message@,
{
    if observed { Ok(()) } else { Err(message.to_string()) }
}

pub fn graphic_token(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==>
        33 <= #[trigger] bytes[i] <= 126),
{
    if bytes.is_empty() { return false; }
    for i in 0..bytes.len()
        invariant forall|j:int| 0 <= j < i ==> 33 <= #[trigger] bytes[j] <= 126,
    {
        if bytes[i] < 33 || bytes[i] > 126 { return false; }
    }
    true
}

pub fn same_text(actual: &str, expected: &str) -> (same: bool)
    ensures same == (actual@ == expected@),
{
    str::eq(actual, expected)
}

/// The release jobs exercise the actual binary without arguments.
pub fn release_usage_observed(exit: &str, stderr: &[u8]) -> (accepted: bool)
    ensures accepted == (exit@ == "2"@ && exists|i: int| roadmap::marker_at(
        stderr@, "usage: chrono-host-release ROOT ABSENT_OUTPUT".spec_bytes(), i)),
{
    let marker = "usage: chrono-host-release ROOT ABSENT_OUTPUT";
    proof { reveal_strlit("usage: chrono-host-release ROOT ABSENT_OUTPUT"); }
    same_text(exit, "2") && roadmap::first_marker(stderr, marker.as_bytes()).is_some()
}

/// 调用者显式提供角色与选择；不根据项目语言、命令或资产数推断 SDK。
pub enum Invocation {
    Build,
    Verify { rust_toolchain: bool },
    Collect,
}

pub fn requires_rust(invocation: &Invocation) -> (required: bool)
    ensures required == match invocation {
        Invocation::Build => true,
        Invocation::Verify { rust_toolchain } => *rust_toolchain,
        Invocation::Collect => false,
    },
{
    match invocation {
        Invocation::Build => true,
        Invocation::Verify { rust_toolchain } => *rust_toolchain,
        Invocation::Collect => false,
    }
}

/// 内核退出码为 0..255，信号按原进程回执记为 -1..-127。
/// None 表示尚无真实子进程终态，不能冒充成功。
pub fn result_exit(child: Option<i32>, auxiliary_failed: bool) -> (exit: i32)
    requires child is Some ==> -127 <= child.unwrap() <= 255,
    ensures
        0 <= exit <= 255,
        child is None ==> exit == 2,
        child is Some && child.unwrap() > 0 ==> exit == child.unwrap(),
        child is Some && child.unwrap() < 0 ==> exit == 128 - child.unwrap(),
        child == Some(0i32) ==> exit == if auxiliary_failed { 2i32 } else { 0i32 },
{
    match child {
        None => 2,
        Some(code) => {
            if code > 0 { code }
            else if code < 0 { 128 - code }
            else if auxiliary_failed { 2 }
            else { 0 }
        },
    }
}

pub enum DependencyResult { Success, Failure, Cancelled, Skipped }

/// 工具产物与业务单元共享源码，但原生平台与实际生产者必须分别绑定。
pub fn frontend_header(
    schema: &str, github: bool, commit: &str, tree: &str, system: &str, machine: &str,
    expected_commit: &str, expected_tree: &str, expected_system: &str, expected_machine: &str,
) -> (valid: bool)
    ensures valid <==> (schema@ == "chrono-release-frontend/v1"@ && github
        && commit@ == expected_commit@ && tree@ == expected_tree@
        && system@ == expected_system@ && machine@ == expected_machine@),
{
    same_text(schema, "chrono-release-frontend/v1") && github
        && same_text(commit, expected_commit)
        && same_text(tree, expected_tree)
        && same_text(system, expected_system)
        && same_text(machine, expected_machine)
}

pub fn frontend_installation(
    planned: u64, reported: u64, destination: &str, installed: &str,
    hash: &str, expected_hash: &str,
) -> (valid: bool)
    ensures valid <==> (planned == 1 && reported == 1
        && destination@ == ".chrono-harness/bin/chrono-host-release"@
        && installed@ == destination@ && hash@ == expected_hash@),
{
    planned == 1 && reported == 1
        && same_text(destination, ".chrono-harness/bin/chrono-host-release")
        && same_text(installed, destination)
        && same_text(hash, expected_hash)
}

pub fn executable_file(regular: bool, mode: u32) -> (valid: bool)
    ensures valid == (regular && mode <= 4095 && mode & 73 != 0),
{
    regular && mode <= 4095 && mode & 73 != 0
}

pub fn same_content(hash: &str, size: u64, expected_hash: &str, expected_size: u64) -> (same: bool)
    ensures same == (hash@ == expected_hash@ && size == expected_size),
{
    same_text(hash, expected_hash) && size == expected_size
}

pub fn same_executable(
    hash: &str, size: u64, mode: u32,
    expected_hash: &str, expected_size: u64, expected_mode: u32,
) -> (same: bool)
    ensures same == (hash@ == expected_hash@ && size == expected_size && mode == expected_mode),
{
    same_content(hash, size, expected_hash, expected_size) && mode == expected_mode
}

/// tar 解码只提供原字段；成员必须是唯一的字面 executable 普通文件。
pub fn executable_entry(
    name: &[u8], regular: bool, size: u64, mode: u32,
    expected_size: u64, expected_mode: u32,
) -> (valid: bool)
    ensures valid == (regular
        && name@ == seq![101u8,120,101,99,117,116,97,98,108,101]
        && size == expected_size && mode == expected_mode),
{
    let filename = [101u8,120,101,99,117,116,97,98,108,101];
    assert(filename@ =~= seq![101u8,120,101,99,117,116,97,98,108,101]);
    if !regular || size != expected_size || mode != expected_mode || name.len() != filename.len() {
        return false;
    }
    let mut i = 0;
    while i < name.len()
        invariant i <= name.len(), name.len() == filename.len(),
            filename@ == seq![101u8,120,101,99,117,116,97,98,108,101],
            forall|j: int| 0 <= j < i ==> name[j] == filename[j],
        decreases name.len() - i,
    {
        if name[i] != filename[i] { return false; }
        i += 1;
    }
    assert(name@ =~= filename@);
    true
}

/// 先核当前 needs 的结果，再接受同一 run 的原生产 attempt。
/// 旧成功原件不能覆盖当前 failure／cancelled／skipped。
pub fn selected_producer(
    current: &DependencyResult,
    selected_run: &str,
    current_run: &str,
    selected_attempt: u64,
    current_attempt: u64,
    artifact_id: &str,
) -> (valid: bool)
    ensures valid <==> (current is Success
        && selected_run@ == current_run@ && selected_run@.len() > 0
        && 0 < selected_attempt <= current_attempt && artifact_id@.len() > 0),
{
    matches!(current, DependencyResult::Success)
        && same_text(selected_run, current_run)
        && !selected_run.is_empty()
        && selected_attempt > 0 && selected_attempt <= current_attempt
        && !artifact_id.is_empty()
}

/// 同一逻辑单元只消费已声明的原生产 job，不能借同一 run 替换来源。
pub fn producer_lineage(
    producing_job: &str,
    expected_job: &str,
    producing_run: &str,
    selected_run: &str,
    producing_attempt: u64,
    selected_attempt: u64,
) -> (valid: bool)
    ensures valid <==> (producing_job@ == expected_job@
        && producing_job@.len() > 0
        && producing_run@ == selected_run@
        && producing_run@.len() > 0
        && 0 < producing_attempt && producing_attempt == selected_attempt),
{
    same_text(producing_job, expected_job) && !producing_job.is_empty()
        && same_text(producing_run, selected_run)
        && !producing_run.is_empty()
        && producing_attempt > 0 && producing_attempt == selected_attempt
}

/// 原始操作已结束后，观察或证据失败只能补充失败，不能抹去真实子进程失败。
pub fn passed(child: Option<i32>, auxiliary_failed: bool) -> (success: bool)
    ensures success <==> (child == Some(0i32) && !auxiliary_failed),
{
    matches!(child, Some(0)) && !auxiliary_failed
}

}
