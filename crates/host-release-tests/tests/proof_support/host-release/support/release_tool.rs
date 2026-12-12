//! Release-build observations and the independent compiler fixture.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The release observer reads the deployed compiler input declarations.
fn source_check() -> (&'static str, &'static str) {
    (include_str!("../../../../../../check.sh"), include_str!("../../../../../../.chrono-harness/ci/native-check.json"))
}

fn registration_in_both_roots(production: bool, independent: bool) -> (covered: bool)
    ensures covered == (production && independent),
{
    production && independent
}
fn compiler_fixture_allowed(distinct: bool, compiler: bool, active: bool) -> (allowed: bool)
    ensures allowed == (!distinct || !compiler || active),
{
    !distinct || !compiler || active
}
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let (launcher, data) = source_check();
    let recipe = serde_json::from_str::<serde_json::Value>(data).unwrap_or_default();
    let declared = |index: usize, artifact: &str, source: &str| {
        let row = &recipe["proofs"][index];
        row["artifact"] == format!(".chrono-harness/state/release-proofs/{artifact}")
            && row["sources"]
                .as_array()
                .is_some_and(|paths| paths.iter().any(|path| path == source))
    };
    if !launcher.contains(".chrono-harness/ci/native-check.json")
        || !registration_in_both_roots(
            declared(
                0,
                "verify.release-recipe.rlib",
                "crates/host-release/src/registrations.rs",
            ),
            declared(
                1,
                "verify.release-recipe-tests.rlib",
                "crates/host-release-tests/tests/../../host-release/src/registrations.rs",
            ),
        )
    {
        eprintln!("compiler source checks must include both registration reply implementations");
        return std::process::ExitCode::FAILURE;
    }
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [exit, path] = args.as_slice() else {
        eprintln!("usage: release_observation EXIT STDERR_FILE");
        return std::process::ExitCode::FAILURE;
    };
    let stderr = match std::fs::read(path) {
        Ok(stderr) => stderr,
        Err(error) => {
            eprintln!("cannot read {path:?}: {error}");
            return std::process::ExitCode::FAILURE;
        }
    };
    if exit.to_str().is_some_and(|exit| {
        chrono_host_release::verified_recipe::release_usage_observed(exit, &stderr)
    }) {
        std::process::ExitCode::SUCCESS
    } else {
        eprintln!("unexpected release probe result, exit {exit:?}");
        std::process::ExitCode::FAILURE
    }
}
