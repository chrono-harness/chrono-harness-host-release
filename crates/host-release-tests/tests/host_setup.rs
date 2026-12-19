//! Verify the setup command and installer selected by this host's mise config.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
pub fn deployed_ci_installer() -> (&'static str, &'static str) {
    (include_str!("../../../.chrono-harness/ci/install.sh"),
     include_str!("../../../.chrono-harness/ci/component.json"))
}

/// The two platform launchers forward all arguments to the local seed with component.json.
pub fn deployed_ci_entry(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "59058a820d621fc7238383576ccaaa99f3c8fac378a1e61eb6baeae030d51c7c"@),
{
    *digest == "59058a820d621fc7238383576ccaaa99f3c8fac378a1e61eb6baeae030d51c7c".to_string()
}

/// A mise setup installs tools first and refreshes the rules only when selected.
pub fn setup_sequence(commands: &[String], instructions: bool) -> (accepted: bool)
    ensures accepted == (commands.len() == (if instructions { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!instructions || commands@[1]@ == "mise exec -- chrono-instructions sync-rules --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    if commands.len() != (if instructions { 3usize } else { 2usize }) { return false; }
    commands[0] == "sh .chrono-harness/install-tools.sh".to_string() && (!instructions
        || commands[1] == "mise exec -- chrono-instructions sync-rules --host-root .".to_string())
        && commands[commands.len() - 1] == "sh .chrono-harness/setup-maintenance.sh".to_string()
}

pub fn mise_manifest() -> (s: &'static str) {
    include_str!("../../../.config/mise/conf.d/chrono-harness.toml")
}

pub fn tool_installer() -> &'static str {
    concat!(include_str!("../../../.chrono-harness/install-tools.sh"), "\0", include_str!("../../../.chrono-harness/installer/request.json"), "\0", include_str!("../../../.chrono-harness/setup-maintenance.sh"))
}

}

#[cfg(all(test, not(verus_keep_ghost)))]
mod native {
    use super::*;
    use sha2::{Digest, Sha256};

    #[test]
    fn deployed_install_command_matches_the_host_request() {
        let digest: String = Sha256::digest(tool_installer().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        // Bind this host's exact launcher and installation request.
        assert_eq!(
            digest,
            "f5a8d9071927d07dfbddd04a68c4add7fd1aab0721fe150599e94c74fc4ea3b5"
        );
    }

    fn setup_matches(source: &str, instructions: bool) -> bool {
        let Ok(doc) = source.parse::<toml::Table>() else {
            return false;
        };
        let instruction_tool = doc
            .get("tools")
            .and_then(toml::Value::as_table)
            .is_some_and(|tools| tools.contains_key("http:chrono-instructions"));
        let Some(setup) = doc
            .get("tasks")
            .and_then(|tasks| tasks.get("harness-setup"))
            .and_then(toml::Value::as_table)
        else {
            return false;
        };
        if instruction_tool != instructions
            || setup.keys().any(|key| key != "run" && key != "description")
        {
            return false;
        }
        let commands: Vec<String> = match setup.get("run") {
            Some(toml::Value::String(one)) => vec![one.clone()],
            Some(toml::Value::Array(steps)) => {
                let Some(all) = steps
                    .iter()
                    .map(|value| value.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                all
            }
            _ => return false,
        };
        setup_sequence(&commands, instructions)
    }

    #[test]
    fn mise_installs_the_selected_tools_before_refreshing_instructions() {
        let original = mise_manifest();
        let selected = true;
        assert!(setup_matches(original, selected));
        assert!(!setup_matches(
            &original.replace(
                "sh .chrono-harness/install-tools.sh",
                "sh .chrono-harness/install-tools.sh --dry-run"
            ),
            selected
        ));
        assert!(!setup_matches(
            &original.replace(
                "[tasks.harness-setup]",
                "[tasks.harness-setup]\ndepends = ['other']"
            ),
            selected
        ));
        let install_only =
            "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'sh .chrono-harness/setup-maintenance.sh']";
        assert!(setup_matches(install_only, false));
        assert!(!setup_matches(install_only, true));
        assert!(!setup_matches(
            &install_only.replace(", 'sh .chrono-harness/setup-maintenance.sh'", ""),
            false
        ));
        assert!(!setup_matches(
            &original.replace("setup-maintenance.sh", "install-tools.sh"),
            selected
        ));
        let reverse = "[tools.'http:chrono-instructions']\n[tasks.harness-setup]\nrun=['mise exec -- chrono-instructions sync-rules --host-root .','sh .chrono-harness/install-tools.sh','sh .chrono-harness/setup-maintenance.sh']";
        assert!(!setup_matches(reverse, true));
        let extra = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'another-command']";
        assert!(!setup_matches(extra, false));
    }

    #[test]
    fn installer_page_state_reports_a_closed_stdout_pipe() {
        use std::process::{Command, Stdio};

        let headers = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(headers.path(), b"HTTP/2 200\r\n\r\n").unwrap();
        let executable = std::env::var_os("CHRONO_HOST_RELEASE_TEST_EXE")
            .expect("the native check must provide the built chrono-host-release executable");
        let mut command = Command::new(executable);
        command
            .args(["resolve-install-v1", "--page-state"])
            .arg(headers.path());

        let normal = command.output().unwrap();
        assert_eq!(normal.status.code(), Some(0));
        assert_eq!(normal.stdout, b"done\n");
        assert!(normal.stderr.is_empty());

        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let broken = command.stdout(Stdio::from(writer)).output().unwrap();
        let stderr = String::from_utf8(broken.stderr).unwrap();
        assert_eq!(broken.status.code(), Some(2), "{stderr}");
        assert_eq!(
            stderr,
            "failed printing to stdout: Broken pipe (os error 32)\n"
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn hosted_installer_selects_verified_component_paths() {
    use sha2::{Digest, Sha256};
    let (launcher, request) = deployed_ci_installer();
    let digest: String = Sha256::digest(launcher.as_bytes())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert!(deployed_ci_entry(&digest));
    let installer: serde_json::Value = serde_json::from_str(request).unwrap();
    let tools = installer["tools"].as_array().unwrap();
    assert!(tools.iter().any(|item| item == "chrono-ci"));
    assert!(!tools.iter().any(|item| {
        item.as_str()
            .is_some_and(|name| name.starts_with("chrono-ci="))
    }));
    assert!(
        tools
            .iter()
            .any(|item| item == "chrono-host-bootstrap=CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE")
    );
    assert_eq!(installer["fixed_components_switch"], false);
    assert_eq!(installer["accept_tool_arguments"], false);
}
