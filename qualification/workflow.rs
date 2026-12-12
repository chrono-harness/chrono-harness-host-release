use std::{
    env, fs,
    os::unix::fs::symlink,
    path::Path,
    process::{Command, ExitCode},
};
fn main() -> ExitCode {
    let args = env::args().collect::<Vec<_>>();
    let sha = "a".repeat(40);
    let base = "b".repeat(40);
    let old = "c".repeat(40);
    let new = "d".repeat(40);
    let tip = "e".repeat(40);
    if Path::new(&args[0]).file_name().unwrap() == "git" {
        let case = env::var("CASE").unwrap();
        let mut lines = fs::read_to_string("calls").unwrap();
        let index = lines.lines().count();
        let actual = args[1..].join(" ");
        lines.push_str(&actual);
        lines.push('\n');
        fs::write("calls", lines).unwrap();
        let n = env::var("STOP").unwrap().parse::<usize>().unwrap();
        let first = actual == "rev-parse HEAD";
        if actual.starts_with("show snapshot:") {
            print!("bindings\n");
        }
        if n == index + 1 {
            return ExitCode::from(37);
        }
        if first {
            println!(
                "{}",
                if case.starts_with("prepare") {
                    &tip
                } else if case == "wrong-head" {
                    &old
                } else {
                    &sha
                }
            );
        } else if actual.starts_with("rev-parse ") {
            println!(
                "{}",
                if case.ends_with("wrong-parent") {
                    &old
                } else {
                    &base
                }
            );
        } else if actual.starts_with("show HEAD") {
            let previous = actual.starts_with("show HEAD^1");
            let selected = if previous || case == "same" {
                &old
            } else {
                &new
            };
            if !previous && case == "missing" {
                println!("- uses: owner/tool@{new}");
            } else {
                println!("\tuses: owner/tool@{selected} \r");
            }
            if !previous && case == "duplicate" {
                println!("  uses: owner/tool@{new}");
            }
        }
        return ExitCode::SUCCESS;
    }
    let program = Path::new(&args[1]).canonicalize().unwrap();
    let root = env::current_dir().unwrap().join("work with spaces");
    fs::create_dir(&root).unwrap();
    symlink(env::current_exe().unwrap(), root.join("git")).unwrap();
    let mut count = 0;
    let mut run = |case: &str, stop: usize, params: &[&str], expected: i32, calls: &[&str]| {
        for f in ["bindings", "calls", "output"] {
            fs::write(root.join(f), b"").unwrap();
        }
        let result = Command::new(&program)
            .current_dir(&root)
            .env_clear()
            .env("PATH", &root)
            .env("PWD", &root)
            .env("GITHUB_OUTPUT", root.join("output"))
            .env(
                "CANDIDATE",
                if case == "prepare-invalid" {
                    "dev"
                } else {
                    &sha
                },
            )
            .env("BASE", &base)
            .env("CASE", case)
            .env("STOP", stop.to_string())
            .arg("checkout-dependency-landing")
            .args(params)
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(expected),
            "{case} {stop} {result:?}"
        );
        assert_eq!(result.stderr, b"");
        assert_eq!(result.stdout, b"");
        let actual = fs::read_to_string(root.join("calls")).unwrap();
        assert_eq!(actual.lines().collect::<Vec<_>>(), calls, "{case} {stop}");
        assert_eq!(
            fs::read_to_string(root.join("bindings")).unwrap(),
            if calls.contains(&"show snapshot:bindings.json") {
                "bindings\n"
            } else {
                ""
            }
        );
        let replies = fs::read_to_string(root.join("output")).unwrap();
        assert_eq!(
            replies,
            if case == "changed" && stop == 0 {
                format!("sha={sha}\naction={new}\n")
            } else {
                String::new()
            }
        );
        println!(
            "case={case} stop={stop} exit={expected} commands={}",
            calls.len()
        );
        count += 1;
    };
    let prep = ["--prepare", "snapshot:bindings.json", "bindings"];
    let calls = [
        "rev-parse HEAD",
        &format!("merge-base --is-ancestor {sha} {tip}"),
        &format!("rev-parse {sha}^1"),
        "show snapshot:bindings.json",
        &format!("checkout --detach {sha}"),
    ];
    run("prepare-invalid", 0, &prep, 1, &[]);
    run("prepare-wrong-parent", 0, &prep, 1, &calls[..3]);
    run("prepare", 0, &prep, 0, &calls);
    run(
        "prepare-short",
        0,
        &["--prepare"],
        0,
        &[calls[0], calls[1], calls[2], calls[4]],
    );
    for n in 1..=5 {
        run(
            "prepare",
            n,
            &prep,
            if n == 3 { 1 } else { 37 },
            &calls[..n],
        );
    }
    let bind = [
        "rev-parse HEAD",
        "rev-parse HEAD^1",
        &format!("update-ref refs/heads/dev {base}"),
        &format!("remote set-url origin {}", root.display()),
    ];
    run("bind", 0, &["--bind"], 0, &bind);
    run("wrong-head", 0, &["--bind"], 1, &bind[..1]);
    run("wrong-parent", 0, &["--bind"], 1, &bind[..2]);
    run("head", 0, &["--head"], 0, &bind[..1]);
    run("wrong-head", 0, &["--head"], 1, &bind[..1]);
    for n in 1..=4 {
        run(
            "bind",
            n,
            &["--bind"],
            if n < 3 { 1 } else { 37 },
            &bind[..n],
        );
    }
    let pin = ["--pin", "workflow.yml", "owner/tool"];
    let args = [
        "rev-parse HEAD",
        "rev-parse HEAD^1",
        "show HEAD^1:workflow.yml",
        "show HEAD:workflow.yml",
    ];
    for n in 1..=4 {
        run("changed", n, &pin, if n < 3 { 1 } else { 37 }, &args[..n]);
    }
    for case in ["same", "missing", "duplicate", "changed"] {
        run(case, 0, &pin, i32::from(case == "duplicate"), &args);
    }
    assert_eq!(count, 26);
    ExitCode::SUCCESS
}
