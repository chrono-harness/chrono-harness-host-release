//! Read release recipes and workflow inputs from the exact previous release tree.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn source_environment() -> (keys: [&'static str; 3])
    ensures keys[0]@ == "PATH"@, keys[1]@ == "HOME"@, keys[2]@ == "XDG_CONFIG_HOME"@,
{
    ["PATH", "HOME", "XDG_CONFIG_HOME"]
}

pub(crate) fn source_git<D, C, E, Direct, Wrapped>(descriptors: Option<D>, direct: Direct, wrapped: Wrapped)
    -> (out: Result<C, E>)
    where Direct: FnOnce() -> Result<C, E>, Wrapped: FnOnce(D) -> Result<C, E>,
    requires
        descriptors.is_none() ==> direct.requires(()),
        descriptors.is_some() ==> wrapped.requires((descriptors.unwrap(),)),
    ensures match descriptors {
        None => direct.ensures((), out),
        Some(fds) => wrapped.ensures((fds,), out),
    },
{
    match descriptors {
        Some(fds) => wrapped(fds),
        None => direct(),
    }
}

/// rev-parse must return the requested tree, followed by exactly one LF.
pub fn tree_line(expected: &[u8], line: &[u8]) -> (same: bool)
    ensures same == (line.len() == expected.len() + 1 && line@[expected.len() as int] == 10
        && forall|i:int| 0 <= i < expected.len() ==> expected@[i] == line@[i]),
{
    if line.len() <= expected.len() || line.len() - expected.len() != 1
        || line[expected.len()] != 10 { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant i <= expected.len(), line.len() == expected.len() + 1,
            forall|j:int| 0 <= j < i ==> expected@[j] == line@[j],
        decreases expected.len() - i,
    {
        if expected[i] != line[i] {
            assert(expected@[i as int] != line@[i as int]);
            return false;
        }
        i += 1;
    }
    true
}

/// Only the handle whose tree was observed can leave this step.
pub fn bind_tree<T>(source: T, expected: &[u8], line: &[u8]) -> (out: Result<T, &'static str>)
    ensures out == if line@ == expected@.push(10u8) { Ok(source) }
        else { Err("immutable producer tree differs") },
{
    if tree_line(expected, line) {
        proof { assert(line@ =~= expected@.push(10u8)); }
        Ok(source)
    } else {
        Err("immutable producer tree differs")
    }
}

/// Git returns exactly one LF-terminated mode for a regular tree entry.
pub fn regular_blob_mode(line: &[u8]) -> (accepted: bool)
    ensures accepted == (line@ == seq![49u8, 48, 48, 54, 52, 52, 10]
                      || line@ == seq![49u8, 48, 48, 55, 53, 53, 10]),
{
    let accepted = line.len() == 7
        && line[0] == 49u8 && line[1] == 48u8 && line[2] == 48u8 && line[6] == 10u8
        && ((line[3] == 54u8 && line[4] == 52u8 && line[5] == 52u8)
         || (line[3] == 55u8 && line[4] == 53u8 && line[5] == 53u8));
    proof {
        assert((line@ == seq![49u8, 48, 48, 54, 52, 52, 10])
            == (line@ =~= seq![49u8, 48, 48, 54, 52, 52, 10]));
        assert((line@ == seq![49u8, 48, 48, 55, 53, 53, 10])
            == (line@ =~= seq![49u8, 48, 48, 55, 53, 53, 10]));
    }
    accepted
}
}

#[cfg(not(verus_keep_ghost))]
use crate::execution::Environment;
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::OsStr,
    path::{Path, PathBuf},
    process::Command,
};

#[cfg(not(verus_keep_ghost))]
pub struct Committed<'a> {
    root: &'a Path,
    env: &'a Environment,
    git: PathBuf,
    tree: String,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Committed<'a> {
    // verus-boundary e59f3b4d64a7b1331e22bc2f17e61e2969e02ab86f23816ba443881f8259503c Resolve Git after checking both object names. Pass the original tree response to bind_tree before returning the handle.
    pub fn new(
        root: &'a Path,
        env: &'a Environment,
        commit: &str,
        tree: &str,
    ) -> Result<Self, String> {
        for oid in [commit, tree] {
            Self::validate_oid(oid)?;
        }
        let search = env
            .get(OsStr::new("PATH"))
            .map(|p| p.to_str().ok_or("non-UTF8 Git search path"))
            .transpose()?;
        let git = crate::files::resolve_program(root, "git", search)?;
        let source = Self {
            root,
            env,
            git,
            tree: tree.into(),
        };
        let line = source.run(&["rev-parse", "--verify", &format!("{commit}^{{tree}}")])?;
        bind_tree(source, tree.as_bytes(), &line).map_err(str::to_owned)
    }

    // verus-boundary 0ae5816285f5e754e861c9fbc91e2dc1dc7a4e3a94bec5d8ed8651fc8e816ec4 Execute Git with the pinned environment and capture its output.
    fn run(&self, args: &[&str]) -> Result<Vec<u8>, String> {
        let mut git = source_git(
            std::env::var_os(crate::observed::DESCRIPTORS),
            || {
                let mut command = Command::new(&self.git);
                command.env_clear();
                Ok(command)
            },
            |descriptors| -> Result<Command, String> {
                let search = self.env.get(OsStr::new("PATH")).and_then(|v| v.to_str());
                let owner = crate::files::resolve_program(self.root, "chrono-harness", search)?;
                let mut command = Command::new(owner);
                command.arg("exec-with-descriptors-v1").arg(&self.git);
                command
                    .env_clear()
                    .env(crate::observed::DESCRIPTORS, descriptors);
                Ok(command)
            },
        )?;
        git.current_dir(self.root)
            .envs(
                source_environment()
                    .into_iter()
                    .filter_map(|key| self.env.get(OsStr::new(key)).map(|value| (key, value))),
            )
            .args([
                "--no-optional-locks",
                "--no-replace-objects",
                "--literal-pathspecs",
            ])
            .args(args);
        let result = git.output().map_err(|e| e.to_string())?;
        crate::delivery::command_output(
            Ok((result.status.code().unwrap_or(-1), result.stdout)),
            |_| {
                format!(
                    "release source Git failed ({}): {}",
                    result.status,
                    String::from_utf8_lossy(&result.stderr)
                )
            },
        )
    }

    // verus-boundary e49e5c22d1f64c456d09c18da711dc8496cd56e0eabfeced7cdce98058cd2fe0 Bind the Git handle to a commit checked by valid_release_oid.
    fn validate_oid(oid: &str) -> Result<(), String> {
        if crate::verified_recipe::delivery::valid_release_oid(oid.as_bytes()) {
            Ok(())
        } else {
            Err("expected full nonzero lowercase commit OID".into())
        }
    }
    // verus-boundary 08ba8a8337ec8cffbbc139cd15033ef30ed05969decf2f2202e2ee68e36eff1d Read a file from the requested Git object and return its original bytes.
    pub fn read_at(&self, treeish: &str, path: &str) -> Result<Vec<u8>, String> {
        Self::validate_oid(treeish)?;
        crate::files::relative_path(path)?;
        // A tree path can name a symlink or submodule. Git formats just its
        // mode here, so path quoting and whitespace cannot change the verdict.
        let mode = self.run(&["ls-tree", "--format=%(objectmode)", treeish, "--", path])?;
        if !regular_blob_mode(&mode) {
            return Err(format!(
                "release input is not a regular file in the fixed tree: {path}"
            ));
        }
        self.run(&["cat-file", "blob", &format!("{treeish}:{path}")])
    }
    // verus-boundary 342c600b96103f286a78f247df406d6019af444d8ccc13d7ccd77f301268b588 Read a file from the requested Git object and return its original bytes.
    pub fn read(&self, path: &str) -> Result<Vec<u8>, String> {
        self.read_at(&self.tree, path)
    }
}
