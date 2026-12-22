# chrono-harness-host-release operations

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Contributor guide](../CLAUDE.md) · [Component directory](https://github.com/chrono-harness/chrono-harness-main)

Build and publish platform packages for a host. Open day-to-day PRs against `dev`. Stable releases come from `main`.

## Set up a checkout

From the repository root, run

```sh
mise trust
mise run harness-setup
```

Repeat setup at the start of a task. It refreshes the root instructions. After success reread [AGENTS.md](../AGENTS.md), the alias of [CLAUDE.md](../CLAUDE.md). On failure inspect the diagnostic and keep the last guide until setup succeeds.

Each setup resolves the latest public stable release of each Chrono command in the [installation request](installer/request.json). The request pins the version and platform checksums of the Host Release resolver used during installation. The `chrono-host-release` command you run after setup has its own `stable` selector. To identify it, compare the executable digest with the release asset and the selection in `.chrono-harness/state/tool-selection/versions.toml`.

The [template answers](template-answers.yml) select `stable`. Keep the rendered request in sync with `tool_versions` overrides for individual tools. For a temporary switch run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` for the latest preview of each selected organization tool. Substitute `stable` or an exact `v` tag as needed. Run ordinary setup to restore the repository choices. The same rules apply on branches, tags and detached HEAD.

Setup links the programs declared under `.chrono-harness/bin/` by the [platform configuration](config.json). Use `mise exec -- chrono-host-release template-next-version-v1` for the [first command](../README.md#install-and-run-a-first-command). The [mise configuration](../.config/mise/conf.d/chrono-harness.toml) supplies defaults before selection and pins the Rust and Verus pair. CI detection, unit execution and aggregation use [fixed component actions](ci/fixed-components/action.yml) and the [CI installer](ci/install.sh). Dependency PRs update the Action pins independently.

<a id="本仓验证"></a>

## Verify a change

Run `mise exec -- ./check.sh` from the root. [Product source](../crates/host-release) and [native tests](../crates/host-release-tests) are separate. Git changes select production proofs for release recipes, independent boundary expectations and native checks. The GitHub summary reads the original unit results for the pinned candidate.

Local and CI checks select the same configuration by OS and architecture. Reading Git facts requires Git 2.15 for `--no-optional-locks`. Worktree operations need Git 2.31 for `rev-parse --path-format=absolute`. The entry supports macOS Bash 3.2 and passes the actual Bash major version to the launcher for accurate diagnostics. Native builds use [the pinned Rust toolchain](../rust-toolchain.toml) and Cargo lockfiles. Formal checks use matching Verus and verify the locally installed proof launcher. [The organization’s frozen dependency decision](https://github.com/chrono-harness/chrono-harness-main/pull/278) governs tool admission.

<a id="安装-action"></a>

## Install the Action

Stable publication writes the exact version and Linux x86_64 and macOS arm64 download digests to `component-actions/stable`. To backfill a public stable version, dispatch the same Release workflow from `dev` with the complete version tag in `tag`. Use the repository's existing contents write permission. Replays reuse the same commit. Late older versions leave the branch in place.

## Select a dependency landing

Run `chrono-host-release select-dependency-landing` from the dependency landing workflow. It reads `GITHUB_REPOSITORY`, `GITHUB_EVENT_NAME` and `GITHUB_EVENT_PATH`. CodeQL supports `workflow_run` and `workflow_dispatch` with `codeql_attempt`. Hosts using only anonymous CodeQL sources pass `--codeql-only`. Same-repository Dependabot write jobs pass `--pr-check .github/workflows/check.yml`. The pinned head and native auto-merge authorization constrain one merge request. A match emits JSON on stdout and appends `sha` and `base` to `GITHUB_OUTPUT`. Automatic misses explain why and exit 0. Input, origin or operation failures exit 1.

## Track a pull request

Run `mise exec -- chrono-pr pr-reminders` for local reminders, then `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` to query GitHub for that PR and exact head.

## Change the project language

In a clean checkout choose English or Simplified Chinese with the pinned Copier version. Commit the generated files and answers together.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## Local worktree maintenance

Run `mise run harness-setup` in the primary checkout to install or refresh this clone's two-hour maintenance service using the [pinned worker](maintenance-worker.toml). CI and linked checkouts skip installation. `CHRONO_WORKTREE_TIMER=off mise run harness-setup` skips this installation only. To stop an existing service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` in the primary checkout.

After an upgrade, use `mise exec -- chrono-worktree status --host-root .` to review registrations and protection reasons. Existing registrations require explicit migration. Confirm the checkout's owner, pending work and [cleanup policy](cleanup.json) before running `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy` in the primary checkout for each registered absolute path. If migration fails, preserve the checkout and follow the receipt.

Previously, reuse and deletion depended on creation age (23 and 24 hours respectively). Both now require 24 continuous idle hours since first observation, last managed use and last write. Readers must hold a lease. Active or unknown usage, pending diagnostic handoffs and preservation failures protect the checkout. Maintenance keeps the original branch. Use `original_ref`, `index_ref` and `retained_ref` from the receipt's `source_preservation` to [restore and check the changes](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50) in a new directory.
