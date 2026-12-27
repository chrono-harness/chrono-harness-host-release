# chrono-harness-host-release

[简体中文](README.zh-CN.md) · [Development and checks](.chrono-harness/USAGE.md) · [Product specification](spec/catalog.json)

Build, verify and publish platform packages with `chrono-host-release`.

## Install and run a first command

For installation or rollback, download the Linux x86_64, Linux arm64 or macOS arm64 binary and `SHA256SUMS` from the same [release tag](https://github.com/chrono-harness/chrono-harness-host-release/releases). Verify the platform digest. Run this read-only calculation of the next version. Expect `"0.1.12"`.

```sh
printf '%s\n' '{"floor":"0.1.2","latest":"0.1.11"}' | chrono-host-release template-next-version-v1
```

## Develop and retain results

After [setup](.chrono-harness/USAGE.md), run `mise exec -- ./check.sh` at the root. The mise configuration pins Verus. Changes select checks for release recipes and consumers.

The runner retains the local aggregate report, prepared inputs and original execution records for 24 hours. Once the last successful report expires and readers and handoffs finish, template maintenance drops its references. Later passes reclaim originals. Native checks inspect compiled libraries and dependency lists for both proof groups in `release-proofs/`. Checks hold a worktree lease throughout. Worktree maintenance needs an exclusive lease to reclaim those files and `native-check/`. Copy long-lived results outside the checkout within the window. Owners must verify and transfer existing unregistered directories before explicit adoption.

Run `mise run harness-maintain-checks` for check results and `mise exec -- chrono-worktree maintain` for worktree outputs.

Install the host-selected `chrono-judge-registration` on PATH. Release recipes read registered methods from `execution-methods`. Preview reads registration bytes at the pinned commit and obtains test ownership from `test-owners`. Both subprocesses use the host-selected `chrono-harness` directory as PATH to invoke the same runner.

The two queries negotiate private files through the pinned `chrono-bulk` library. Use Registration with matching support before sending large payloads. Each direction stays inline below 64 MiB. A request of exactly 64 MiB uses a file. Larger projects documents exceed the Registration input limit. Replies can use a verified file up to 256 MiB. A process failure or an invalid receipt stops the query without replay.

The native release frontend uses `chrono-host-bootstrap` on PATH with `original-report-v1` to accept build originals. Use a Bootstrap release that supports verified files for large reports. Both directions switch to a file at 64 MiB and accept up to 256 MiB. [Setup](.chrono-harness/USAGE.md) records the selected version and both platform digests. Export reads registered build reports and operation streams at the host root. Historical verification supplies the producer with the original commit and tree. Release reads recipes and workflows directly from the host’s fixed Git tree.

Cargo needs only this repository’s source and locked third-party dependencies. At runtime the registered `chrono-harness` supplies live output, execution identity, timeouts and terminal state through `observed-command-v1`. Each release unit retains both streams and receipts in its own output directory.

## Check dependencies and tags

Copier read-only jobs run `chrono-host-release classify-compatible-update` with the PR in `GITHUB_EVENT_PATH`, Dependabot metadata in `UPDATES` and `GITHUB_REPOSITORY`. Read-only gh queries the event head commit within 30 seconds. A stable same-major update to one direct dependency must pass signature, message, directory and file checks before appending `eligible=true` to `GITHUB_OUTPUT`. Ineligible updates emit a notice. Both outcomes exit 0. Input, request or output failures exit 1. The command neither checks out the PR nor requests a merge.

Tag workflows run `chrono-host-release check-pushed-tag TAG --prerelease`. Stable tags passing the main check print `false`. Preview tags passing the dev history check print `true`. Rejection exits 2 with stderr and empty stdout. Omit `--prerelease` for an exit-code-only decision.

`chrono-host-release source-tag-history OWNER/REPO BRANCH TAG_PREFIX` emits the newest matching release source on a protected branch’s first-parent chain. Each source is a lowercase Git SHA-1 from a lightweight tag named `TAG_PREFIX<SHA>` pointing to that commit. The reader examines the candidate and writes a newline to stdin to request the next older source. Closing stdin finishes discovery and releases the temporary Git repository. An empty result succeeds. Tag identity, branch protection and Git or API failures exit nonzero.

`chrono-host-release release-document OWNER/REPO TAG BUDGET_MILLISECONDS` reads the original GitHub release JSON for a tag. HTTP 404 returns JSON null. It runs the installed `gh` with the host credentials through Chrono Harness and bounds each request by 120 seconds and the remaining total budget. Rate-limited 403 and 429 responses use Retry-After and exhausted quota reset headers. The reader makes at most eight attempts. A different tag, a permissions error, a transport failure or an exhausted budget exits nonzero.

## Select and install versions

Pass stdin JSON to `resolve-install-v1` on each install. Supply `repository`, `selector` (stable, preview or an exact tag), actual `assets` names for linux-x64 and macos-arm64 and `releases`, the original REST Release array across all pages. Success returns `tag`, `version` and each platform’s `url` and `checksum`.

Channels require public releases outside draft state with a GitHub prerelease flag consistent with SemVer. Preview selects the most recently published prerelease by GitHub UTC time, resolving same-second ties by SemVer. Stable selects the highest stable version, resolving equal precedence by publication time. Both break remaining ties by tag text. Missing required assets, uploaded state, correct URL or SHA-256 on the selected version cause exit 2.

For a disposable mise configuration use `resolve-install-v1 --fresh-mise-tool`. It sends `Cache-Control: no-cache` to the checked GitHub release endpoint and adds the current Unix second to the download query. Check each platform against its actual GitHub asset SHA-256. Use `--mise-tool` for canonical URLs suitable for registration or persistence.

For every page, create an install-specific temporary directory and choose an absent child. Run `chrono-host-release resolve-install-v1 --download-pages OWNER/REPO DIRECTORY`. Curl fetches each page. Publish numbered `*.json` and matching `*.headers` only after a valid final response. Success exits 0. Download failures propagate curl status. Invalid responses and existing destinations exit 2. Reuse the directory within that install and clean it up on completion.

Downloads use the first nonempty `GITHUB_TOKEN`, `GH_TOKEN` or login returned by `gh auth token --hostname github.com`. Public access works anonymously without gh or a login. Pass authorization headers only to curl through stdin, request only api.github.com and follow no redirects. Report authorized request failures directly without anonymous fallback. Reading local pages never queries login credentials.

Shell installers can run `chrono-host-release resolve-install-v1 --mise-tool COMMAND OWNER/REPO SELECTOR LINUX_ASSET MACOS_ASSET PAGE_FILE...`. Each file contains one original JSON page array. After reading all pages, stdout provides a mise TOML tool entry. Pass raw curl headers to `resolve-install-v1 --page-state HEADERS`. A final HTTP 200 with GitHub Link `rel="next"` prints `next`, and the last page prints `done`. Missing or incomplete headers and malformed links exit 2. Fetch all pages and use URLs and digests from that same response set.

## Verify a run and promote a preview

Template producers dispatch `workflow_dispatch` from dev with one input, `preview`, set to a public preview tag from this repository such as `v1.2.3-alpha.15`. The publisher checks that commit’s successful CI, version, preview assets and fast-forward relationship to main. The stable plan outputs mode, sha, tag and preview. The release job reads PREVIEW and checks preview bytes and SHA256SUMS before promotion. Consumers choose when to upgrade.

Optional GitHub recipes use two read-only checks. Each reads one JSON object from stdin, exits 0 on acceptance or reports the reason on stderr and exits 2.

- `template-run-v1` accepts `repository`, `branch`, `workflow` (filename), `sha` and the original GitHub `run`. It checks both repository identities, workflow, branch, commit and success. Push runs qualify. For `pages.yml`, scheduled runs also qualify. Use exactly one complete command argument. GitHub defines run fields. Serde passes absent or non-string run fields as missing to the eight-field proof. Error conversion uses the last string separator, UTF-8 boundaries and litrs member-name decoding. Only original duplicate key reports retain the member name and position under the proved classification. Read the original status and diagnostic.
- `template-acceptance-v1` accepts `sha`, `required_jobs`, `step` and the GitHub `jobs` array for the exact run and attempt. Every required job must succeed at the commit and the named step must succeed at least once. The caller supplies original records for that attempt. For exact duplicate job names, select the last matching element in GitHub order. Build origins use the same rule.

To recover from ordinary Dependabot PR checks, provide landing workflow `id`, `attempt`, `event`, `jobs`, `pr_check_run`, `pr_check_attempt` and three GitHub originals under `landing`. Obtain `pr_check`, `pull_request` and `commit` from the upstream run attempt, PR details and merge commit respectively. Match the PR head to the second parent, then read the completed `.github/workflows/dependency-landing.yml` run titled `PR check RUN/ATTEMPT` and verify both successful jobs for the selected commit. Preview and stable promotion share this path. CodeQL uses `codeql_run` and `codeql_attempt`. [Sources and consumers](https://github.com/chrono-harness/chrono-harness-host-release/issues/147)

The planner passes GitHub evidence to `template-promotion-v1`.

| kind | Input | JSON result |
| --- | --- | --- |
| `contains` | Original base...head `comparison` | null when head contains base |
| `candidate` | Last stable...candidate `comparison` | true if already covered, false if eligible to proceed, error for divergence or unknown state |
| `explicit` | Planned `tag` and matching `release` | true for public stable, false for draft or preview, error for wrong identity or missing fields |
| `adopted` | `checked_main` (null for manual promotion), preview commit `selected`, `tag`, `version`, `repository`, `workflow`, source check `origin`, selected...dev `development` and main...selected `main` | null when that source check permits promotion of the selected public preview |

Read the commit at the pinned tag and verify the public preview and assets with `template-release-v1`. GitHub compares head relative to base. Promotion checks the successful dev push’s repository, workflow, commit, actual positive run number and canonical decimal sequence in the preview tag. GitHub supplies the original observations. Updating main still requires a non-forced fast-forward.

## Recipe command reference

- `template-consumer-pin-v1` resolves a landed downstream configuration to JSON `[tag, checksums]`. Copier inputs are `kind="copier"`, `repository`, `version`, `rolling` and parsed `answers`. Source template checksums are null. Binary inputs are `kind="binary"`, `repository`, `version`, `binary` and the mise `tool` object. Results include full Linux x86_64 and macOS arm64 asset names and SHA-256 values. Read YAML or TOML at the selected consumer commit and use the returned tag and checksums to check the public release.
- `template-binary-origins-v1` reads both platform observations on stdin. It records provenance from the fixed check, source SHA, release run and attempt, build and upload steps, artifact ID and archive, and file SHA-256. Retries may reuse earlier successful platform jobs from that same run. The publishing adapter reads GitHub, downloads and hashes files.
- `template-latest-stable-v1` reads the combined array of all release pages and returns a canonical stable tag such as `"v1.10.0"` or null. It needs only tag_name, draft, prerelease and published_at. Compare three canonical decimal components. The adapter fetches all pages and checks the selected Git tag’s commit.
- `template-next-version-v1` maps `{"floor":"0.1.2","latest":"0.1.11"}` to `"0.1.12"`. Pass `latest: null` for the first release. Otherwise select the greater of the floor and the next stable patch. The three canonical SemVer decimal components have no digit limit.
- `template-publication-v1` checks preview draft notes. Pass `kind="notes"`, the original `release` object and the expected string in `expected`. JSON true requires an original string body matching in full. Update the draft accordingly and recheck provenance after uploading assets.
- Hosts retaining Cargo release scripts can call `chrono-host-release build-template-binary --script "$0" MANIFEST BINARY "$platform" "$destination"` after argument checks. It runs Cargo, `$CARGO_TARGET_DIR/release/BINARY --help` and cp in order, preserving cwd and standard streams. Supply the destination directory. Errors keep the original script lines 5, 6 and 7 and the first failure status.

## Publish and verify assets

Run `chrono-host-release publish-assets REPOSITORY TAG TARGET ASSET... -- VALIDATOR ... '{dir}' ...` for content-addressed resources. The basename of each input becomes its asset name. Download to a temporary directory by GitHub asset ID and check size and SHA-256. The publisher replaces the validator’s single `{dir}` argument with that directory. Supply a read-only domain validator and pass identifiers such as the manifest digest in its other arguments.

New drafts bind to the commit resolved from TARGET. Append only missing named assets to an existing compatible draft. A public release with the same tag can be reused across subsequent source commits. The validator reads complete downloads. After exit 0, the publisher checks the inventory again and reads final public state. Success prints `published TAG` or `reused TAG`. Failed drafts remain available for a retry with identical inputs. GitHub provides observations and the validator interprets the content. [Publication contract](https://github.com/chrono-harness/chrono-harness-host-release/issues/158)

Use `chrono-host-release update-release-page OWNER/REPO TAG TITLE INTRO_LINE` to read a public release. Prepend the introduction only when the full line is missing. Separate a nonempty original body by two newlines. An up-to-date title and introduction succeed immediately. Otherwise update the title and full body by observed release ID with `make_latest: "false"`. Success leaves stdout empty. GitHub failures keep their exit status. Input or identity errors exit 1.

Pass `chrono-host-release match-release-assets` a stdin object with `expected` entries containing name, size and lowercase hexadecimal sha256 and the complete paginated GitHub `assets` for that release. Stdout contains a name-sorted JSON array of uploaded assets matching name, bytes and digest. Empty input inventories produce an empty array. Invalid pins or duplicate names in either list exit 2.

After download, run `chrono-host-release verify-release-readback NAME SHA256 PATH` with the matching asset JSON on stdin. The publisher supplies the file and metadata from the same release. The command reads the file once, checks requested name and digest, upload state, asset size and digest. Success prints the file SHA-256 and newline. Read failures and mismatches exit 2 with empty stdout.

## Clean up temporary publications

Add `--events PATH` before REPOSITORY to use a fresh job-protected JSONL file. Write `draft-create-requested` before the request and `draft-created` with positive `release_id` only when GitHub confirms a matching tag and target commit. Existing drafts, public releases and objects rediscovered after a lost response have no recorded creation ownership. After domain validation a newly created draft can receive an annotated tag. Write `tag-created` and `ref_oid` only after GitHub confirms ref creation. Each event includes repository, tag and target_commit and reaches disk before the next stage.

Protected qualification jobs may run `publish-assets --events PATH --branch-target-output "$GITHUB_OUTPUT" REPOSITORY TAG BRANCH ASSET... -- VALIDATOR ...`. Once assets are ready, resolve the exact branch ref and commit object. Append `target_commit` to the existing step output before creating the draft at that commit. Later steps use that value to clean up owned objects. Public release reuse emits no target and establishes no ownership.

For a dedicated prefix with one writer run `chrono-host-release cleanup-created-assets EVENTS REPOSITORY EXPECTED_TAG_PREFIX TARGET_COMMIT`. Pass the same protected events file, independently determined repository, prefix and full commit OID. Cleanup checks the confirmed release ID, actual `PREFIX-suffix` tag and target. With a confirmed tag receipt, also check the annotated tag object and release ID before deleting the ref with an exact Git OID lease. Preserve pre-existing or moved refs, replaced releases and objects created without a persisted confirmation. Empty or absent files, intent alone and repeated cleanup can succeed. GitHub deletes releases and Git deletes refs separately.

Dispatch [Qualify temporary publication](.github/workflows/qualify-publication.yml) manually on protected dev. The ordinary job token publishes a digest-pinned Linux artifact, fetches it from the public release with authentication and checks its digest. Each run cleans up using its own release ID, tag object and resolved publication commit. Logs retain creation receipts, download digest and cleanup results.

## Synchronize milestones and failure issues

Run `chrono-host-release sync-release-issue OWNER/REPO RUN_ID` on release completion with `workflow_run.id` and a gh token granting actions:read and issues:write for that repository. Read the run’s latest attempt and all pages of labeled issues to create, reopen or close the corresponding incident. Keep concurrency grouped by run ID. English is the default. Set `CHRONO_ROADMAP_LANGUAGE=zh-CN` for Chinese. Success exits 0. Errors go to stderr and exit 2.

Run `chrono-host-release sync-roadmap OWNER/REPO PLAN_FILE EVENT_TAG` to align milestones with the current plan. Pass an empty event tag outside release events. Hosts without a plan file use published releases. Read all pages of releases, milestones and eligible issues and apply assignments and milestone changes with host issue write permission. Preserve existing concurrency groups. The same language setting controls release descriptions. Success exits 0. Read or write failures exit 2.

The original Node adapter starts `chrono-host-release roadmap-client-v1` with one JSON object per line on stdin and stdout. The first request includes operation, repo and either plan and event_tag for milestones or run_id for release issues. Rust sends namespace, method, params and paginate per call. Keep originals named by result_ref and append to saved arrays named by append_result_to. Return `{"data":...}` or `{"error":{"status":...}}` and retain original exceptions. Accept `{"done":true}` with exit 0. Rethrow on `{"rejected":true}` with exit 2. A failed decision returns failed_command and error including the original message, status and output fields, with diagnostics on stderr and exit 2.

The optional issue-roadmap workflow uses `chrono-host-release roadmap-v1` with one JSON value per stream. Stop writing on invalid input and exit 2. The workflow reads original GitHub pages and applies decisions through the original API.

| operation | Other input | Output |
| --- | --- | --- |
| `published` | releases with draft and published_at | Zero-based indexes of public entries with timestamps |
| `release-selection` | GitHub-ordered releases with tag_name, draft, prerelease, published_at, optional event_tag and milestones titles | Selected tag and original final/preview indexes per title or null. Prefer the event tag. Keep the first latest publication and first same-prefix preview on time ties, and last same-name stable release. Use GitHub UTC times and skip missing dates. |
| `rolling-plan` | Original plan or null | Check three canonical decimal components. Only Copier next_patch returns true for rolling versions. |
| `release-selection` with reconcile true | Same inputs plus plan target or null | ensure lists titles in plan and release order, refresh maps canonical milestones to public release indexes, destination receives unassigned issues |
| `milestone-update` | release-block input plus state, final_release and open_issues | Full description and state if changed, otherwise null |
| `recovery-body` | original and nonempty recovery text | Original if already present, otherwise append after two newlines |
| `unassigned` | issues with number, state, pull_request and milestone | Assignable open issue numbers |
| `milestone` | Boolean final_release and nonnegative open_issues | "closed" or "open" |
| `release-block` | milestone number, complete original and release display lines | Replace the first marked pair or append when absent. A single marker or reversed first pair exits 2. |
| `release-run` | Workflow status and conclusion | Whether to look up previous issues for the run |
| `release-issue` | status, conclusion, run_id and original release-failure issues | action (none, close, reopen or create) and issue number or null |

Retries reuse the run ID. Recovery closes only open issues created by github-actions[bot] whose body starts with that run’s marker. A later failure can reopen the same issue. Issues closed by users as `not_planned` remain closed.

## Troubleshoot and consult the specification

For usage errors check the command and argument count. On read failure keep stderr and check the repository, tag, run ID and attempt. On a digest conflict preserve the draft and reread the entire asset inventory and original digest for that release. Without creation evidence retain the resource.

Update behavior, acceptance and prerequisites in the implementation PR. Run `mise exec -- chrono-spec list host-release` at the entry repository to browse indexed requirements. See the [authoritative catalog](spec/catalog.json) and [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).
