//! Read the selected GitHub run and its expected identity from the publisher.
#[cfg(verus_keep_ghost)]
use super::same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::same_text;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn landing_event(branch: &str, event: &str, run: u64, attempt: u64, upstream: u64, upstream_attempt: u64) -> (ok: bool)
    ensures ok == (branch@ == "dev"@ && (event@ == "workflow_run"@ || event@ == "workflow_dispatch"@)
        && run > 0 && attempt > 0 && upstream > 0 && upstream_attempt > 0),
{
    same_text(branch, "dev") && (same_text(event, "workflow_run") || same_text(event, "workflow_dispatch"))
        && run > 0 && attempt > 0 && upstream > 0 && upstream_attempt > 0
}

/// Each call records exactly one observation at the requested page.
pub trait InstallPageReader<E> {
    spec fn history(&self) -> Seq<(u64, Result<bool, E>)>;
    fn read(&mut self, page: u64) -> (response: Result<bool, E>)
        ensures final(self).history() == old(self).history().push((page, response));
}

pub enum PageEnd<E> { Complete, Failed(E), Exhausted }

/// Every preceding page had a next link. The last response decides the outcome.
pub fn collect_install_pages<E, R: InstallPageReader<E>>(reader: &mut R) -> (end: PageEnd<E>)
    ensures ({
        let start = old(reader).history().len() as int;
        let h = final(reader).history();
        &&& h.len() > start
        &&& h.take(start) == old(reader).history()
        &&& forall|i: int| start <= i < h.len() ==> (#[trigger] h[i]).0 == i - start + 1
        &&& forall|i: int| start <= i < h.len() - 1 ==> (#[trigger] h[i]).1 == Ok::<bool,E>(true)
        &&& match end {
            PageEnd::Complete => h.last().1 == Ok::<bool,E>(false),
            PageEnd::Failed(e) => h.last().1 == Err::<bool,E>(e),
            PageEnd::Exhausted => h.last().1 == Ok::<bool,E>(true) && h.last().0 == u64::MAX,
        }
    }),
{
    let ghost start = reader.history().len() as int;
    let mut page: u64 = 1;
    loop
        invariant
            start == old(reader).history().len(),
            1 <= page,
            page == reader.history().len() - start + 1,
            reader.history().take(start) == old(reader).history(),
            forall|i: int| start <= i < reader.history().len() ==> (#[trigger] reader.history()[i]).0 == i - start + 1,
            forall|i: int| start <= i < reader.history().len() ==> (#[trigger] reader.history()[i]).1 == Ok::<bool,E>(true),
        decreases u64::MAX - page,
    {
        let ghost before = reader.history();
        let result = reader.read(page);
        assert(reader.history().take(start) =~= before.take(start));
        match result {
            Err(e) => return PageEnd::Failed(e),
            Ok(false) => return PageEnd::Complete,
            Ok(true) if page == u64::MAX => return PageEnd::Exhausted,
            Ok(true) => page += 1,
        }
    }
}

pub fn merged_pr_head(head: &str, checked: &str, first: &str, second: &str) -> (ok: bool)
    ensures ok == (head@ == checked@ && head@ == second@ && first@ != second@),
{
    same_text(head, checked) && same_text(head, second) && !same_text(first, second)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_recipe::delivery::{
    ConsumerAcceptance, JobEvidence, acceptance_job, consumer_acceptance, landed_run,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::io::Read;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    repository: String,
    workflow: String,
    branch: String,
    sha: String,
    run: Value,
    landing: Option<Landing>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Acceptance {
    sha: String,
    required_jobs: Vec<String>,
    step: String,
    jobs: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
fn read<T: serde::de::DeserializeOwned>(mut input: impl Read) -> Result<T, String> {
    let mut bytes = Vec::new();
    input.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    serde_json::from_value(crate::codec::json(&bytes)?).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Landing {
    id: u64,
    attempt: u64,
    event: String,
    jobs: Vec<Value>,
    #[serde(flatten)]
    source: LandingSource,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum LandingSource {
    CodeQl {
        codeql_run: u64,
        codeql_attempt: u64,
    },
    PullCheck {
        pr_check_run: u64,
        pr_check_attempt: u64,
        pr_check: Value,
        pull_request: Value,
        commit: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
impl Landing {
    fn verify(
        &self,
        run: &Value,
        repository: &str,
        workflow: &str,
        branch: &str,
        selected: &str,
    ) -> Result<(), String> {
        use crate::verified_recipe::delivery::{number_fields, text_fields, valid_release_oid};
        let wrapper = run["head_sha"].as_str().ok_or("missing wrapper SHA")?;
        let check_path = format!(".github/workflows/{workflow}");
        let (upstream, upstream_attempt, title, path) = match &self.source {
            LandingSource::CodeQl {
                codeql_run,
                codeql_attempt,
            } => (
                *codeql_run,
                *codeql_attempt,
                format!("CodeQL {codeql_run}/{codeql_attempt}"),
                check_path.as_str(),
            ),
            LandingSource::PullCheck {
                pr_check_run,
                pr_check_attempt,
                pr_check,
                pull_request,
                commit,
            } => {
                if self.event != "workflow_run"
                    || !number_fields(&[
                        (pr_check["id"].as_u64(), *pr_check_run),
                        (pr_check["run_attempt"].as_u64(), *pr_check_attempt),
                    ])
                {
                    return Err("different PR check attempt or wrapper event".into());
                }
                verify_pull_check(
                    pr_check,
                    pull_request,
                    commit,
                    repository,
                    &check_path,
                    branch,
                    selected,
                )?;
                (
                    *pr_check_run,
                    *pr_check_attempt,
                    format!("PR check {pr_check_run}/{pr_check_attempt}"),
                    ".github/workflows/dependency-landing.yml",
                )
            }
        };
        if !landing_event(
            branch,
            &self.event,
            self.id,
            self.attempt,
            upstream,
            upstream_attempt,
        ) || !valid_release_oid(wrapper.as_bytes())
            || !valid_release_oid(selected.as_bytes())
            || !number_fields(&[
                (run["id"].as_u64(), self.id),
                (run["run_attempt"].as_u64(), self.attempt),
            ])
            || !text_fields(&[
                (run["repository"]["full_name"].as_str(), repository),
                (run["head_repository"]["full_name"].as_str(), repository),
                (run["path"].as_str(), path),
                (run["head_branch"].as_str(), branch),
                (run["display_title"].as_str(), &title),
                (run["event"].as_str(), &self.event),
                (run["status"].as_str(), "completed"),
                (run["conclusion"].as_str(), "success"),
            ])
        {
            return Err("different or incomplete dependency landing run".into());
        }
        let check = format!("Check landed {selected}");
        for (name, step) in [
            ("Select landed dependency", "Select the landed commit"),
            (check.as_str(), "Check the landed commit"),
        ] {
            let mut rows = self
                .jobs
                .iter()
                .filter(|job| job["name"].as_str() == Some(name));
            let job = rows
                .next()
                .ok_or_else(|| format!("missing landing job {name}"))?;
            if rows.next().is_some()
                || job["status"] != "completed"
                || !number_fields(&[
                    (job["run_id"].as_u64(), self.id),
                    (job["run_attempt"].as_u64(), self.attempt),
                ])
                || !job_evidence(job).exercised(name, wrapper, step)
            {
                return Err(format!(
                    "ambiguous or unsuccessful landing job {name} in selected attempt"
                ));
            }
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn verify_pull_check(
    check: &Value,
    pr: &Value,
    commit: &Value,
    repository: &str,
    path: &str,
    branch: &str,
    selected: &str,
) -> Result<(), String> {
    use crate::verified_recipe::delivery::{positive, text_fields, valid_release_oid};
    let head = pr["head"]["sha"].as_str().ok_or("missing PR head")?;
    let checked = check["head_sha"].as_str().ok_or("missing PR check head")?;
    let topic = pr["head"]["ref"].as_str().ok_or("missing PR branch")?;
    let parents = commit["parents"]
        .as_array()
        .ok_or("missing merge parents")?;
    let [first, second] = parents.as_slice() else {
        return Err("dependency merge must have two parents".into());
    };
    let first = first["sha"].as_str().ok_or("missing first parent")?;
    let second = second["sha"].as_str().ok_or("missing second parent")?;
    if !valid_release_oid(first.as_bytes())
        || !valid_release_oid(second.as_bytes())
        || !merged_pr_head(head, checked, first, second)
        || !positive(pr["number"].as_u64())
        || !positive(check["run_number"].as_u64())
        || pr["merged"].as_bool() != Some(true)
        || pr["merged_at"].as_str().is_none_or(str::is_empty)
        || !topic.starts_with("dependabot/")
        || !text_fields(&[
            (check["event"].as_str(), "pull_request"),
            (check["status"].as_str(), "completed"),
            (check["conclusion"].as_str(), "success"),
            (check["path"].as_str(), path),
            (check["repository"]["full_name"].as_str(), repository),
            (check["head_repository"]["full_name"].as_str(), repository),
            (check["head_branch"].as_str(), topic),
            (pr["head"]["repo"]["full_name"].as_str(), repository),
            (pr["base"]["repo"]["full_name"].as_str(), repository),
            (pr["base"]["ref"].as_str(), branch),
            (pr["user"]["login"].as_str(), "dependabot[bot]"),
            (pr["merged_by"]["login"].as_str(), "github-actions[bot]"),
            (
                pr["auto_merge"]["enabled_by"]["login"].as_str(),
                "github-actions[bot]",
            ),
            (pr["merge_commit_sha"].as_str(), selected),
            (commit["sha"].as_str(), selected),
        ])
    {
        return Err("PR check does not bind the selected dependency merge".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub fn check(input: impl Read) -> Result<(), String> {
    let request: Request = read(input)?;
    verify_check(
        &request.run,
        &request.repository,
        &request.workflow,
        &request.branch,
        &request.sha,
        request.landing.as_ref(),
    )
}

#[cfg(not(verus_keep_ghost))]
fn verify_check(
    run: &Value,
    repository: &str,
    workflow: &str,
    branch: &str,
    sha: &str,
    landing: Option<&Landing>,
) -> Result<(), String> {
    if let Some(binding) = landing {
        return binding.verify(run, repository, workflow, branch, sha);
    }
    let fields = [
        run["repository"]["full_name"].as_str(),
        run["head_repository"]["full_name"].as_str(),
        run["path"].as_str(),
        run["head_branch"].as_str(),
        run["head_sha"].as_str(),
        run["event"].as_str(),
        run["status"].as_str(),
        run["conclusion"].as_str(),
    ];
    let workflow_path = format!(".github/workflows/{workflow}");
    if landed_run(&fields, repository, &workflow_path, branch, sha) {
        Ok(())
    } else {
        Err(format!(
            "unexpected GitHub run for {} on {} at {}",
            workflow_path, branch, sha
        ))
    }
}

#[cfg(not(verus_keep_ghost))]
fn row_names(rows: &[Value]) -> Vec<Option<&str>> {
    rows.iter().map(|row| row["name"].as_str()).collect()
}

#[cfg(not(verus_keep_ghost))]
fn job_evidence(job: &Value) -> JobEvidence<'_> {
    let steps: Vec<_> = job["steps"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|step| (step["name"].as_str(), step["conclusion"].as_str()))
        .collect();
    JobEvidence {
        name: job["name"].as_str(),
        conclusion: job["conclusion"].as_str(),
        head: job["head_sha"].as_str(),
        steps,
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn acceptance(input: impl Read) -> Result<(), String> {
    let request: Acceptance = read(input)?;
    let required: Vec<_> = request.required_jobs.iter().map(String::as_str).collect();
    let names = row_names(&request.jobs);
    match consumer_acceptance(&required, &names, &request.sha, &request.step, |i| {
        job_evidence(&request.jobs[i])
    }) {
        ConsumerAcceptance::Accepted => Ok(()),
        ConsumerAcceptance::Undeclared => Err("missing consumer acceptance obligations".into()),
        ConsumerAcceptance::Missing(i) => {
            Err(format!("missing successful consumer on {}", required[i]))
        }
        ConsumerAcceptance::Unexercised(i) => {
            Err(format!("missing exercised product on {}", required[i]))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VersionPlan {
    floor: String,
    latest: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
fn components(core: &str) -> Result<[&[u8]; 3], String> {
    let parts: Vec<_> = core.split('.').collect();
    if !crate::verified_recipe::delivery::version_numbers(&parts) {
        return Err(format!("invalid release version {core}"));
    }
    Ok([
        parts[0].as_bytes(),
        parts[1].as_bytes(),
        parts[2].as_bytes(),
    ])
}

#[cfg(not(verus_keep_ghost))]
pub fn next_version(input: impl Read) -> Result<String, String> {
    let request: VersionPlan = read(input)?;
    next_version_from(request.floor, request.latest.as_deref())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn next_version_from(
    floor_text: String,
    latest: Option<&str>,
) -> Result<String, String> {
    use crate::verified_recipe::version_order;
    let floor = components(&floor_text)?;
    let Some(version) = latest else {
        return Ok(floor_text);
    };
    let latest = components(version)?;
    if version_order::above(floor, latest) {
        return Ok(floor_text);
    }
    let digits = version_order::increment(latest[2]);
    let patch = std::str::from_utf8(&digits).map_err(|e| e.to_string())?;
    let (prefix, _) = version.rsplit_once('.').ok_or("invalid release version")?;
    Ok(format!("{prefix}.{patch}"))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Release {
    tag: String,
    draft: bool,
    prerelease: bool,
    assets: std::collections::BTreeMap<String, Option<String>>,
    release: Value,
}

#[cfg(not(verus_keep_ghost))]
pub fn release(input: impl Read) -> Result<(), String> {
    use crate::verified_recipe::delivery::{boolean_fields, release_assets, text_fields};
    let request: Release = read(input)?;
    let release = request.release;
    if !text_fields(&[(release["tag_name"].as_str(), &request.tag)])
        || !boolean_fields(&[
            (release["draft"].as_bool(), request.draft),
            (release["prerelease"].as_bool(), request.prerelease),
        ])
    {
        return Err("unexpected release tag, draft or prerelease status".into());
    }
    let mut actual: Vec<_> = release["assets"]
        .as_array()
        .ok_or("missing release assets array")?
        .iter()
        .map(crate::publication::observed_asset)
        .collect();
    actual.sort_unstable_by_key(|row| row.0);
    let expected = request
        .assets
        .iter()
        .map(|(name, pin)| {
            let digest = pin
                .as_deref()
                .map(|s| s.strip_prefix("sha256:").ok_or("expected a sha256 pin"))
                .transpose()?;
            Ok((name.as_str(), digest))
        })
        .collect::<Result<Vec<_>, String>>()?;
    if release_assets(&expected, &actual) {
        Ok(())
    } else {
        Err("release assets differ in names, upload state or checksums".into())
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ReleaseRow {
    tag_name: String,
    draft: bool,
    prerelease: bool,
    published_at: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
pub fn latest_stable(input: impl Read) -> Result<Option<String>, String> {
    let rows = read(input)?;
    latest_stable_rows(&rows)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn latest_stable_rows(input: &serde_json::Value) -> Result<Option<String>, String> {
    use serde::Deserialize;
    let rows = Vec::<ReleaseRow>::deserialize(input).map_err(|e| e.to_string())?;
    Ok(latest_stable_from(rows.iter().map(|row| {
        (
            row.tag_name.as_str(),
            row.draft,
            row.prerelease,
            row.published_at.as_deref(),
        )
    }))
    .map(str::to_owned))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn latest_stable_from<'a>(
    rows: impl Iterator<Item = (&'a str, bool, bool, Option<&'a str>)>,
) -> Option<&'a str> {
    use crate::verified_recipe::version_order;
    let (tags, keys): (Vec<_>, Vec<_>) = rows
        .map(|(tag, draft, prerelease, date)| {
            let parts: Vec<_> = tag.strip_prefix('v').unwrap_or("").split('.').collect();
            (
                tag,
                version_order::stable_key(tag, &parts, draft, prerelease, date.unwrap_or("")),
            )
        })
        .unzip();
    version_order::latest_stable(&keys).map(|index| tags[index])
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InstallAssets {
    #[serde(rename = "linux-x64")]
    linux: String,
    #[serde(rename = "macos-arm64")]
    macos: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InstallRequest {
    repository: String,
    selector: String,
    assets: InstallAssets,
    releases: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
/// Core numbers reuse the release planner's unbounded decimal ordering. The
/// SemVer library validates and compares prerelease identifiers and metadata.
struct InstallVersion<'a> {
    core: [&'a [u8]; 3],
    pre: semver::Prerelease,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> InstallVersion<'a> {
    fn from_tag(tag: &'a str) -> Option<Self> {
        let version = tag.strip_prefix('v')?;
        let version = if let Some((raw, build)) = version.split_once('+') {
            if build.is_empty() {
                return None;
            }
            semver::BuildMetadata::new(build).ok()?;
            raw
        } else {
            version
        };
        let (core, pre) = match version.split_once('-') {
            Some((_, "")) => return None,
            Some((core, suffix)) => (core, semver::Prerelease::new(suffix).ok()?),
            None => (version, semver::Prerelease::EMPTY),
        };
        Some(Self {
            core: components(core).ok()?,
            pre,
        })
    }

    fn compare(&self, other: &Self) -> std::cmp::Ordering {
        use crate::verified_recipe::version_order::above;
        use std::cmp::Ordering;
        if above(self.core, other.core) {
            Ordering::Greater
        } else if above(other.core, self.core) {
            Ordering::Less
        } else {
            self.pre.cmp(&other.pre)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn install_release<'a>(selector: &str, releases: &'a [Value]) -> Result<&'a Value, String> {
    use crate::verified_recipe::{roadmap::published, version_order::install_channel};
    let preview = match selector {
        "stable" => false,
        "preview" => true,
        tag => {
            let rows: Vec<_> = releases
                .iter()
                .map(|r| {
                    (
                        r["draft"].as_bool(),
                        r["published_at"].as_str(),
                        r["tag_name"].as_str(),
                    )
                })
                .collect();
            return crate::verified_recipe::version_order::exact_install(&rows, tag)
                .map(|index| &releases[index])
                .ok_or_else(|| format!("no published release with exact tag {tag}"));
        }
    };
    let public =
        releases.iter().filter(
            |r| match (r["draft"].as_bool(), r["published_at"].as_str()) {
                (Some(draft), Some(date)) => published(draft, date),
                _ => false,
            },
        );
    public
        .filter_map(|row| {
            let tag = row["tag_name"].as_str()?;
            let version = InstallVersion::from_tag(tag)?;
            if !install_channel(
                preview,
                row["prerelease"].as_bool()?,
                !version.pre.is_empty(),
            ) {
                return None;
            }
            Some((version, row["published_at"].as_str()?, tag, row))
        })
        .max_by(|(a, a_date, a_tag, _), (b, b_date, b_tag, _)| {
            crate::verified_recipe::version_order::install_precedence(
                preview,
                a_date.cmp(b_date),
                a.compare(b),
                a_tag.cmp(b_tag),
            )
        })
        .map(|(_, _, _, r)| r)
        .ok_or_else(|| format!("no published {selector} release"))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct InstallAsset<'a> {
    url: &'a str,
    checksum: &'a str,
}

#[cfg(not(verus_keep_ghost))]
fn install_asset<'a>(
    repository: &str,
    tag: &str,
    name: &str,
    assets: &'a [Value],
    names: &[Option<&str>],
) -> Result<InstallAsset<'a>, String> {
    use crate::verified_recipe::delivery::{NamedAsset, installation_asset, uploaded_download};
    let asset = match installation_asset(names, name) {
        NamedAsset::Found(index) => &assets[index],
        NamedAsset::Missing => return Err(format!("{tag}: missing asset {name}")),
        NamedAsset::Duplicate => return Err(format!("{tag}: duplicate asset {name}")),
    };
    let expected = format!("https://github.com/{repository}/releases/download/{tag}/{name}");
    let url = asset["browser_download_url"]
        .as_str()
        .ok_or_else(|| format!("{tag}: missing download URL for {name}"))?;
    let checksum = asset["digest"]
        .as_str()
        .ok_or_else(|| format!("{tag}: missing SHA-256 for {name}"))?;
    if !uploaded_download(
        asset["state"].as_str(),
        Some(url),
        &expected,
        checksum.strip_prefix("sha256:"),
    ) {
        return Err(format!("{tag}: invalid uploaded URL or SHA-256 for {name}"));
    }
    Ok(InstallAsset { url, checksum })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct InstallPlatforms<'a> {
    #[serde(rename = "linux-x64")]
    linux: InstallAsset<'a>,
    #[serde(rename = "macos-arm64")]
    macos: InstallAsset<'a>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct SelectedInstall<'a> {
    tag: &'a str,
    version: &'a str,
    platforms: InstallPlatforms<'a>,
}

#[cfg(not(verus_keep_ghost))]
fn resolve_request(request: &InstallRequest) -> Result<SelectedInstall<'_>, String> {
    let row = install_release(&request.selector, &request.releases)?;
    let tag = row["tag_name"].as_str().ok_or("missing release tag")?;
    let assets = row["assets"]
        .as_array()
        .ok_or("missing release assets array")?;
    let names = row_names(assets);
    let linux = install_asset(
        &request.repository,
        tag,
        &request.assets.linux,
        assets,
        &names,
    )?;
    let macos = install_asset(
        &request.repository,
        tag,
        &request.assets.macos,
        assets,
        &names,
    )?;
    Ok(SelectedInstall {
        tag,
        version: tag.strip_prefix('v').unwrap_or(tag),
        platforms: InstallPlatforms { linux, macos },
    })
}

#[cfg(not(verus_keep_ghost))]
pub fn resolve_install(input: impl Read) -> Result<Value, String> {
    let request: InstallRequest = read(input)?;
    serde_json::to_value(resolve_request(&request)?).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
/// Read curl's final response block. GitHub's release endpoint uses Link
/// entries of the form <url>; rel="next", with comma-separated entries.
pub fn release_page_state(headers: &str) -> Result<bool, String> {
    let start = headers.rfind("\nHTTP/").map_or(0, |i| i + 1);
    let mut lines = headers[start..].lines();
    let mut status = lines.next().unwrap_or_default().split_ascii_whitespace();
    if !matches!(
        status.next(),
        Some("HTTP/1.0" | "HTTP/1.1" | "HTTP/2" | "HTTP/3")
    ) || status.next() != Some("200")
    {
        return Err("expected HTTP 200 for the GitHub release page".into());
    }
    let mut relations = Vec::new();
    loop {
        let line = lines.next().ok_or("incomplete GitHub response headers")?;
        if line.is_empty() {
            break;
        }
        let (field, value) = line
            .split_once(':')
            .ok_or("invalid GitHub response field")?;
        if !field.eq_ignore_ascii_case("Link") {
            continue;
        }
        // GitHub emits <target>; rel="name" entries. Consume each complete
        // target first: a comma or semicolon may occur inside a URI.
        let mut entry = value.trim();
        loop {
            let (target, tail) = entry
                .strip_prefix('<')
                .and_then(|rest| rest.split_once('>'))
                .ok_or("invalid GitHub Link target")?;
            if target.is_empty() {
                return Err("empty GitHub Link target".into());
            }
            let (param, rest) = match tail.split_once(',') {
                Some((param, rest)) => (param, Some(rest.trim_start())),
                None => (tail, None),
            };
            let relation = param
                .trim()
                .strip_prefix(';')
                .map(str::trim)
                .and_then(|param| param.strip_prefix("rel=\""))
                .and_then(|value| value.strip_suffix('"'))
                .filter(|name| {
                    !name.is_empty() && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-')
                })
                .ok_or("invalid GitHub Link relation")?;
            relations.push(relation);
            match rest {
                Some(next_entry) => entry = next_entry,
                None => break,
            }
        }
    }
    if lines.next().is_some() {
        return Err("unexpected data following GitHub response headers".into());
    }
    Ok(crate::verified_recipe::version_order::next_release_page(
        &relations,
    ))
}

#[cfg(not(verus_keep_ghost))]
pub fn resolve_mise_tool(
    command: &str,
    repository: &str,
    selector: &str,
    linux: &str,
    macos: &str,
    pages: &[String],
) -> Result<String, String> {
    render_install_tool(command, repository, selector, linux, macos, pages, false)
}

#[cfg(not(verus_keep_ghost))]
pub fn render_install_tool(
    command: &str,
    repository: &str,
    selector: &str,
    linux: &str,
    macos: &str,
    pages: &[String],
    fresh_request: bool,
) -> Result<String, String> {
    if pages.is_empty() {
        return Err("expected at least one GitHub Release page".into());
    }
    if !crate::verified_recipe::delivery::name(command.as_bytes()) {
        return Err("invalid mise command name".into());
    }
    let mut releases = Vec::new();
    for page in pages {
        let file = std::fs::File::open(page).map_err(|e| format!("{page}: {e}"))?;
        releases.extend(read::<Vec<Value>>(file)?);
    }
    let request = InstallRequest {
        repository: repository.into(),
        selector: selector.into(),
        assets: InstallAssets {
            linux: linux.into(),
            macos: macos.into(),
        },
        releases,
    };
    let install = resolve_request(&request)?;
    // JSON basic string literals are also TOML basic strings for these GitHub fields.
    let quote = |s: &str| Value::String(s.to_owned()).to_string();
    let key = quote(&format!("http:{command}"));
    let mut toml = format!(
        "[tools.{key}]\nversion = {}\nbin = {}\n",
        quote(install.version),
        quote(command)
    );
    if fresh_request {
        toml.push_str("headers = { \"Cache-Control\" = \"no-cache\" }\n");
    }
    toml.push_str(&format!("[tools.{key}.platforms]\n"));
    for (platform, asset) in [
        ("linux-x64", install.platforms.linux),
        ("macos-arm64", install.platforms.macos),
    ] {
        toml.push_str(&format!(
            "{platform} = {{ url = {}, checksum = {} }}\n",
            quote(&if fresh_request {
                format!("{}?download={{{{ now() | date(format='%s') }}}}", asset.url)
            } else {
                asset.url.to_owned()
            }),
            quote(asset.checksum)
        ));
    }
    Ok(toml)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Promotion {
    #[serde(rename = "version-policy")]
    VersionPolicy {
        config: Value,
    },
    Tag {
        tag: String,
        refs: Vec<Value>,
    },
    Event {
        repository: String,
        event_name: String,
        event: Value,
    },
    Contains {
        comparison: Value,
    },
    Candidate {
        comparison: Value,
    },
    Explicit {
        tag: String,
        release: Value,
    },
    Adopted {
        checked_main: Option<String>,
        selected: String,
        tag: String,
        version: String,
        repository: String,
        workflow: String,
        origin: Value,
        landing: Option<Landing>,
        development: Value,
        main: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
pub fn promotion(input: impl Read) -> Result<Value, String> {
    use crate::verified_recipe::delivery as policy;
    match read(input)? {
        Promotion::VersionPolicy { config } => {
            let field = config.get("version_policy");
            match policy::version_policy(
                config["kind"].as_str(),
                field.is_some(),
                field.and_then(Value::as_str),
            ) {
                policy::VersionPolicy::Explicit => Ok(Value::Bool(false)),
                policy::VersionPolicy::NextPatch => Ok(Value::Bool(true)),
                policy::VersionPolicy::Unknown => Err("unsupported version policy".into()),
                policy::VersionPolicy::WrongProduct => {
                    Err("next_patch requires a Copier source product".into())
                }
            }
        }
        Promotion::Tag { tag, refs } => {
            let names: Vec<_> = refs.iter().map(|row| row["ref"].as_str()).collect();
            Ok(Value::Bool(
                policy::last_job_named(&names, &format!("refs/tags/{tag}")).is_some(),
            ))
        }
        Promotion::Event {
            repository,
            event_name,
            event,
        } => {
            use policy::ReleaseEvent;
            let route = policy::release_event(
                &repository,
                event["repository"]["full_name"].as_str(),
                &event_name,
                event["workflow_run"]["head_branch"].as_str(),
                event["ref"].as_str(),
            );
            Ok(Value::String(
                match route {
                    ReleaseEvent::Dev => "dev",
                    ReleaseEvent::Main => "main",
                    ReleaseEvent::Dispatch => "dispatch",
                    ReleaseEvent::WrongRepository => return Err("wrong event repository".into()),
                    ReleaseEvent::WrongBranch => return Err("unsupported release branch".into()),
                    ReleaseEvent::WrongEvent => return Err("dispatch from dev".into()),
                }
                .into(),
            ))
        }
        Promotion::Contains { comparison } => {
            if !policy::includes_base(comparison["status"].as_str()) {
                return Err("branch does not contain the selected commit".into());
            }
            Ok(Value::Null)
        }
        Promotion::Candidate { comparison } => {
            policy::covered_candidate(comparison["status"].as_str())
                .map(Value::Bool)
                .ok_or_else(|| "candidate diverges from stable or has an unknown ancestry".into())
        }
        Promotion::Explicit { tag, release } => policy::explicit_stable(
            release["tag_name"].as_str(),
            &tag,
            release["draft"].as_bool(),
            release["prerelease"].as_bool(),
            release["published_at"].as_str(),
        )
        .map(Value::Bool)
        .ok_or_else(|| "different or incomplete stable release".into()),
        Promotion::Adopted {
            checked_main,
            selected,
            tag,
            version,
            repository,
            workflow,
            origin,
            landing,
            development,
            main,
        } => {
            verify_check(
                &origin,
                &repository,
                &workflow,
                "dev",
                &selected,
                landing.as_ref(),
            )?;
            let (core, serial) = tag
                .strip_prefix('v')
                .and_then(|s| s.split_once("-alpha."))
                .ok_or("adopted tag is not a preview")?;
            if !policy::adopted_preview(
                checked_main.as_deref(),
                &selected,
                core,
                &version,
                serial.as_bytes(),
                match landing.as_ref().map(|binding| &binding.source) {
                    Some(LandingSource::PullCheck { pr_check, .. }) => {
                        pr_check["run_number"].as_u64()
                    }
                    _ => origin["run_number"].as_u64(),
                },
            ) {
                return Err("main differs from the adopted preview or tag differs from the verified dev run".into());
            }
            if !policy::includes_base(development["status"].as_str())
                || !policy::includes_base(main["status"].as_str())
            {
                return Err("preview is outside development or main cannot fast-forward".into());
            }
            Ok(Value::Null)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum ConsumerPin {
    Copier {
        repository: String,
        version: String,
        rolling: bool,
        answers: Value,
    },
    Binary {
        repository: String,
        version: String,
        binary: String,
        tool: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
fn check_pin_version(value: &str, planned: &str, rolling: bool) -> Result<(), String> {
    let (core, serial) = match value.split_once("-alpha.") {
        Some((core, serial)) => (core, Some(serial)),
        None => (value, None),
    };
    let parts: Vec<_> = core.split('.').collect();
    if crate::verified_recipe::delivery::consumer_series(rolling, core, &parts, planned, serial) {
        Ok(())
    } else {
        Err("consumer has not adopted this preview series".into())
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn consumer_pin(input: impl Read) -> Result<Value, String> {
    use crate::verified_recipe::delivery::{installed_download, text_fields};
    match read(input)? {
        ConsumerPin::Copier {
            repository,
            version,
            rolling,
            answers,
        } => {
            let source = answers["_src_path"].as_str();
            let urls = [
                format!("gh:{repository}"),
                format!("https://github.com/{repository}"),
                format!("https://github.com/{repository}.git"),
            ];
            if !urls.iter().any(|url| text_fields(&[(source, url)])) {
                return Err("consumer uses another template".into());
            }
            let tag = answers["_commit"].as_str().ok_or("missing template tag")?;
            check_pin_version(
                tag.strip_prefix('v').ok_or("expected a v-prefixed tag")?,
                &version,
                rolling,
            )?;
            Ok(serde_json::json!([tag, null]))
        }
        ConsumerPin::Binary {
            repository,
            version,
            binary,
            tool,
        } => {
            let pin = tool["version"].as_str().ok_or("missing binary version")?;
            check_pin_version(pin, &version, false)?;
            if !text_fields(&[(tool["bin"].as_str(), &binary)]) {
                return Err("wrong installed executable".into());
            }
            let mut checksums = std::collections::BTreeMap::new();
            for (platform, suffix) in [
                ("linux-x64", "linux-x86_64"),
                ("macos-arm64", "macos-aarch64"),
            ] {
                let asset = format!("{binary}-{suffix}");
                let expected =
                    format!("https://github.com/{repository}/releases/download/v{pin}/{asset}");
                let platform = &tool["platforms"][platform];
                let checksum = platform["checksum"]
                    .as_str()
                    .ok_or("missing platform checksum")?;
                if !installed_download(
                    platform["url"].as_str(),
                    &expected,
                    checksum.strip_prefix("sha256:"),
                ) {
                    return Err(format!("consumer URL or checksum differs for {asset}"));
                }
                checksums.insert(asset, checksum);
            }
            Ok(serde_json::json!([format!("v{pin}"), checksums]))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OriginRequest {
    repository: String,
    binary: String,
    source: String,
    workflow: String,
    check_id: u64,
    check_attempt: u64,
    check: Value,
    run_id: u64,
    current_attempt: u64,
    workflow_sha: String,
    macos: PlatformOrigin,
    linux: PlatformOrigin,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PlatformOrigin {
    selected_run: u64,
    attempt: u64,
    artifact_id: u64,
    archive: String,
    file: String,
    downloaded: String,
    run: Value,
    jobs: Vec<Value>,
    artifact: Value,
}

#[cfg(not(verus_keep_ghost))]
impl OriginRequest {
    fn platform(&self, platform: &str, row: &PlatformOrigin) -> Result<(String, Value), String> {
        use crate::verified_recipe::delivery::{
            number_fields, positive, producing_attempt, promotion_artifact, promotion_run,
            text_fields, valid_digest,
        };
        if !producing_attempt(
            self.run_id,
            row.selected_run,
            row.attempt,
            self.current_attempt,
        ) || !positive(Some(row.artifact_id))
        {
            return Err(format!("invalid producing run or attempt for {platform}"));
        }
        let run = &row.run;
        let run_numbers = [
            (run["id"].as_u64(), self.run_id),
            (run["run_attempt"].as_u64(), row.attempt),
        ];
        let run_texts = [
            (
                run["repository"]["full_name"].as_str(),
                self.repository.as_str(),
            ),
            (
                run["head_repository"]["full_name"].as_str(),
                self.repository.as_str(),
            ),
            (run["path"].as_str(), ".github/workflows/release.yml"),
            (run["head_branch"].as_str(), "dev"),
            (run["head_sha"].as_str(), self.workflow_sha.as_str()),
            (run["event"].as_str(), "workflow_run"),
        ];
        if !promotion_run(
            &run_numbers,
            &run_texts,
            run["event"].as_str(),
            run["head_sha"].as_str().map(str::as_bytes),
        ) {
            return Err("different release workflow or producing attempt".into());
        }
        let name = format!("Build {platform}");
        let index = crate::verified_recipe::delivery::last_job_named(&row_names(&row.jobs), &name)
            .ok_or_else(|| format!("missing product build on {platform}"))?;
        let job = &row.jobs[index];
        let steps: Vec<_> = job["steps"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|step| (step["name"].as_str(), step["conclusion"].as_str()))
            .collect();
        if !positive(job["id"].as_u64())
            || !number_fields(&[
                (job["run_id"].as_u64(), self.run_id),
                (job["run_attempt"].as_u64(), row.attempt),
            ])
            || ![
                "Build and exercise the release binary",
                "Upload the exercised binary",
            ]
            .iter()
            .all(|step| {
                acceptance_job(
                    job["name"].as_str(),
                    &name,
                    job["conclusion"].as_str(),
                    job["head_sha"].as_str(),
                    &self.workflow_sha,
                    &steps,
                    step,
                )
            })
        {
            return Err(format!(
                "missing successful product build or upload for {platform}"
            ));
        }
        let a = &row.artifact;
        let archive = row.archive.strip_prefix("sha256:").unwrap_or(&row.archive);
        let digest = format!("sha256:{archive}");
        let artifact_name = format!("{platform}-{}-{}", self.source, row.attempt);
        if !valid_digest(archive)
            || !promotion_artifact(
                a["id"].as_u64(),
                Some(row.artifact_id),
                a["expired"].as_bool(),
                a["size_in_bytes"].as_u64(),
                &[(a["workflow_run"]["id"].as_u64(), self.run_id)],
                &[
                    (a["name"].as_str(), &artifact_name),
                    (a["workflow_run"]["head_sha"].as_str(), &self.workflow_sha),
                    (a["digest"].as_str(), &digest),
                ],
            )
        {
            return Err(format!("different original build artifact for {platform}"));
        }
        let filename = format!("{}-{platform}", self.binary);
        if !valid_digest(&row.file) || !text_fields(&[(Some(&row.file), &row.downloaded)]) {
            return Err(format!("downloaded bytes differ from build for {filename}"));
        }
        let record = serde_json::json!({"run": self.run_id, "attempt": row.attempt, "job": job["id"],
              "artifact": row.artifact_id, "archive_sha256": a["digest"], "file_sha256": row.downloaded});
        Ok((filename, record))
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn binary_origins(input: impl Read) -> Result<Value, String> {
    use crate::verified_recipe::delivery::{number_fields, positive};
    let request: OriginRequest = read(input)?;
    verify_check(
        &request.check,
        &request.repository,
        &request.workflow,
        "dev",
        &request.source,
        None,
    )?;
    if !positive(Some(request.check_id))
        || !positive(Some(request.check_attempt))
        || !number_fields(&[
            (request.check["id"].as_u64(), request.check_id),
            (request.check["run_attempt"].as_u64(), request.check_attempt),
        ])
    {
        return Err("different check attempt".into());
    }
    let builds = [
        request.platform("macos-aarch64", &request.macos)?,
        request.platform("linux-x86_64", &request.linux)?,
    ]
    .into_iter()
    .collect::<serde_json::Map<_, _>>();
    Ok(serde_json::json!({"source":request.source,
        "check":{"run":request.check_id,"attempt":request.check_attempt},"builds":builds}))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Publication {
    Draft {
        verify: bool,
        origins: bool,
        expected: String,
        release: Value,
    },
    Main {
        source: String,
        reference: Value,
    },
    Ref {
        name: String,
        source: String,
        reference: Value,
    },
    Checksums {
        expected: Vec<String>,
        lines: Vec<String>,
    },
    Notes {
        expected: String,
        release: Value,
    },
    State {
        tag: String,
        source: String,
        prerelease: bool,
        assets: std::collections::BTreeMap<String, String>,
        reference: Value,
        release: Value,
    },
}

#[cfg(not(verus_keep_ghost))]
fn ref_status(reference: &Value, name: &str, source: &str) -> u8 {
    crate::verified_recipe::delivery::selected_ref(
        !reference.is_null(),
        reference["ref"].as_str(),
        name,
        reference["object"]["type"].as_str(),
        reference["object"]["sha"].as_str(),
        source,
    )
}

#[cfg(not(verus_keep_ghost))]
impl crate::verified_recipe::delivery::PendingAssets
    for std::collections::BTreeMap<String, String>
{
    fn take(&mut self, name: &str) -> Option<String> {
        self.remove(name)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn verify_manifest_lines(
    mut expected: Vec<String>,
    mut lines: Vec<String>,
) -> Result<(), String> {
    expected.sort_unstable();
    lines.sort_unstable();
    let expected: Vec<_> = expected.iter().map(String::as_str).collect();
    let actual: Vec<_> = lines.iter().map(String::as_str).collect();
    if crate::verified_recipe::delivery::checksum_lines(&expected, &actual) {
        Ok(())
    } else {
        Err("asset checksums differ from SHA256SUMS".into())
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn publication(input: impl Read) -> Result<Value, String> {
    use crate::verified_recipe::delivery as policy;
    use serde_json::json;
    match read(input)? {
        Publication::Draft {
            verify,
            origins,
            expected,
            release,
        } => {
            use policy::DraftNotes;
            match policy::draft_notes(verify, origins, release["body"].as_str(), &expected) {
                DraftNotes::Keep => Ok(Value::Bool(false)),
                DraftNotes::Replace => Ok(Value::Bool(true)),
                DraftNotes::Refuse => Err("different build origins on draft".into()),
            }
        }
        Publication::Main { source, reference } => {
            use policy::MainRef;
            match policy::main_ref(
                reference["ref"].as_str(),
                reference["object"]["type"].as_str(),
                reference["object"]["sha"].as_str(),
                &source,
            ) {
                MainRef::Current => Ok(Value::Bool(false)),
                MainRef::FastForward => Ok(Value::Bool(true)),
                MainRef::Invalid => Err("invalid main reference before publication".into()),
            }
        }
        Publication::Ref {
            name,
            source,
            reference,
        } => {
            if ref_status(&reference, &name, &source) != 1 {
                return Err(format!(
                    "reference {name} does not identify the selected commit"
                ));
            }
            Ok(Value::Null)
        }
        Publication::Notes { expected, release } => Ok(Value::Bool(policy::text_fields(&[(
            release["body"].as_str(),
            &expected,
        )]))),
        Publication::Checksums { expected, lines } => {
            if expected.len() != 2 {
                return Err("asset checksums differ from SHA256SUMS".into());
            }
            verify_manifest_lines(expected, lines)?;
            Ok(Value::Null)
        }
        Publication::State {
            tag,
            source,
            prerelease,
            assets,
            reference,
            release,
        } => {
            let version = tag.strip_prefix('v').ok_or("expected a v-prefixed tag")?;
            let (core, serial) = version
                .split_once("-alpha.")
                .map_or((version, None), |(core, serial)| (core, Some(serial)));
            let parts: Vec<_> = core.split('.').collect();
            if (prerelease && !policy::consumer_series(false, core, &parts, core, serial))
                || (!prerelease && !policy::version_numbers(&parts))
                || (!prerelease && serial.is_some())
            {
                return Err("tag does not identify the selected publication channel".into());
            }
            if assets.values().any(|hash| !policy::valid_digest(hash)) {
                return Err("invalid expected publication digest".into());
            }
            let reference = ref_status(&reference, &format!("refs/tags/{tag}"), &source);
            let mut missing = assets;
            if !release.is_null() {
                if !policy::positive(release["id"].as_u64())
                    || !policy::text_fields(&[(release["tag_name"].as_str(), &tag)])
                    || !policy::boolean_fields(&[(release["prerelease"].as_bool(), prerelease)])
                {
                    return Err("existing release identity or channel differs".into());
                }
                let assets = release["assets"]
                    .as_array()
                    .ok_or("missing release assets array")?;
                let rows: Vec<_> = assets
                    .iter()
                    .map(crate::publication::observed_asset)
                    .collect();
                policy::consume_assets(&mut missing, &rows).map_err(|(i, cause)| {
                    use policy::PublicationAssetError;
                    match cause {
                        PublicationAssetError::MissingName => "missing asset name".to_owned(),
                        PublicationAssetError::UnexpectedName => {
                            "unexpected or duplicate existing asset".to_owned()
                        }
                        PublicationAssetError::DifferentBytes => format!(
                            "existing release asset differs from selected bytes: {}",
                            rows[i].0.unwrap()
                        ),
                    }
                })?;
            }
            let action = match policy::publication_state(
                !release.is_null(),
                reference,
                release["draft"].as_bool(),
                release["target_commitish"].as_str(),
                &source,
                missing.len(),
            ) {
                0 => "create",
                1 => "resume",
                2 => "replay",
                _ => return Err("release or tag conflicts with the selected publication".into()),
            };
            Ok(
                json!({"action":action, "create_tag":reference==0, "missing":missing.keys().collect::<Vec<_>>()}),
            )
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<E, F: FnMut(u64) -> Result<bool, E>> InstallPageReader<E> for F {
    fn read(&mut self, page: u64) -> Result<bool, E> {
        self(page)
    }
}

/// Only the public GitHub API is used for installation. Do not use GH_HOST or
/// forward gh diagnostics, since either stream might contain credential material.
#[cfg(not(verus_keep_ghost))]
pub fn install_page_token(
    env: impl Fn(&str) -> Option<std::ffi::OsString>,
    run: impl FnOnce(std::process::Command) -> std::io::Result<std::process::Output>,
) -> Result<Option<String>, String> {
    use std::{
        io::ErrorKind,
        process::{Command, Stdio},
    };
    fn checked(value: &str) -> Result<Option<String>, String> {
        if value.is_empty() || !value.bytes().all(|b| b.is_ascii_graphic()) {
            return Err("invalid GitHub authentication header".into());
        }
        Ok(Some(value.to_owned()))
    }
    for key in ["GITHUB_TOKEN", "GH_TOKEN"] {
        if let Some(value) = env(key).filter(|v| !v.is_empty()) {
            return checked(value.to_str().ok_or("invalid GitHub token encoding")?);
        }
    }
    let mut gh = Command::new("gh");
    gh.args(["auth", "token", "--hostname", "github.com"])
        .stdin(Stdio::null())
        .stderr(Stdio::null());
    let output = match run(gh) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        Err(_) => return Err("could not run gh auth token".into()),
        Ok(output) if output.status.code() == Some(1) => return Ok(None),
        Ok(output) if output.status.success() => output,
        Ok(_) => return Err("gh auth token failed".into()),
    };
    let token = std::str::from_utf8(&output.stdout).map_err(|_| "invalid gh token encoding")?;
    checked(
        token
            .strip_suffix("\r\n")
            .or_else(|| token.strip_suffix('\n'))
            .unwrap_or(token),
    )
}

#[cfg(not(verus_keep_ghost))]
pub fn install_page_error(raw: &str) -> Option<&'static str> {
    use crate::verified_recipe::release_document::split;
    let start = raw.rfind("\nHTTP/").map_or(0, |i| i + 1);
    let (status, headers, _) = split(raw[start..].as_bytes()).ok()?;
    let limited = headers
        .get("x-ratelimit-remaining")
        .is_some_and(|v| v == "0");
    match status {
        429 => Some("GitHub API rate limit reached."),
        403 if limited => Some("GitHub API rate limit reached."),
        401 | 403 => Some("GitHub API access denied."),
        _ => None,
    }
}

/// Collect the original response files in a fresh directory in the caller's private
/// installation scratch. Only a complete, successfully parsed series is published.
#[cfg(not(verus_keep_ghost))]
pub fn download_install_pages(
    repository: &str,
    directory: &std::path::Path,
    token: impl FnOnce() -> Result<Option<String>, String>,
    mut run_curl: impl FnMut(std::process::Command, &[u8]) -> Result<i32, String>,
) -> Result<i32, String> {
    use crate::verified_recipe::delivery::name;
    use std::{fs, io::ErrorKind, process::Command};

    let (owner, project) = repository
        .split_once('/')
        .ok_or("invalid GitHub repository")?;
    if !name(owner.as_bytes()) || !name(project.as_bytes()) {
        return Err("invalid GitHub repository".into());
    }
    match fs::symlink_metadata(directory) {
        Err(error) if error.kind() == ErrorKind::NotFound => (),
        Err(error) => return Err(error.to_string()),
        Ok(_) => {
            return Err(format!(
                "page directory already exists: {}",
                directory.display()
            ));
        }
    }
    let parent = directory
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(std::path::Path::new("."));
    let stage = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let mut authorization = String::new();
    if let Some(value) = token()? {
        authorization = format!("Authorization: Bearer {value}\n");
    }
    enum Failure {
        Transport(i32),
        Invalid(String),
    }
    let mut read = |page: u64| -> Result<bool, Failure> {
        let stem = format!("{page:020}");
        let headers = stage.path().join(format!("{stem}.headers"));
        let body = stage.path().join(format!("{stem}.json"));
        let mut curl = Command::new("curl");
        curl.env_remove("GITHUB_TOKEN").env_remove("GH_TOKEN");
        curl.args([
            "--disable",
            "--proto",
            "=https",
            "--fail",
            "--silent",
            "--show-error",
        ]);
        if !authorization.is_empty() {
            curl.args(["-H", "@-"]);
        }
        curl.arg("-D")
            .arg(&headers)
            .arg("-o")
            .arg(&body)
            .arg(format!(
                "https://api.github.com/repos/{repository}/releases?per_page=100&page={page}"
            ));
        let status = run_curl(curl, authorization.as_bytes()).map_err(Failure::Invalid)?;
        if status != 0 {
            if status == 22 {
                if let Some(message) = fs::read_to_string(&headers)
                    .ok()
                    .and_then(|raw| install_page_error(&raw))
                {
                    eprintln!("{message}");
                }
            }
            eprintln!("Failed to read releases for {repository} (page {page}).");
            return Err(Failure::Transport(status));
        }
        let raw = fs::read_to_string(&headers)
            .map_err(|e| Failure::Invalid(format!("{}: {e}", headers.display())))?;
        let more = release_page_state(&raw).map_err(Failure::Invalid)?;
        if !body.is_file() {
            return Err(Failure::Invalid(format!(
                "missing release page {}",
                body.display()
            )));
        }
        Ok(more)
    };
    match collect_install_pages(&mut read) {
        PageEnd::Failed(Failure::Transport(status)) => return Ok(status),
        PageEnd::Failed(Failure::Invalid(error)) => return Err(error),
        PageEnd::Exhausted => return Err("release page number overflow".into()),
        PageEnd::Complete => fs::rename(stage.path(), directory).map_err(|e| e.to_string())?,
    }
    Ok(0)
}

/// Pass the optional authentication header on stdin. Always join curl so its
/// transport failure takes precedence when the child exited before reading it.
#[cfg(not(verus_keep_ghost))]
pub fn run_page_curl(mut command: std::process::Command, input: &[u8]) -> Result<i32, String> {
    use std::{io::Write, os::unix::process::ExitStatusExt, process::Stdio};
    let mut child = command
        .stdin(if input.is_empty() {
            Stdio::null()
        } else {
            Stdio::piped()
        })
        .spawn()
        .map_err(|e| format!("curl: {e}"))?;
    let wrote = child
        .stdin
        .take()
        .map(|mut pipe| pipe.write_all(input))
        .transpose();
    let status = child.wait().map_err(|e| e.to_string())?;
    if status.success() {
        wrote.map_err(|e| e.to_string())?;
    }
    Ok(status
        .code()
        .or_else(|| status.signal().map(|s| 128 + s))
        .unwrap_or(2))
}
