"""Post project metadata advisory comments on open pull requests.

The advisory is intentionally deterministic and does not execute pull request
code. It reads the project registry from the PR base and head commits via
the GitHub API, detects added or changed project entries, enriches those
entries with source-repository metadata, then creates or updates a sticky PR
conversation comment.

Environment variables:
    GH_TOKEN: Token used by the GitHub CLI in CI.
    GITHUB_REPOSITORY: Repository in ``owner/name`` form.
    PR_NUMBER: Optional single PR number.

Run:
    uv run python -m lean_pool.pr_advisory
    uv run python -m lean_pool.pr_advisory --pr-number 123
    uv run python -m lean_pool.pr_advisory --dry-run
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from typing import Any
from urllib.parse import quote

import yaml

from lean_pool.registry import RemoteRegistryError, remote_text

ADVISORY_MARKER = "<!-- lean-pool-project-advisory -->"
ADVISORY_JOB_PREFIX = f"[job:project-advisory]\n\n{ADVISORY_MARKER}"
# The account the workflow's token comments as. Anyone can write the marker
# into a comment of their own, so the marker alone does not make a comment ours.
ADVISORY_AUTHOR = "github-actions[bot]"
PROJECTS_PATH = "LeanPool/projects.yml"
TOOLCHAIN_PATH = "lean-toolchain"
UNKNOWN = "unknown"

_TOOLCHAIN_PREFIX_RE = re.compile(r"^leanprover/lean4:", re.IGNORECASE)


@dataclass(frozen=True)
class ProjectEntry:
    """Project metadata read from the project registry."""

    slug: str
    title: str
    license: str
    github_repo: str | None


@dataclass(frozen=True)
class ProjectChange:
    """A project entry added or changed by a pull request."""

    kind: str
    project: ProjectEntry


@dataclass(frozen=True)
class PullRequestRef:
    """The base and head repositories and commits for a PR."""

    number: int
    base_repo: str
    base_sha: str
    head_repo: str
    head_sha: str
    state: str = "open"


@dataclass(frozen=True)
class UpstreamMetadata:
    """Metadata fetched from a project's source repository."""

    license: str
    last_commit_date: str
    lean_version: str
    url: str | None = None


@dataclass(frozen=True)
class AdvisoryRow:
    """One Markdown table row in the advisory comment."""

    project: ProjectEntry
    change_kind: str
    metadata: UpstreamMetadata


class StalePullRequestError(Exception):
    """A pull request is closed or no longer at the commit an advisory is for."""


class InvalidCardError(Exception):
    """A pull request's own project cards cannot be read as a registry."""


def run_gh(*args: str, stdin: str | None = None) -> str:
    """Run ``gh`` and return stdout.

    Args:
        *args: Arguments passed after ``gh``.
        stdin: Optional text passed to stdin.

    Returns:
        The command's stdout.
    """
    command = ["gh", *args]
    result = subprocess.run(
        command,
        capture_output=True,
        text=True,
        input=stdin,
    )
    if result.returncode != 0:
        print(
            f"GitHub CLI command failed with exit code {result.returncode}: "
            f"{' '.join(command)}",
            file=sys.stderr,
        )
        if result.stdout:
            print(result.stdout, file=sys.stderr)
        if result.stderr:
            print(result.stderr, file=sys.stderr)
        raise subprocess.CalledProcessError(
            result.returncode,
            command,
            output=result.stdout,
            stderr=result.stderr,
        )
    return result.stdout


def resolve_repo_full_name() -> str:
    """Return the current GitHub repository as ``owner/name``."""
    if repo := os.environ.get("GITHUB_REPOSITORY"):
        return repo
    return run_gh("repo", "view", "--json", "nameWithOwner", "--jq", ".nameWithOwner")


def list_open_pr_numbers(repo_full_name: str) -> list[int]:
    """Return all open pull request numbers, including drafts."""
    raw = run_gh(
        "api",
        f"repos/{repo_full_name}/pulls?state=open&per_page=100",
        "--paginate",
        "--jq",
        ".[].number",
    )
    return [int(line) for line in raw.splitlines() if line.strip()]


def pull_requests_at_head(repo_full_name: str, head: str, head_sha: str) -> list[int]:
    """Return the open pull requests from one branch that are at one commit.

    A branch may have a pull request against each of several bases. Each of
    them is at the commit and gets its own advisory, so none is singled out.

    Args:
        repo_full_name: Repository that receives the pull requests.
        head: The source branch as ``owner:branch``.
        head_sha: The commit the pull requests must be at.

    Returns:
        The matching pull request numbers.
    """
    raw = run_gh(
        "api",
        "--method",
        "GET",
        f"repos/{repo_full_name}/pulls",
        "-f",
        "state=open",
        "-f",
        f"head={head}",
        "--paginate",
        "--jq",
        '.[] | "\\(.number) \\(.head.sha)"',
    )
    rows = [line.split() for line in raw.splitlines() if line.strip()]
    return [int(number) for number, sha in rows if sha == head_sha]


def is_open_at(repo_full_name: str, pr_number: int, head_sha: str) -> bool:
    """Report whether a pull request is open and still at the given commit."""
    pull = _gh_json(f"repos/{repo_full_name}/pulls/{pr_number}")
    return pull["state"] == "open" and pull["head"]["sha"] == head_sha


def project_changes(
    base_projects_text: str, head_projects_text: str
) -> list[ProjectChange]:
    """Return project entries added or changed between base and head YAML."""
    return _changes(
        _load_projects(base_projects_text), _load_projects(head_projects_text)
    )


def _changes(
    base_projects: dict[str, ProjectEntry], head_projects: dict[str, ProjectEntry]
) -> list[ProjectChange]:
    changes: list[ProjectChange] = []
    for slug in sorted(head_projects):
        head_project = head_projects[slug]
        base_project = base_projects.get(slug)
        if base_project is None:
            changes.append(ProjectChange(kind="added", project=head_project))
        elif head_project != base_project:
            changes.append(ProjectChange(kind="changed", project=head_project))
    return changes


def fetch_upstream_metadata(
    github_repo: str | None,
) -> UpstreamMetadata:
    """Fetch license, latest commit date, and Lean toolchain from GitHub."""
    if not github_repo:
        return UpstreamMetadata(
            license=UNKNOWN,
            last_commit_date=UNKNOWN,
            lean_version=UNKNOWN,
        )

    try:
        repository = _gh_json(f"repos/{github_repo}")
    except subprocess.CalledProcessError:
        return UpstreamMetadata(
            license=UNKNOWN,
            last_commit_date=UNKNOWN,
            lean_version=UNKNOWN,
            url=f"https://github.com/{github_repo}",
        )

    default_branch = str(repository.get("default_branch") or "main")
    license_name = _github_license(repository) or UNKNOWN
    commit_date = _fetch_latest_commit_date(github_repo, default_branch)
    lean_version = _fetch_lean_version(github_repo, default_branch)
    return UpstreamMetadata(
        license=license_name,
        last_commit_date=commit_date,
        lean_version=lean_version,
        url=repository.get("html_url") or f"https://github.com/{github_repo}",
    )


def advisory_rows_for_pr(
    repo_full_name: str,
    pr_number: int,
    *,
    metadata_cache: dict[str, UpstreamMetadata] | None = None,
    expected_head: str | None = None,
) -> list[AdvisoryRow]:
    """Build advisory rows for a pull request.

    Args:
        repo_full_name: Repository of the pull request.
        pr_number: The pull request.
        metadata_cache: Upstream metadata already fetched in this run.
        expected_head: Commit the rows must describe.

    Returns:
        One row per project entry the pull request adds or changes.

    Raises:
        StalePullRequestError: The pull request read for the rows is closed or at
            another commit than ``expected_head``.
        InvalidCardError: A card at the pull request's commit is not valid. The
            required checks report it to the author; there is nothing to advise on.
    """
    pr_ref = _fetch_pr_ref(repo_full_name, pr_number)
    if expected_head and (pr_ref.state, pr_ref.head_sha) != ("open", expected_head):
        raise StalePullRequestError(pr_number)
    base_text = remote_text(pr_ref.base_repo, pr_ref.base_sha, _fetch_file_text)
    base_projects = None if base_text is None else _load_projects(base_text)
    try:
        # A legacy registry is returned as written, so it is parsed here too.
        head_text = remote_text(pr_ref.head_repo, pr_ref.head_sha, _fetch_file_text)
        head_projects = None if head_text is None else _load_projects(head_text)
    except RemoteRegistryError:
        raise
    except (ValueError, TypeError, yaml.YAMLError) as error:
        raise InvalidCardError(" ".join(str(error).split())) from error
    if base_projects is None or head_projects is None:
        return []

    cache = metadata_cache if metadata_cache is not None else {}
    rows: list[AdvisoryRow] = []
    for change in _changes(base_projects, head_projects):
        cache_key = change.project.github_repo or f"project:{change.project.slug}"
        metadata = cache.get(cache_key)
        if metadata is None:
            metadata = fetch_upstream_metadata(change.project.github_repo)
            cache[cache_key] = metadata
        rows.append(
            AdvisoryRow(
                project=change.project,
                change_kind=change.kind,
                metadata=metadata,
            )
        )
    return rows


def render_comment(rows: list[AdvisoryRow]) -> str:
    """Render the sticky advisory comment body."""
    lines = [
        ADVISORY_JOB_PREFIX,
        "## Project metadata advisory",
        "",
        (
            "This advisory summarizes source-project metadata for project "
            "entries added or changed by this PR."
        ),
        "",
    ]

    if not rows:
        lines.extend(
            [
                "No added or changed `LeanPool/projects.yml` project entries were "
                "detected for this PR.",
                "",
            ]
        )
    else:
        lines.extend(
            [
                "| Project | Change | Source | License | Last commit | Lean |",
                "| --- | --- | --- | --- | --- | --- |",
            ]
        )
        for row in rows:
            project = _markdown_code(row.project.slug)
            source = _source_cell(row.project.github_repo, row.metadata.url)
            license_name = _markdown_code(row.metadata.license)
            last_commit = _markdown_code(row.metadata.last_commit_date)
            lean_version = _markdown_code(row.metadata.lean_version)
            lines.append(
                f"| {project} | {row.change_kind} | {source} | {license_name} "
                f"| {last_commit} | {lean_version} |"
            )
        lines.append("")

    lines.extend(
        [
            (
                "_License is read from GitHub SPDX metadata when available, "
                "and the last commit and Lean version are read from the source "
                "repository's default branch._"
            )
        ]
    )
    return "\n".join(lines)


def post_sticky_comment(
    repo_full_name: str,
    pr_number: int,
    body: str,
    *,
    dry_run: bool = False,
    expected_head: str | None = None,
) -> str:
    """Create or update the advisory comment on one PR.

    Args:
        repo_full_name: Repository in ``owner/name`` form.
        pr_number: Pull request number.
        body: Full Markdown comment body.
        dry_run: Print intended action without writing to GitHub.
        expected_head: Commit the body is for. The pull request is read once
            more after the comment lookup, and nothing is written if it is
            closed or at another commit by then.

    Returns:
        ``created``, ``updated``, ``unchanged``, ``stale`` or ``dry-run``.
    """
    existing = _find_existing_comment(repo_full_name, pr_number)
    if dry_run:
        action = "update" if existing is not None else "create"
        print(f"[dry-run] Would {action} advisory comment on PR #{pr_number}")
        print(body)
        return "dry-run"

    if existing is not None and existing.get("body") == body:
        return "unchanged"
    if expected_head and not is_open_at(repo_full_name, pr_number, expected_head):
        return "stale"
    if existing is not None:
        run_gh(
            "api",
            "-X",
            "PATCH",
            f"repos/{repo_full_name}/issues/comments/{existing['id']}",
            "--input",
            "-",
            stdin=json.dumps({"body": body}),
        )
        return "updated"

    run_gh(
        "api",
        "-X",
        "POST",
        f"repos/{repo_full_name}/issues/{pr_number}/comments",
        "--input",
        "-",
        stdin=json.dumps({"body": body}),
    )
    return "created"


def update_pr_advisory(
    repo_full_name: str,
    pr_number: int,
    *,
    metadata_cache: dict[str, UpstreamMetadata] | None = None,
    dry_run: bool = False,
    expected_head: str | None = None,
) -> str:
    """Render and post the advisory for one PR.

    Args:
        repo_full_name: Repository of the pull request.
        pr_number: The pull request.
        metadata_cache: Upstream metadata already fetched in this run.
        dry_run: Print the action instead of writing the comment.
        expected_head: Commit the advisory is for. A pull request that is
            closed or at another commit, in the read the rows come from or
            just before the write, gets nothing: its newer push starts its
            own run.

    Returns:
        ``created``, ``updated``, ``unchanged``, ``skipped``, ``stale`` or
        ``invalid-card``.
    """
    try:
        rows = advisory_rows_for_pr(
            repo_full_name,
            pr_number,
            metadata_cache=metadata_cache,
            expected_head=expected_head,
        )
    except StalePullRequestError:
        return "stale"
    except InvalidCardError as error:
        print(f"PR #{pr_number}: its project cards cannot be read: {error}")
        return "invalid-card"
    if not rows:
        if dry_run:
            print(
                "[dry-run] Would skip advisory comment on "
                f"PR #{pr_number}: no project metadata changes"
            )
        return "skipped"
    return post_sticky_comment(
        repo_full_name,
        pr_number,
        render_comment(rows),
        dry_run=dry_run,
        expected_head=expected_head,
    )


def main(argv: list[str] | None = None) -> int:
    """CLI entry point."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo",
        default=None,
        help="Repository in owner/name form. Defaults to GITHUB_REPOSITORY.",
    )
    parser.add_argument(
        "--pr-number",
        type=int,
        action="append",
        help="PR number to update. May be passed more than once.",
    )
    parser.add_argument(
        "--head",
        help=(
            "Source branch as owner:branch. Selects every open PR from it "
            "that is at --head-sha, instead of the PRs named by --pr-number."
        ),
    )
    parser.add_argument(
        "--head-sha",
        help="Commit the PRs of --head must be at, and still be at when posting.",
    )
    parser.add_argument(
        "--expected-head",
        help="With --pr-number: post only while the PR is open at this commit.",
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="Print the selected PR numbers as a JSON list and post nothing.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Render actions without creating or updating comments.",
    )
    args = parser.parse_args(argv)
    if bool(args.head) != bool(args.head_sha):
        parser.error("--head and --head-sha must be given together")
    if args.head and args.pr_number:
        parser.error("--head cannot be combined with --pr-number")
    if args.expected_head and not args.pr_number:
        parser.error("--expected-head needs --pr-number")

    repo_full_name = (args.repo or resolve_repo_full_name()).strip()
    if args.head:
        pr_numbers = pull_requests_at_head(repo_full_name, args.head, args.head_sha)
    else:
        pr_numbers = _resolve_pr_numbers(repo_full_name, args.pr_number)
    if args.list:
        print(json.dumps(pr_numbers))
        return 0
    if not pr_numbers and args.head:
        print(f"No open PR from {args.head} is at {args.head_sha}.")
        return 0
    if not pr_numbers:
        print("No open PRs found.")
        return 0

    metadata_cache: dict[str, UpstreamMetadata] = {}
    failed = False
    for pr_number in pr_numbers:
        try:
            action = update_pr_advisory(
                repo_full_name,
                pr_number,
                metadata_cache=metadata_cache,
                dry_run=args.dry_run,
                expected_head=args.head_sha or args.expected_head,
            )
        except (subprocess.SubprocessError, RemoteRegistryError) as error:
            # The other pull requests still get theirs, and the run then fails:
            # a refusal that only printed went unnoticed for five months.
            print(
                f"PR #{pr_number}: advisory comment failed; "
                "continuing with the other pull requests.",
                file=sys.stderr,
            )
            print(getattr(error, "stderr", None) or error, file=sys.stderr)
            action = "comment-failed"
            failed = True
        print(f"PR #{pr_number}: {action}")
    return 1 if failed else 0


def _resolve_pr_numbers(
    repo_full_name: str, explicit_numbers: list[int] | None
) -> list[int]:
    if explicit_numbers:
        return explicit_numbers
    if env_pr := os.environ.get("PR_NUMBER"):
        return [int(env_pr)]
    return list_open_pr_numbers(repo_full_name)


def _load_projects(projects_text: str) -> dict[str, ProjectEntry]:
    data = yaml.safe_load(projects_text) or {}
    projects = data.get("projects") if isinstance(data, dict) else None
    if not isinstance(projects, list):
        return {}

    result: dict[str, ProjectEntry] = {}
    for item in projects:
        if not isinstance(item, dict):
            continue
        slug = item.get("slug")
        if not isinstance(slug, str) or not slug.strip():
            continue
        source = item.get("source")
        github_repo = None
        if isinstance(source, dict) and isinstance(source.get("github_repo"), str):
            github_repo = source["github_repo"].strip() or None
        result[slug] = ProjectEntry(
            slug=slug,
            title=str(item.get("title") or slug),
            license=str(item.get("license") or UNKNOWN),
            github_repo=github_repo,
        )
    return result


def _fetch_pr_ref(repo_full_name: str, pr_number: int) -> PullRequestRef:
    pr = _gh_json(f"repos/{repo_full_name}/pulls/{pr_number}")
    base = pr["base"]
    head = pr["head"]
    head_repo = head.get("repo") or {}
    if not head_repo.get("full_name"):
        raise RuntimeError(f"PR #{pr_number} has no accessible head repository")
    return PullRequestRef(
        number=pr_number,
        base_repo=base["repo"]["full_name"],
        base_sha=base["sha"],
        head_repo=head_repo["full_name"],
        head_sha=head["sha"],
        state=pr["state"],
    )


def _fetch_file_text(repo_full_name: str, path: str, ref: str) -> str | None:
    encoded_path = quote(path, safe="/")
    encoded_ref = quote(ref, safe="")
    endpoint = f"repos/{repo_full_name}/contents/{encoded_path}?ref={encoded_ref}"
    try:
        payload = _gh_json(endpoint)
    except subprocess.CalledProcessError:
        return None
    except json.JSONDecodeError as error:
        # Not an answer about the file: the pull request's content is unknown.
        raise RemoteRegistryError("GitHub's answer is unreadable") from error
    content = payload.get("content") if isinstance(payload, dict) else None
    if not isinstance(content, str):
        return None
    if payload.get("encoding") != "base64":
        return None
    try:
        # GitHub wraps the encoded text in lines; anything else is not base64.
        raw = base64.b64decode("".join(content.split()), validate=True)
    except ValueError as error:
        # `binascii.Error`, or a plain `ValueError` for text that is not ASCII.
        raise RemoteRegistryError("GitHub's answer is unreadable") from error
    # A file that is not UTF-8 is the file's fault and stays a content error.
    return raw.decode("utf-8")


def _gh_json(endpoint: str) -> Any:
    return json.loads(run_gh("api", endpoint))


def _github_license(repository: dict[str, Any]) -> str | None:
    license_block = repository.get("license")
    if not isinstance(license_block, dict):
        return None
    spdx_id = license_block.get("spdx_id")
    if not isinstance(spdx_id, str) or spdx_id in {"", "NOASSERTION"}:
        return None
    return spdx_id


def _fetch_latest_commit_date(github_repo: str, default_branch: str) -> str:
    try:
        commit = _gh_json(
            f"repos/{github_repo}/commits/{quote(default_branch, safe='')}"
        )
    except subprocess.CalledProcessError:
        return UNKNOWN
    date = commit.get("commit", {}).get("committer", {}).get("date")
    if not isinstance(date, str) or not date:
        return UNKNOWN
    return date.split("T", 1)[0]


def _fetch_lean_version(github_repo: str, default_branch: str) -> str:
    text = _fetch_file_text(github_repo, TOOLCHAIN_PATH, default_branch)
    if text is None:
        return UNKNOWN
    stripped = _TOOLCHAIN_PREFIX_RE.sub("", text, count=1).strip()
    return stripped or UNKNOWN


def _find_existing_comment(
    repo_full_name: str, pr_number: int
) -> dict[str, Any] | None:
    raw = run_gh(
        "api",
        f"repos/{repo_full_name}/issues/{pr_number}/comments?per_page=100",
        "--paginate",
        "--jq",
        ".[]",
    )
    for line in raw.splitlines():
        if not line.strip():
            continue
        comment = json.loads(line)
        author = (comment.get("user") or {}).get("login")
        body = str(comment.get("body") or "")
        if author == ADVISORY_AUTHOR and body.startswith(
            (ADVISORY_MARKER, ADVISORY_JOB_PREFIX)
        ):
            return comment
    return None


def _source_cell(github_repo: str | None, url: str | None) -> str:
    if not github_repo:
        return UNKNOWN
    escaped = _escape_markdown_table(github_repo)
    if url:
        return f"[{escaped}]({url})"
    return escaped


def _markdown_code(value: str) -> str:
    return f"`{_escape_markdown_table(value)}`"


def _escape_markdown_table(value: str) -> str:
    return " ".join(value.split()).replace("|", r"\|") or UNKNOWN


if __name__ == "__main__":
    sys.exit(main())
