"""Check Lean contributions, content separation and significance for pull requests."""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from lean_pool.ci_artifacts import github_json

MAINTAINER = "vilin97"
# Repository roles are unrelated to ownership of the configured review.
REVIEW_PUBLISHER_ID = 17322558
REVIEW_COMMENT = re.compile(
    r"(?:\[job:llm-review\](?: \[model:[a-z0-9.-]+\])?\n\n)?"
    r"<!-- lean-pool-llm-review -->\n"
)
SIGNIFICANCE_STATE = re.compile(
    r"^<!-- lean-pool-significance: (pass|block) ([0-9a-f]{40}) -->\n"
)
SIGNIFICANCE_CLEAR = re.compile(
    r"^<!-- lean-pool-significance-clears: ([0-9a-f]{40}) -->\n"
)
PROJECT_REPORT = re.compile(
    r"## 🤖 LLM review \(`[^\n`]+`, \d+ rubrics\)\n\n"
    r"\*\*Reviewed head:\*\* `([0-9a-f]{40})`\n"
)
RUBRIC_TABLE = re.compile(
    r"^\*\*Verdict:\*\* [^\n]+\n\n"
    r"\| Rubric \| Verdict \| Bottom line \|\n"
    r"\|---\|---\|---\|\n"
    r"((?:\| [^\n]+\|\n)+)",
    re.MULTILINE,
)
SIGNIFICANCE_ROW = re.compile(
    r"^\| Significance \| [^`|]*`(pass|block)` \|", re.MULTILINE
)
COMMENTS_PER_PAGE = 100
QUEUE_PULL_QUERY = """
query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      id
      author { login }
      baseRepository { nameWithOwner }
      mergeQueueEntry { headCommit { oid } }
      merged
      mergeCommit { oid }
    }
  }
}
"""
REVIEW_HISTORY_QUERY = """
query($id: ID!, $endCursor: String) {
  node(id: $id) {
    ... on IssueComment {
      userContentEdits(first: 100, after: $endCursor) {
        nodes { editedAt diff deletedAt editor { ... on User { databaseId } } }
        pageInfo { hasNextPage endCursor }
      }
    }
  }
}
"""
BUMP_METADATA = {
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "docbuild/lean-toolchain",
    "docbuild/lakefile.toml",
    "docbuild/lake-manifest.json",
    ".github/workflows/content-pr-guard.yml",
}

# The migration adds the validator and its paired sources atomically. The
# exception expires once the validator exists on the base of the change.
CHALLENGE_MIGRATION_MARKER = "scripts/ci/LeanPoolLinters/Challenge.lean"
CHALLENGE_MIGRATION_FILES = {
    CHALLENGE_MIGRATION_MARKER,
    ".github/CODE_QUALITY.md",
    ".github/workflows/content-pr-guard.yml",
    ".github/workflows/lean_action_ci.yml",
    "AGENTS.md",
    "CLAUDE.md",
    "CONTRIBUTING.md",
    "python/lean_pool/challenges.py",
    "python/lean_pool/indexes.py",
    "python/lean_pool/quality.py",
    "python/lean_pool/queue_guard.py",
    "python/lean_pool/validation_cache.py",
    "python/tests/test_challenges.py",
    "python/tests/test_queue_guard.py",
    "scripts/ci/CheckChallengePair.lean",
    "scripts/migrate-challenges.py",
    "scripts/PrintChallengeStatements.lean",
}


def challenge_migration(paths: list[str], base_has_marker: bool) -> bool:
    """Recognize only the one-time migration and its exact infrastructure list."""
    if base_has_marker or CHALLENGE_MIGRATION_MARKER not in paths:
        return False
    if any(
        not (
            is_content(path)
            or _is_project_formalization(path)
            or path in CHALLENGE_MIGRATION_FILES
        )
        for path in paths
    ):
        return False
    return any(
        re.fullmatch(r"LeanPool/[^/]+/Challenge\.lean", path)
        and path.removesuffix("Challenge.lean") + "Submission.lean" in paths
        for path in paths
    )


def base_contains_marker(base: str) -> bool:
    """Check the migration state from the tested base revision."""
    return (
        subprocess.run(
            ["git", "cat-file", "-e", f"{base}:{CHALLENGE_MIGRATION_MARKER}"],
            capture_output=True,
            check=False,
        ).returncode
        == 0
    )


def is_content(path: str) -> bool:
    """Identify proof sources and their per-project metadata."""
    return bool(re.fullmatch(r"LeanPool/projects/[A-Za-z0-9_-]+\.yaml", path)) or (
        path.startswith("LeanPool/") and path.endswith(".lean")
    )


def _is_project_formalization(path: str) -> bool:
    """Identify a project-root formalization record."""
    return bool(re.fullmatch(r"LeanPool/[^/]+/formalization\.yaml", path))


def separation_errors(
    paths: list[str], *, legacy: bool = False, base_has_marker: bool = True
) -> list[str]:
    """Retain the existing version-bump exception without permitting mixed PRs."""
    if "LeanPool.lean" in paths and not legacy:
        return ["LeanPool.lean is fixed; content PRs must not edit it"]
    content = [
        path
        for path in paths
        if is_content(path)
        or (legacy and path in {"LeanPool.lean", "LeanPool/projects.yml"})
    ]
    other = {
        path
        for path in set(paths) - set(content)
        if not _is_project_formalization(path)
    }
    if content and other - BUMP_METADATA:
        if challenge_migration(paths, base_has_marker):
            return []
        return sorted(other - BUMP_METADATA)
    return []


def git(root: Path, *arguments: str) -> str:
    """Read revisions without changing the checkout."""
    return subprocess.check_output(["git", *arguments], cwd=root, text=True)


def queue_commits(root: Path, base: str, head: str) -> list[str]:
    """Read the individual queue squash commits in application order."""
    git(root, "merge-base", "--is-ancestor", base, head)
    commits = git(root, "rev-list", "--reverse", f"{base}..{head}").splitlines()
    if not commits:
        raise ValueError("merge group contains no commits")
    for commit in commits:
        parents = git(root, "rev-list", "--parents", "-n", "1", commit).split()
        if len(parents) != 2:
            raise ValueError("merge queue must use squash commits")
    return commits


@dataclass(frozen=True)
class FileChange:
    """A Git diff entry, keyed by its destination path."""

    status: str
    new_mode: str
    old_blob: str
    new_blob: str


def changed_files(root: Path, base: str, head: str) -> dict[str, FileChange]:
    """Read diff metadata and destination paths from Git's raw NUL-delimited output."""
    output = subprocess.check_output(
        ["git", "diff", "--raw", "--no-abbrev", "--find-renames", "-z", base, head],
        cwd=root,
    )
    entries = iter(os.fsdecode(output).split("\0")[:-1])
    files = {}
    for metadata in entries:
        _, new_mode, old_blob, new_blob, status = metadata.split()
        path = next(entries)
        if status.startswith(("R", "C")):
            path = next(entries)
        files[path] = FileChange(status, new_mode, old_blob, new_blob)
    return files


def contributes_lean(files: dict[str, FileChange]) -> bool:
    """Recognize added or edited regular Lean files, including renames with edits."""
    return any(
        path.endswith(".lean")
        and (change.status in {"A", "M"} or change.status.startswith("R"))
        and change.new_mode in {"100644", "100755"}
        and change.old_blob != change.new_blob
        for path, change in files.items()
    )


def queue_pull(repository: str, number: int) -> dict | None:
    """Read GitHub's current queue entry and final merge metadata for a PR."""
    owner, name = repository.split("/", 1)
    response = json.loads(
        subprocess.check_output(
            [
                "gh",
                "api",
                "graphql",
                "-f",
                f"query={QUEUE_PULL_QUERY}",
                "-F",
                f"owner={owner}",
                "-F",
                f"name={name}",
                "-F",
                f"number={number}",
            ],
            timeout=60,
        )
    )
    if response.get("errors"):
        raise ValueError("GitHub returned incomplete pull request metadata")
    return (response["data"]["repository"] or {}).get("pullRequest")


def queue_source(repository: str, commit: str) -> tuple[int, str]:
    """Return the PR number and author GitHub associates with this signed squash."""
    try:
        squash = github_json(f"repos/{repository}/commits/{commit}")
        subject = squash["commit"]["message"].partition("\n")[0]
        number = re.search(r"\(#(\d+)\)$", subject)
        if (
            number is None
            or squash["commit"]["verification"]["verified"] is not True
            or (squash["committer"] or {}).get("login") != "web-flow"
        ):
            raise ValueError("Cannot identify a GitHub squash")

        pull = queue_pull(repository, int(number[1]))
        if pull is None:
            raise ValueError(f"Cannot read queue PR #{number[1]}")
        base_repository = (pull["baseRepository"] or {}).get("nameWithOwner", "")
        if base_repository.casefold() != repository.casefold():
            raise ValueError(f"Queue PR #{number[1]} belongs to another repository")

        queue_entry = pull["mergeQueueEntry"] or {}
        queue_head = (queue_entry.get("headCommit") or {}).get("oid")
        merged_head = (pull["mergeCommit"] or {}).get("oid")
        if queue_head != commit and (
            pull["merged"] is not True or merged_head != commit
        ):
            raise ValueError(
                f"GitHub does not associate PR #{number[1]} with this squash"
            )
        author = (pull["author"] or {}).get("login")
        if not isinstance(author, str) or not author:
            raise ValueError(f"GitHub does not identify the author of PR #{number[1]}")
        return int(number[1]), author
    except (
        AttributeError,
        KeyError,
        OSError,
        TypeError,
        ValueError,
        subprocess.SubprocessError,
    ) as error:
        raise ValueError(f"Cannot attribute queue commit {commit}: {error}") from error


def issue_comments(repository: str, number: int) -> list[dict]:
    """Read every conversation comment on a PR."""
    comments: list[dict] = []
    page = 1
    while True:
        batch = github_json(
            f"repos/{repository}/issues/{number}/comments"
            f"?per_page={COMMENTS_PER_PAGE}&page={page}"
        )
        comments.extend(batch)
        if len(batch) < COMMENTS_PER_PAGE:
            return comments
        page += 1


def configured_review_body(body: str) -> str | None:
    """Strip the configured review's producer prefix and marker."""
    match = REVIEW_COMMENT.match(body)
    return body[match.end() :] if match else None


def significance_verdict(body: str) -> tuple[str, str] | None:
    """Read a carried decision or the significance row of a legacy report."""
    report = configured_review_body(body)
    if report is None:
        return None

    state = SIGNIFICANCE_STATE.match(report)
    if state:
        return state[1], state[2]

    project = PROJECT_REPORT.match(SIGNIFICANCE_CLEAR.sub("", report, count=1))
    if project is None:
        return None
    table = RUBRIC_TABLE.search(project.string, project.end())
    rows = SIGNIFICANCE_ROW.findall(table[1]) if table else []
    if len(rows) == 1:
        return rows[0], project[1]
    return None


def significance_clear_target(body: str) -> str | None:
    """Read the earlier blocking head addressed by the current review."""
    report = configured_review_body(body)
    if report is None:
        return None
    report = SIGNIFICANCE_STATE.sub("", report, count=1)
    marker = SIGNIFICANCE_CLEAR.match(report)
    return marker[1] if marker else None


def review_comment_history(node_id: str) -> list[tuple[str, str]]:
    """Read complete Markdown snapshots of the publisher's sticky review."""
    pages = json.loads(
        subprocess.check_output(
            [
                "gh",
                "api",
                "graphql",
                "--paginate",
                "--slurp",
                "-f",
                f"query={REVIEW_HISTORY_QUERY}",
                "-f",
                f"id={node_id}",
            ],
            timeout=60,
        )
    )
    revisions = []
    for page in pages:
        node = (page.get("data") or {}).get("node")
        if page.get("errors") or node is None:
            raise ValueError("GitHub returned incomplete configured review history")
        revisions.extend(node["userContentEdits"]["nodes"])
    return [
        (edit["editedAt"], edit["diff"])
        for edit in reversed(revisions)
        if not edit["deletedAt"]
        and edit["diff"] is not None
        and (edit.get("editor") or {}).get("databaseId") == REVIEW_PUBLISHER_ID
    ]


def standing_significance(comments: list[dict]) -> tuple[str, str] | None:
    """Replay publisher decisions, retaining a block until a review addresses it."""
    revisions = []
    for comment in comments:
        if (comment.get("user") or {}).get("id") != REVIEW_PUBLISHER_ID:
            continue
        comment_id = comment.get("id", 0)
        updated_at = comment["updated_at"]
        if comment.get("created_at", updated_at) != updated_at:
            # REST identifies the original author even when another account
            # edited the current body or removed the review marker.
            history = review_comment_history(comment["node_id"])
            revisions.extend((date, comment_id, text) for date, text in history)
            continue
        body = comment.get("body") or ""
        if configured_review_body(body) is not None:
            revisions.append((updated_at, comment_id, body))

    standing = None
    for _, _, body in sorted(revisions, key=lambda revision: revision[:2]):
        decision = significance_verdict(body)
        if decision is None:
            continue
        if standing and standing[0] == "block" and decision[0] == "pass":
            if (
                decision[1] == standing[1]
                or significance_clear_target(body) != standing[1]
            ):
                continue
        standing = decision
    return standing


def significance_blocked(comments: list[dict]) -> bool:
    """Whether the configured publisher has a standing significance block."""
    decision = standing_significance(comments)
    return decision is not None and decision[0] == "block"


def check_significance(repository: str, number: int) -> None:
    """Refuse a queued PR whose configured review blocks it on significance.

    This runs only in the merge queue. A review posts without a push, so a
    result recorded on the PR head would go stale when the verdict changes.
    """
    if significance_blocked(issue_comments(repository, number)):
        raise SystemExit(
            f"::error::The configured review of PR #{number} blocks it on "
            "significance. It can merge once a later review passes significance."
        )


def check_changes(
    files: dict[str, FileChange], *, author: str, legacy: bool, base_has_marker: bool
) -> None:
    """Apply both guard policies to a single PR."""
    if author.casefold() != MAINTAINER and not contributes_lean(files):
        raise SystemExit(
            "::error::PRs must add or modify a Lean file. "
            "To add a project, please open a PR with its Lean code yourself. "
            "If you are unable to, propose the project in "
            "https://github.com/LeanPool/lean-pool/issues/1209"
        )
    errors = separation_errors(
        list(files), legacy=legacy, base_has_marker=base_has_marker
    )
    if errors:
        raise SystemExit("::error::Content separation failed: " + ", ".join(errors))


def main() -> None:
    """Check one submitted PR or each constituent PR in a merge group."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--author", help="GitHub login for a standalone pull request")
    arguments = parser.parse_args()
    has_marker = base_contains_marker(arguments.base)
    legacy = (
        subprocess.run(
            ["git", "cat-file", "-e", f"{arguments.base}:LeanPool/projects.yml"],
            capture_output=True,
            check=False,
        ).returncode
        == 0
    )
    root = Path.cwd()
    if arguments.author is not None:
        ancestor = git(root, "merge-base", arguments.base, arguments.head).strip()
        files = changed_files(root, ancestor, arguments.head)
        check_changes(
            files, author=arguments.author, legacy=legacy, base_has_marker=has_marker
        )
        print("The PR meets the Lean contribution and content separation requirements")
    else:
        repository = os.environ["GITHUB_REPOSITORY"]
        for commit in queue_commits(root, arguments.base, arguments.head):
            files = changed_files(root, f"{commit}^", commit)
            number, author = queue_source(repository, commit)
            check_changes(
                files, author=author, legacy=legacy, base_has_marker=has_marker
            )
            check_significance(repository, number)
            has_marker = has_marker or CHALLENGE_MIGRATION_MARKER in files
        print("Every PR meets the contribution, separation and significance rules")


if __name__ == "__main__":
    main()
