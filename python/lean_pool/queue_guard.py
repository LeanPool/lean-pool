"""Check Lean contributions and content separation for pull requests."""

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
QUEUE_PULL_QUERY = """
query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      author { login }
      baseRepository { nameWithOwner }
      mergeQueueEntry { headCommit { oid } }
      merged
      mergeCommit { oid }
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


def queue_author(repository: str, commit: str) -> str:
    """Require GitHub to associate the signed squash with the named PR."""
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
        return author
    except (
        AttributeError,
        KeyError,
        OSError,
        TypeError,
        ValueError,
        subprocess.SubprocessError,
    ) as error:
        raise ValueError(f"Cannot attribute queue commit {commit}: {error}") from error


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
    else:
        for commit in queue_commits(root, arguments.base, arguments.head):
            files = changed_files(root, f"{commit}^", commit)
            author = (
                ""
                if contributes_lean(files)
                else queue_author(os.environ["GITHUB_REPOSITORY"], commit)
            )
            check_changes(
                files, author=author, legacy=legacy, base_has_marker=has_marker
            )
            has_marker = has_marker or CHALLENGE_MIGRATION_MARKER in files
    print("Every PR meets the Lean contribution and content separation requirements")


if __name__ == "__main__":
    main()
