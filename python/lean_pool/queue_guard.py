"""Apply the content separation policy to each PR's commit in a merge group."""

from __future__ import annotations

import argparse
import re
import subprocess
from pathlib import Path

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


def group_changes(root: Path, base: str, head: str) -> list[list[str]]:
    """Read separate squash commits so unrelated PRs are never graded as one PR."""

    def git(*arguments: str) -> str:
        return subprocess.check_output(["git", *arguments], cwd=root, text=True)

    git("merge-base", "--is-ancestor", base, head)
    commits = git("rev-list", "--reverse", f"{base}..{head}").splitlines()
    if not commits:
        raise ValueError("merge group contains no commits")
    result = []
    for commit in commits:
        if len(git("rev-list", "--parents", "-n", "1", commit).split()) != 2:
            raise ValueError("merge queue must use squash commits")
        result.append(
            git("diff", "--name-only", "-z", f"{commit}^", commit)
            .strip("\0")
            .split("\0")
        )
    return result


def main() -> None:
    """Fail the queue gate if any constituent PR violates separation."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--head")
    mode.add_argument("--check-challenge-migration", action="store_true")
    arguments = parser.parse_args()
    has_marker = base_contains_marker(arguments.base)
    if arguments.check_challenge_migration:
        import sys

        raise SystemExit(
            0 if challenge_migration(sys.stdin.read().splitlines(), has_marker) else 1
        )
    legacy = (
        subprocess.run(
            ["git", "cat-file", "-e", f"{arguments.base}:LeanPool/projects.yml"],
            capture_output=True,
            check=False,
        ).returncode
        == 0
    )
    for paths in group_changes(Path.cwd(), arguments.base, arguments.head):
        errors = separation_errors(paths, legacy=legacy, base_has_marker=has_marker)
        if errors:
            raise SystemExit("Content separation failed: " + ", ".join(errors))
        has_marker = has_marker or CHALLENGE_MIGRATION_MARKER in paths
    print("Every queued PR preserves content separation")


if __name__ == "__main__":
    main()
