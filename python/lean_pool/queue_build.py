"""Reuse verified constituent PR outputs while retaining the complete queue build."""

from __future__ import annotations

import argparse
import json
import logging
import os
import re
import subprocess
from pathlib import Path

from lean_pool import ci_pr_build, ci_validation_artifacts, rebase_fastpath
from lean_pool.validation_cache import checker_digest

LOGGER = logging.getLogger(__name__)


def candidate_runs(root: Path, repository: str, base: str, head: str) -> list[dict]:
    """Find green PR heads named by GitHub's squash-generated queue commits."""
    messages = rebase_fastpath.git(root, "log", "--format=%s", f"{base}..{head}")
    numbers = sorted(
        {int(n) for n in re.findall(r"\(#(\d+)\)$", messages, re.MULTILINE)}
    )
    result = []
    for number in numbers:
        pull = rebase_fastpath.github_json(f"repos/{repository}/pulls/{number}")
        if (
            pull["base"]["repo"]["full_name"] != repository
            or pull["base"]["ref"] != "main"
        ):
            continue
        previous = pull["head"]["sha"]
        if not rebase_fastpath.SHA.fullmatch(previous):
            continue
        if not rebase_fastpath._exists_at(root, previous, "lakefile.toml"):
            subprocess.run(["git", "fetch", "origin", previous], cwd=root, check=True)
        run = ci_validation_artifacts.successful_pr_run(repository, number, previous)
        if run is not None and ci_pr_build.sources_match(
            root, previous, pull["base"]["sha"]
        ):
            result.append({"run": run, "head": previous, "base": pull["base"]["sha"]})
    return result


def _checker(receipt: object) -> str | None:
    """The checkers that a downloaded receipt says it comes from."""
    return receipt.get("checker") if isinstance(receipt, dict) else None


def merge_queued_receipts(root: Path, incoming: dict, projects: list[str]) -> None:
    """Promote a PR's own units, and any unit that only it has validated.

    A PR that edits a checker validates every project with it. Its results stand
    in for those of an older checker, never for ones of the current checker.
    Existing hash validation remains authoritative.
    """
    path = root / ".lake/validation-cache/v1/passes.json"
    try:
        current = ci_validation_artifacts.receipts(path.read_bytes())
    except (OSError, ValueError):
        current = {}
    digests: dict[str, str] = {}
    for key, value in incoming.items():
        kind, _, module = key.partition(":")
        owned = any(
            module == f"LeanPool.{p}" or module.startswith(f"LeanPool.{p}.")
            for p in projects
        )
        if kind not in digests:
            digests[kind] = checker_digest(root, kind)
        if owned or (_checker(value) == digests[kind] != _checker(current.get(key))):
            current[key] = value
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps({"version": 1, "receipts": current}) + "\n")
    temporary.replace(path)


def restore_merged_group(root: Path, repository: str, head: str) -> bool:
    """Restore one combined queue archive on main before its cache is published."""
    run = ci_validation_artifacts.successful_queue_run(repository, head)
    if run is None:
        return False
    rebase_fastpath.restore(root, repository, run, head)
    return True


def main() -> None:
    """Try queue-specific recovery before ordinary compilation or validation."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--base", required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--receipts", action="store_true")
    parser.add_argument("--merged", action="store_true")
    args = parser.parse_args()
    root = Path.cwd()
    logging.basicConfig(level=logging.INFO)
    if args.merged:
        try:
            restored = restore_merged_group(root, args.repository, args.head)
        except ci_pr_build.RECOVERY_ERRORS:
            LOGGER.exception("Merged queue archive unavailable; use ordinary recovery")
            restored = False
        raise SystemExit(0 if restored else 1)
    try:
        candidates = candidate_runs(root, args.repository, args.base, args.head)
    except ci_pr_build.RECOVERY_ERRORS:
        LOGGER.exception("Queue recovery unavailable; ordinary checks remain")
        return
    for candidate in candidates:
        try:
            if args.receipts:
                incoming = ci_validation_artifacts.download_receipts(
                    args.repository, candidate["run"]
                )
                if incoming is not None:
                    projects = rebase_fastpath._projects(
                        root, candidate["base"], candidate["head"]
                    )
                    merge_queued_receipts(root, incoming, projects)
            else:
                rebase_fastpath.restore(
                    root, args.repository, candidate["run"], candidate["head"]
                )
            LOGGER.info("Recovered queued PR outputs from run %s", candidate["run"])
        except ci_pr_build.RECOVERY_ERRORS:
            LOGGER.exception(
                "Candidate unavailable; normal compilation and validation remain"
            )


if __name__ == "__main__":
    main()
