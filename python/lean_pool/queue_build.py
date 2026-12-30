"""Hand compiled files and check results on: from PRs to the queue, from it to main."""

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
        if run is not None and ci_pr_build.inputs_match(root, previous):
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


def merged_runs(root: Path, repository: str, base: str, head: str) -> list[dict]:
    """Find the green queue run of each commit that main gained, the oldest first.

    A newer push replaces a waiting run of main, so one run often has to pick up
    the work of several queue groups.
    """
    commits = rebase_fastpath.git(
        root, "rev-list", "--first-parent", "--reverse", f"{base}..{head}"
    )
    result = []
    for commit in commits.splitlines():
        run = ci_validation_artifacts.successful_queue_run(repository, commit)
        if run is not None:
            result.append({"run": run, "head": commit, "base": f"{commit}^1"})
    return result


def reuse_build(
    root: Path,
    repository: str,
    candidate: dict,
    projects: list[str],
    wanted: set[str] | None = None,
) -> bool:
    """Install the compiled files of a run's projects, if it changed any.

    Another merge can have edited one of the projects since. Only the modules that
    are still the same are then taken over, and Lake compiles the edited ones and
    those that import them. One edit must not cost a toolchain bump, which changes
    almost every project, its whole build.
    """
    if projects:
        rebase_fastpath.restore(
            root,
            repository,
            candidate["run"],
            candidate["head"],
            changed_sources=True,
            wanted_projects=wanted,
        )
    return bool(projects)


def reuse_receipts(
    root: Path, repository: str, candidate: dict, projects: list[str]
) -> bool:
    """Take over a run's check results, those of its own projects first of all."""
    files = ci_validation_artifacts.download_receipt_files(repository, candidate["run"])
    if files is None:
        return False
    merge_queued_receipts(root, files[ci_validation_artifacts.PASSES], projects)
    # A pair's key names its fingerprint, so results of two runs cannot clash.
    pairs = ci_validation_artifacts.PAIR_PASSES
    ci_validation_artifacts.merge_recovered(
        root / ci_validation_artifacts.DIRECTORY / pairs,
        files.get(pairs, {}),
        prefer=False,
    )
    return True


def main() -> int:
    """Try queue-specific recovery before ordinary compilation or validation."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--base", required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--receipts", action="store_true")
    parser.add_argument(
        "--projects",
        default="",
        help="Unpack the build of only these projects and of all that they import.",
    )
    parser.add_argument(
        "--event",
        choices=("merge_group", "push"),
        default="merge_group",
        help="A push to main reads the queue's own runs, of the commits since --base.",
    )
    args = parser.parse_args()
    root = Path.cwd()
    logging.basicConfig(level=logging.INFO)
    merged = args.event == "push"
    find = merged_runs if merged else candidate_runs
    wanted = rebase_fastpath.needed_projects(root, args.projects) or None
    try:
        candidates = find(root, args.repository, args.base, args.head)
    except ci_pr_build.RECOVERY_ERRORS:
        LOGGER.exception("Queue recovery unavailable; ordinary checks remain")
        return 1 if merged else 0
    reused = 0
    for candidate in candidates:
        try:
            projects = rebase_fastpath._projects(
                root, candidate["base"], candidate["head"]
            )
            if args.receipts:
                found = reuse_receipts(root, args.repository, candidate, projects)
            else:
                found = reuse_build(root, args.repository, candidate, projects, wanted)
            reused += found
            if found:
                LOGGER.info("Recovered queued PR outputs from run %s", candidate["run"])
        except ci_pr_build.RECOVERY_ERRORS:
            LOGGER.exception(
                "Candidate unavailable; normal compilation and validation remain"
            )
    return 0 if reused or not merged else 1


if __name__ == "__main__":
    raise SystemExit(main())
