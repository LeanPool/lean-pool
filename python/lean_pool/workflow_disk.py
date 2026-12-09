"""Keep the whole-pool build within a hosted runner's disk.

The pool build cache, its extracted build and the Lean dependency cache do not
fit in a hosted runner's default free space, so a job that restores it without
first deleting unused preinstalled software dies with "No space left on
device". Saving the cache writes an archive as large again, so a job that still
holds the build archive it packed for other workflows dies the same way. This
check fails Workflow Lint when a job skips the cleanup or keeps that archive.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path, PurePosixPath
from typing import Any

import yaml

from lean_pool.ci_artifacts import ARCHIVE_NAME

ACTION_PATH = Path(".github/actions/free-disk-space/action.yml")
ACTION_REFERENCE = "./.github/actions/free-disk-space"
POOL_BUILD_CACHE_PREFIX = "LeanPoolBuild-"
CLEANUP_MARKER = "/usr/share/dotnet"
CLEANUP_VARIABLE = "LEAN_POOL_CLEANUP_PATHS"
CLEANUP_SCRIPT = r"""docker system prune --all --force > /dev/null &
printf '%s\n' /usr/local/lib/android/sdk/* "$LEAN_POOL_CLEANUP_PATHS" \
  | sudo xargs -d '\n' -r -n 1 -P 0 rm -rf --
sudo rm -rf /usr/local/lib/android
wait
df -h /"""
CLEANUP_PATH = re.compile(r"/(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+")
RESTORING_ACTIONS = ("actions/cache@", "actions/cache/restore@")
SAVING_ACTION = "actions/cache/save@"
# Restores at its step and saves when the job ends.
COMBINED_ACTION = "actions/cache@"
PACK_STEP = "pack-build-archive"
PACK_COMMAND = re.compile(r"\blean_pool\.ci_artifacts[ \t]+pack\b")
REMOVAL_STEP = "remove-build-archive"
# `setup-uv` installs here after the cleanup in some jobs and before it in none
# today; nothing checks that order, so the cleanup may never delete it.
KEPT_TOOL = PurePosixPath("/opt/hostedtoolcache/uv")
ARCHIVE_REMOVAL = f"rm -f {ARCHIVE_NAME}"


def cleanup_step(root: Path) -> dict[str, Any]:
    """Return the cleanup step from the shared free-disk-space action."""
    action = yaml.safe_load((root / ACTION_PATH).read_text())
    return action["runs"]["steps"][0]


def cleanup_errors(step: dict[str, Any]) -> list[str]:
    """Check the cleanup's literal path list and the script that consumes it."""
    if str(step.get("run", "")).strip() != CLEANUP_SCRIPT:
        return [f"{ACTION_PATH}: cleanup must use the fixed {CLEANUP_VARIABLE} script"]
    paths = (step.get("env") or {}).get(CLEANUP_VARIABLE)
    if not isinstance(paths, str) or not paths.strip():
        return [f"{ACTION_PATH}: set {CLEANUP_VARIABLE} to one absolute path per line"]
    errors = []
    for entry in paths.split("\n"):
        if not CLEANUP_PATH.fullmatch(entry) or {".", ".."} & set(entry.split("/")):
            errors.append(f"{ACTION_PATH}: cleanup path {entry!r} must be literal")
            continue
        path = PurePosixPath(entry)
        if path.is_relative_to(KEPT_TOOL) or KEPT_TOOL.is_relative_to(path):
            errors.append(
                f"{ACTION_PATH}: the cleanup names {entry}, which deletes "
                f"{KEPT_TOOL}; delete named runtimes in the tool cache instead"
            )
    return errors


def restores_pool_build(step: dict[str, Any]) -> bool:
    """Whether a step downloads the whole-pool build cache onto the runner."""
    if not str(step.get("uses", "")).startswith(RESTORING_ACTIONS):
        return False
    settings = step.get("with") or {}
    if settings.get("lookup-only") in (True, "true"):
        return False
    keys = f"{settings.get('key', '')}\n{settings.get('restore-keys', '')}"
    return POOL_BUILD_CACHE_PREFIX in keys


def caches_pool_build(step: dict[str, Any], action: str) -> bool:
    """Whether a step is the given cache action applied to the whole-pool build."""
    if not str(step.get("uses", "")).startswith(action):
        return False
    return POOL_BUILD_CACHE_PREFIX in str((step.get("with") or {}).get("key", ""))


def packs_archive(step: dict[str, Any]) -> bool:
    """Identify the pack step, including literal calls in older workflow versions."""
    if step.get("id") == PACK_STEP:
        return True
    run = str(step.get("run", "")).replace("\\\n", "")
    return PACK_COMMAND.search(run) is not None


def removes_archive(step: dict[str, Any]) -> bool:
    """Recognize a standalone removal that runs even after earlier failures."""
    return (
        step.get("id") == REMOVAL_STEP
        and step.get("if") == "always()"
        and not step.get("continue-on-error", False)
        and str(step.get("run", "")).strip() == ARCHIVE_REMOVAL
    )


def archive_errors(
    location: str, steps: list[dict[str, Any]], default_directory: str = "."
) -> list[str]:
    """Report a pool build save that runs while the packed archive is on disk."""
    errors = []
    packed_directories: set[PurePosixPath] = set()
    saved_at_job_end = None
    for step in steps:
        directory = PurePosixPath(step.get("working-directory") or default_directory)
        if packs_archive(step):
            packed_directories.add(directory)
        elif removes_archive(step):
            packed_directories.discard(directory)
        elif caches_pool_build(step, COMBINED_ACTION):
            saved_at_job_end = step
        elif packed_directories and caches_pool_build(step, SAVING_ACTION):
            errors.append(archive_error(location, step))
    if packed_directories and saved_at_job_end is not None:
        errors.append(archive_error(location, saved_at_job_end))
    return errors


def archive_error(location: str, step: dict[str, Any]) -> str:
    """Describe a save that would write beside the packed archive."""
    return (
        f"{location}: step {step.get('name', step['uses'])!r} saves the pool "
        f"build cache while {ARCHIVE_NAME} is still on disk; after upload, add "
        f"a standalone `{REMOVAL_STEP}` step with `if: always()` that runs "
        f"`{ARCHIVE_REMOVAL}` in the pack step's working directory"
    )


def copies_cleanup(step: dict[str, Any], shared_cleanup: dict[str, Any]) -> bool:
    """Whether an inline cleanup has the same script and paths as the action."""
    script = str(step.get("run", "")).strip()
    shared_script = str(shared_cleanup.get("run", "")).strip()
    return script == shared_script and step.get("env") == shared_cleanup.get("env")


def frees_disk(step: dict[str, Any], shared_cleanup: dict[str, Any]) -> bool:
    """Whether a step runs the shared cleanup, as the action or an exact copy."""
    return step.get("uses") == ACTION_REFERENCE or copies_cleanup(step, shared_cleanup)


def job_errors(
    location: str, steps: list[dict[str, Any]], shared_cleanup: dict[str, Any]
) -> list[str]:
    """Report a missing, late, or drifted cleanup step in one job."""
    errors = []
    for step in steps:
        run = str(step.get("run", ""))
        env = step.get("env") or {}
        inline_cleanup = (
            CLEANUP_MARKER in run or CLEANUP_VARIABLE in run or CLEANUP_VARIABLE in env
        )
        if inline_cleanup and not copies_cleanup(step, shared_cleanup):
            errors.append(
                f"{location}: inline disk cleanup differs from {ACTION_PATH}; "
                f"use `uses: {ACTION_REFERENCE}` or copy its script and paths exactly"
            )
    cleanup_conditions = []
    for step in steps:
        if frees_disk(step, shared_cleanup):
            cleanup_conditions.append(step.get("if"))
        elif restores_pool_build(step):
            # A conditional cleanup only covers a restore with the same condition.
            if not {None, step.get("if")} & set(cleanup_conditions):
                errors.append(
                    f"{location}: step {step.get('name', step['uses'])!r} "
                    f"restores the pool build cache without an earlier cleanup "
                    f"that always runs with it; add `uses: {ACTION_REFERENCE}` "
                    f"after checkout"
                )
    return errors


def workflow_errors(root: Path) -> list[str]:
    """Check every job in every workflow under ``root``."""
    shared_cleanup = cleanup_step(root)
    errors = cleanup_errors(shared_cleanup)
    for path in sorted((root / ".github/workflows").glob("*.y*ml")):
        workflow = yaml.safe_load(path.read_text()) or {}
        for name, job in (workflow.get("jobs") or {}).items():
            location = f"{path.relative_to(root)} job {name}"
            steps = job.get("steps") or []
            errors.extend(job_errors(location, steps, shared_cleanup))
            directory = (
                default_working_directory(job)
                or default_working_directory(workflow)
                or "."
            )
            errors.extend(archive_errors(location, steps, directory))
    return errors


def default_working_directory(scope: dict[str, Any]) -> str | None:
    """Read a workflow or job's default directory for run steps."""
    run_defaults = (scope.get("defaults") or {}).get("run") or {}
    return run_defaults.get("working-directory")


def main() -> None:
    """Fail when a workflow job restores the pool build without freeing disk."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    arguments = parser.parse_args()
    errors = workflow_errors(arguments.root)
    if errors:
        for error in errors:
            print(f"::error::{error}")
        raise SystemExit(1)
    print("Every job frees runner disk before restoring the pool build cache")
    print("No job saves the pool build cache beside its packed archive")


if __name__ == "__main__":
    main()
