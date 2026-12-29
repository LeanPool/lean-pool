"""Keep the whole-pool build within a hosted runner's disk.

The pool build cache, its extracted build and the Lean dependency cache do not
fit in a hosted runner's default free space, so a job that restores it without
first deleting unused preinstalled software dies with "No space left on
device". Saving the cache writes an archive as large again, so a job that still
holds the build archive it packed for other workflows dies the same way. The
toolchain and the compiled dependencies take about 15 GiB more, so a job
restores the pool build before them and deletes them before it saves the pool
build. The build itself outgrows the disk, so a job keeps `.lake` on a
compressed filesystem that the shared action creates. Main saves that filesystem
as one file, and `restore-pool-build` mounts it. This check fails Workflow Lint
when a job skips the cleanup or the compressed filesystem, keeps that archive,
restores in the other order, saves beside the dependencies or saves without
writing the file first.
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
POOL_RESTORE_REFERENCE = "./.github/actions/restore-pool-build"
POOL_IMAGE_REFERENCE = "./.github/actions/image-pool-build"
POOL_IMAGE_FILE = "lean-pool-build.btrfs"
DEPENDENCY_CACHE_PREFIX = "LeanDependencies-"
CLEANUP_MARKER = "/usr/share/dotnet"
CLEANUP_VARIABLE = "LEAN_POOL_CLEANUP_PATHS"
# It runs beside the steps that follow. A runner starts with about 85 GiB free,
# and the deletions end before the first cache archive has been downloaded.
CLEANUP_SCRIPT = r"""status="$RUNNER_TEMP/disk-cleanup.status"
rm -f -- "$status"
(
  set -euo pipefail
  trap 'printf "%s\n" "$?" > "$status.tmp"; mv -- "$status.tmp" "$status"' EXIT
  docker system prune --all --force > /dev/null &
  docker_pid=$!
  printf '%s\n' /usr/local/lib/android/sdk/* "$LEAN_POOL_CLEANUP_PATHS" \
    | sudo xargs -d '\n' -r -n 1 -P 0 rm -rf --
  sudo rm -rf /usr/local/lib/android
  wait "$docker_pid"
  df -h /
  echo "Disk cleanup finished after $SECONDS seconds."
) > "$RUNNER_TEMP/disk-cleanup.log" 2>&1 < /dev/null &"""
CLEANUP_PATH = re.compile(r"/(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+")
COMPRESSION_MARKER = "mkfs.btrfs"
# Fixed like the cleanup: an edit that drops the compression or mounts another
# directory would let the build back onto the plain disk without failing a job.
COMPRESSION_SCRIPT = r'''set -euo pipefail
lake="$GITHUB_WORKSPACE/.lake"
if mountpoint -q "$lake"; then
  exit 0
fi
if [ -n "$(ls -A "$lake" 2> /dev/null)" ]; then
  echo "::error::$lake is not empty: prepare the disk before anything writes there."
  exit 1
fi
image="$RUNNER_TEMP/lean-pool-lake.btrfs"
truncate -s 100G "$image"
device=$(sudo losetup --find --show --direct-io=on "$image")
sudo mkfs.btrfs -q -m single -d single "$device"
mkdir -p "$lake"
sudo mount -o compress-force=zstd:1,noatime,discard=async "$device" "$lake"
sudo chown "$(id -u):$(id -g)" "$lake"
df -h / "$lake"'''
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
DEPENDENCY_REMOVAL_STEP = "remove-lean-dependencies"
DEPENDENCY_REMOVAL_SUCCESS = f"steps.{DEPENDENCY_REMOVAL_STEP}.outcome == 'success'"
# The two paths of the dependency cache: the toolchain and the Lake packages.
DEPENDENCY_REMOVAL = "rm -rf .lake/packages ~/.elan"
CONDITION_TOKEN = re.compile(r"'(?:[^']|'')*'|&&|\|\||[()]")


def action_steps(root: Path) -> list[dict[str, Any]]:
    """Return the steps of the shared free-disk-space action."""
    action = yaml.safe_load((root / ACTION_PATH).read_text())
    return action["runs"]["steps"]


def cleanup_step(root: Path) -> dict[str, Any]:
    """Return the cleanup step from the shared free-disk-space action."""
    return action_steps(root)[0]


def always_runs_and_fails_the_job(step: dict[str, Any]) -> bool:
    """Whether a step has no condition and its failure stops the job."""
    return step.get("if") is None and not step.get("continue-on-error", False)


def compression_errors(steps: list[dict[str, Any]]) -> list[str]:
    """Check that the action mounts the compressed filesystem after the cleanup.

    A job that uses the action counts as having mounted it, so the step may
    neither be skipped nor fail without failing the job.
    """
    mounts = [step for step in steps[1:] if copies_compression(step)]
    if not mounts:
        return [
            f"{ACTION_PATH}: after the cleanup, a step must put .lake on the "
            "compressed filesystem with the fixed script"
        ]
    if not all(always_runs_and_fails_the_job(step) for step in mounts):
        return [
            f"{ACTION_PATH}: the compressed filesystem step must run without a "
            "condition and without `continue-on-error`"
        ]
    return []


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


def restores(step: dict[str, Any], prefix: str) -> bool:
    """Whether a step downloads a cache with this key prefix onto the runner."""
    if not str(step.get("uses", "")).startswith(RESTORING_ACTIONS):
        return False
    settings = step.get("with") or {}
    if settings.get("lookup-only") in (True, "true"):
        return False
    keys = f"{settings.get('key', '')}\n{settings.get('restore-keys', '')}"
    return prefix in keys


def restores_pool_build(step: dict[str, Any]) -> bool:
    """Whether a step downloads the whole-pool build cache onto the runner."""
    if step.get("uses") == POOL_RESTORE_REFERENCE:
        return (step.get("with") or {}).get("lookup-only") not in (True, "true")
    return restores(step, POOL_BUILD_CACHE_PREFIX)


def order_errors(location: str, steps: list[dict[str, Any]]) -> list[str]:
    """Report a pool build restored onto a disk that already holds the dependencies."""
    errors = []
    dependencies_restored = False
    for step in steps:
        if restores(step, DEPENDENCY_CACHE_PREFIX):
            dependencies_restored = True
        elif dependencies_restored and restores_pool_build(step):
            errors.append(
                f"{location}: step {step.get('name', step['uses'])!r} restores "
                f"the pool build cache after the Lean dependencies; restore it "
                f"before them, while their 15 GiB are not on the disk"
            )
    return errors


def conditions(step: dict[str, Any]) -> set[str]:
    """Return the terms that a step's condition requires together."""
    expression = str(step.get("if") or "success()")
    expression = expression.strip().removeprefix("${{").removesuffix("}}").strip()
    terms = set()
    nesting = start = 0
    for match in CONDITION_TOKEN.finditer(expression):
        token = match.group()
        if token == "(":
            nesting += 1
        elif token == ")":
            nesting -= 1
        elif nesting == 0 and token == "||":
            return {expression}
        elif nesting == 0 and token == "&&":
            terms.add(expression[start : match.start()].strip())
            start = match.end()
    terms.add(expression[start:].strip())
    return terms


def removes_dependencies(step: dict[str, Any], save: dict[str, Any]) -> bool:
    """Whether a save requires successful removal under matching conditions."""
    save_conditions = conditions(save)
    return (
        step.get("id") == DEPENDENCY_REMOVAL_STEP
        and not step.get("continue-on-error", False)
        and str(step.get("run", "")).strip() == DEPENDENCY_REMOVAL
        and DEPENDENCY_REMOVAL_SUCCESS in save_conditions
        and conditions(step) <= save_conditions
    )


def dependency_errors(location: str, steps: list[dict[str, Any]]) -> list[str]:
    """Report a pool build save that runs while the dependencies are on disk.

    Only a job that restores or saves the dependency cache holds them. The
    removal must be the step before the save: any step between them could need
    the toolchain it deleted. Only writing the image that is saved may intervene.
    """
    steps = [step for step in steps if step.get("uses") != POOL_IMAGE_REFERENCE]
    if not any(
        DEPENDENCY_CACHE_PREFIX in str((step.get("with") or {}).get("key", ""))
        and str(step.get("uses", "")).startswith((*RESTORING_ACTIONS, SAVING_ACTION))
        for step in steps
    ):
        return []
    errors = []
    for previous, step in zip([{}, *steps], steps):
        if caches_pool_build(step, SAVING_ACTION) and not removes_dependencies(
            previous, step
        ):
            errors.append(
                f"{location}: step {step.get('name', step['uses'])!r} saves the "
                f"pool build cache while the Lean dependencies are on disk; put "
                f"a `{DEPENDENCY_REMOVAL_STEP}` step that runs "
                f"`{DEPENDENCY_REMOVAL}` under the save's own conditions "
                f"directly before it, and require `{DEPENDENCY_REMOVAL_SUCCESS}` "
                "in the save's condition"
            )
    return errors


def image_errors(location: str, steps: list[dict[str, Any]]) -> list[str]:
    """Report a save of the pool build image that does not follow writing it."""
    return [
        f"{location}: step {step.get('name', step['uses'])!r} saves the pool build "
        f"cache without writing its image; put a step with an `id` that uses "
        f"`{POOL_IMAGE_REFERENCE}` directly before it, and require that step's "
        "success in the save's condition"
        for previous, step in zip([{}, *steps], steps)
        if caches_pool_build(step, SAVING_ACTION)
        and POOL_IMAGE_FILE in str(step["with"].get("path", ""))
        and (
            previous.get("uses") != POOL_IMAGE_REFERENCE
            or f"steps.{previous.get('id')}.outcome == 'success'"
            not in conditions(step)
        )
    ]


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


def copies_compression(step: dict[str, Any]) -> bool:
    """Whether an inline step is the action's compressed filesystem script."""
    return str(step.get("run", "")).strip() == COMPRESSION_SCRIPT


def compresses(step: dict[str, Any]) -> bool:
    """Whether a step puts .lake on the compressed filesystem, or stops the job."""
    mounts = step.get("uses") == ACTION_REFERENCE or copies_compression(step)
    return mounts and not step.get("continue-on-error", False)


def job_errors(
    location: str, steps: list[dict[str, Any]], shared_cleanup: dict[str, Any]
) -> list[str]:
    """Report a missing, late, or drifted disk preparation in one job."""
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
        if COMPRESSION_MARKER in run and not copies_compression(step):
            errors.append(
                f"{location}: inline compressed filesystem differs from "
                f"{ACTION_PATH}; use `uses: {ACTION_REFERENCE}` or copy its "
                "script exactly"
            )
    cleanup_conditions = []
    compression_conditions = []
    for step in steps:
        if frees_disk(step, shared_cleanup):
            cleanup_conditions.append(step.get("if"))
        if compresses(step):
            compression_conditions.append(step.get("if"))
        if not restores_pool_build(step):
            continue
        # A conditional preparation only covers a restore with the same condition.
        covering = {None, step.get("if")}
        if not covering & set(cleanup_conditions):
            errors.append(
                f"{location}: step {step.get('name', step['uses'])!r} "
                f"restores the pool build cache without an earlier cleanup "
                f"that always runs with it; add `uses: {ACTION_REFERENCE}` "
                f"after checkout"
            )
        elif not covering & set(compression_conditions):
            errors.append(
                f"{location}: step {step.get('name', step['uses'])!r} "
                f"restores the pool build cache onto the plain disk; add "
                f"`uses: {ACTION_REFERENCE}` after checkout, which keeps .lake "
                "on a compressed filesystem"
            )
    return errors


def workflow_errors(root: Path) -> list[str]:
    """Check every job in every workflow under ``root``."""
    shared_steps = action_steps(root)
    shared_cleanup = shared_steps[0]
    errors = cleanup_errors(shared_cleanup) + compression_errors(shared_steps)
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
            errors.extend(order_errors(location, steps))
            errors.extend(dependency_errors(location, steps))
            errors.extend(image_errors(location, steps))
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
    print("Every job restores the pool build cache onto a compressed filesystem")
    print("No job saves the pool build cache beside its packed archive")
    print("Every job restores the pool build before the Lean dependencies")
    print("Every pool build save requires successful Lean dependency removal")
    print("Every pool build save directly follows writing its image")


if __name__ == "__main__":
    main()
