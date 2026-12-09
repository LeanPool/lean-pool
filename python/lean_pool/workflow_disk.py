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
import shlex
from fnmatch import fnmatchcase
from pathlib import Path, PurePosixPath
from typing import Any

import yaml

from lean_pool.ci_artifacts import ARCHIVE_NAME

ACTION_PATH = Path(".github/actions/free-disk-space/action.yml")
ACTION_REFERENCE = "./.github/actions/free-disk-space"
POOL_BUILD_CACHE_PREFIX = "LeanPoolBuild-"
CLEANUP_MARKER = "/usr/share/dotnet"
RESTORING_ACTIONS = ("actions/cache@", "actions/cache/restore@")
SAVING_ACTION = "actions/cache/save@"
# Restores at its step and saves when the job ends.
COMBINED_ACTION = "actions/cache@"
PACK_COMMAND = "lean_pool.ci_artifacts pack"
# `setup-uv` installs here after the cleanup in some jobs and before it in none
# today; nothing checks that order, so the cleanup may never delete it.
KEPT_TOOL = PurePosixPath("/opt/hostedtoolcache/uv")
ARCHIVE_REMOVAL = ["rm", "-f", ARCHIVE_NAME]


def cleanup_script(root: Path) -> str:
    """Return the shell script the shared free-disk-space action runs."""
    action = yaml.safe_load((root / ACTION_PATH).read_text())
    return action["runs"]["steps"][0]["run"].strip()


def without_comment(line: str) -> str:
    """Cut a line where Bash starts a comment: an unquoted `#` that begins a word."""
    quote = ""
    escaped = False
    for index, character in enumerate(line):
        if escaped:
            escaped = False
        elif character == "\\" and quote != "'":
            escaped = True
        elif quote:
            quote = "" if character == quote else quote
        elif character in "'\"":
            quote = character
        elif character == "#" and (index == 0 or line[index - 1].isspace()):
            return line[:index]
    return line


def shell_commands(script: str) -> list[list[str]] | None:
    """Split a script into the words of each line as Bash reads them.

    Bash deletes a backslash-newline, also inside a word, drops comments and
    removes quotes. ``None`` means a line could not be parsed.
    """
    commands = []
    for line in script.replace("\\\n", "").splitlines():
        try:
            commands.append(shlex.split(without_comment(line)))
        except ValueError:
            return None
    return commands


def cleanup_errors(script: str) -> list[str]:
    """Report cleanup paths that would delete a tool later steps install.

    Shell quoting is applied first, so a quoted path is judged like a bare one.
    """
    commands = shell_commands(script)
    if commands is None:
        return [f"{ACTION_PATH}: the cleanup script cannot be parsed as shell words"]
    words = [word for command in commands for word in command]
    # Not the root: `df -h /` names it, and no cleanup deletes it.
    kept = [KEPT_TOOL, *KEPT_TOOL.parents][:-1]
    errors = []
    for word in words:
        if not word.startswith("/"):
            continue
        pattern = word.rstrip("/") or "/"
        inside = PurePosixPath(pattern).is_relative_to(KEPT_TOOL)
        if inside or any(fnmatchcase(str(path), pattern) for path in kept):
            errors.append(
                f"{ACTION_PATH}: the cleanup names {word}, which deletes "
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


def removes_archive(step: dict[str, Any]) -> bool:
    """Whether a step always runs the removal command itself, on its own line."""
    commands = shell_commands(str(step.get("run", "")))
    return step.get("if") == "always()" and ARCHIVE_REMOVAL in (commands or [])


def archive_errors(location: str, steps: list[dict[str, Any]]) -> list[str]:
    """Report a pool build save that runs while the packed archive is on disk."""
    errors = []
    packed = False
    saved_at_job_end = None
    for step in steps:
        run = str(step.get("run", ""))
        if PACK_COMMAND in run:
            packed = True
        elif removes_archive(step):
            packed = False
        elif caches_pool_build(step, COMBINED_ACTION):
            saved_at_job_end = step
        elif packed and caches_pool_build(step, SAVING_ACTION):
            errors.append(archive_error(location, step))
    if packed and saved_at_job_end is not None:
        errors.append(archive_error(location, saved_at_job_end))
    return errors


def archive_error(location: str, step: dict[str, Any]) -> str:
    """Describe a save that would write beside the packed archive."""
    return (
        f"{location}: step {step.get('name', step['uses'])!r} saves the pool "
        f"build cache while {ARCHIVE_NAME} is still on disk; add a step with "
        f"`if: always()` that runs `{shlex.join(ARCHIVE_REMOVAL)}` after the archive "
        f"is uploaded"
    )


def frees_disk(step: dict[str, Any], script: str) -> bool:
    """Whether a step runs the shared cleanup, as the action or an exact copy."""
    if step.get("uses") == ACTION_REFERENCE:
        return True
    return str(step.get("run", "")).strip() == script


def job_errors(location: str, steps: list[dict[str, Any]], script: str) -> list[str]:
    """Report a missing, late, or drifted cleanup step in one job."""
    errors = []
    for step in steps:
        run = str(step.get("run", ""))
        if CLEANUP_MARKER in run and run.strip() != script:
            errors.append(
                f"{location}: inline disk cleanup differs from {ACTION_PATH}; "
                f"use `uses: {ACTION_REFERENCE}` or copy its script exactly"
            )
    cleanup_conditions = []
    for step in steps:
        if frees_disk(step, script):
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
    script = cleanup_script(root)
    errors = cleanup_errors(script)
    for path in sorted((root / ".github/workflows").glob("*.y*ml")):
        workflow = yaml.safe_load(path.read_text()) or {}
        for name, job in (workflow.get("jobs") or {}).items():
            location = f"{path.relative_to(root)} job {name}"
            steps = job.get("steps") or []
            errors.extend(job_errors(location, steps, script))
            errors.extend(archive_errors(location, steps))
    return errors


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
