"""Assemble the minimal Lean file of every main declaration in a site.

The files come from the builder module that the browser uses
(``scripts/exposition/build-minimal.mjs``). One Node process builds all the
files of a project, because parsing the project's data can take longer than
building a file from it.
"""

from __future__ import annotations

import logging
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import dropwhile, takewhile
from pathlib import Path

from lean_pool.registry import load_document

logger = logging.getLogger(__name__)

FAILURE_CHARACTERS = 200
# A shard compiles several files at once, and one this large can take the memory of
# the whole runner. On December 29, 2026 the targets of ErdosNesetril had 144 MB each,
# and no other file had more than 8 MB.
MAXIMUM_FILE_BYTES = 32 * 1024**2
IMPORT = "import "
# Modules that come with the toolchain; no Lake package builds them.
TOOLCHAIN_ROOTS = frozenset({"Init", "Lake", "Lean", "Std"})


@dataclass(frozen=True)
class Target:
    """One declaration whose minimal file is verified."""

    project: str
    name: str


@dataclass(frozen=True)
class AssemblyFailure:
    """Why a target has no minimal file."""

    stage: str  # "resolve" | "build"
    detail: str


def registered_targets(repo_root: Path) -> list[Target]:
    """List every project card's ``main_declarations`` in registry order."""
    registry = load_document(repo_root / "LeanPool" / "projects.yml")
    return [
        Target(entry["entry_module"].split(".")[-1], name)
        for entry in registry.get("projects", [])
        if entry.get("entry_module")
        for name in entry.get("main_declarations") or []
    ]


def project_data(site_dir: Path, project: str) -> Path:
    """Locate the data that a project's minimal files are built from."""
    return site_dir / "data" / "projects" / f"{project}.json.gz"


def _json_bytes(path: Path) -> int:
    """Read how long a file was before compression, which ends a gzip file."""
    with path.open("rb") as compressed:
        compressed.seek(-4, os.SEEK_END)
        return int.from_bytes(compressed.read(4), "little")


def target_path(out_dir: Path, index: int, target: Target) -> Path:
    """Name the file of the target at ``index`` in the run's target list."""
    name = target.name.replace(".", "_")
    return out_dir / f"{index:03d}-{target.project}-{name}.lean"


def imported_modules(text: str) -> list[str]:
    """Read the modules that an assembled file imports.

    The builder writes the imports as one block of lines below a comment, and
    Lean accepts imports nowhere else.
    """
    below_comment = dropwhile(
        lambda line: not line.startswith(IMPORT), text.splitlines()
    )
    block = takewhile(lambda line: line.startswith(IMPORT), below_comment)
    return [line.removeprefix(IMPORT).strip() for line in block]


def _run_builder(
    repo_root: Path, site_dir: Path, project: str, files: list[tuple[Target, Path]]
) -> subprocess.CompletedProcess[str]:
    """Build one project's files in one Node process."""
    command = ["node", str(repo_root / "scripts" / "exposition" / "build-minimal.mjs")]
    command += [str(site_dir), str(repo_root), project]
    for target, path in files:
        command += [target.name, str(path)]
    return subprocess.run(command, capture_output=True, text=True, check=False)


def _assemble_project(
    repo_root: Path, site_dir: Path, project: str, files: list[tuple[Target, Path]]
) -> dict[Path, AssemblyFailure]:
    """Build one project's files; explain each one that could not be built.

    A target that failed beside others runs again alone, so that its outcome
    and message are those of a build of nothing else.
    """
    for _, path in files:
        path.unlink(missing_ok=True)
    if len(files) > 1:
        _run_builder(repo_root, site_dir, project, files)
    failures = {}
    for target, path in files:
        if not path.is_file():
            result = _run_builder(repo_root, site_dir, project, [(target, path)])
            if result.returncode != 0:
                stage = "resolve" if result.returncode == 2 else "build"
                detail = result.stderr.strip()[:FAILURE_CHARACTERS]
                failures[path] = AssemblyFailure(stage, detail)
                continue
        size = path.stat().st_size
        if size > MAXIMUM_FILE_BYTES:
            detail = f"{size / 1e6:.0f} MB is too large to compile"
            failures[path] = AssemblyFailure("build", detail)
            path.unlink()
    return failures


def assemble(
    repo_root: Path,
    site_dir: Path,
    files: list[tuple[Target, Path]],
    jobs: int,
) -> dict[Path, AssemblyFailure]:
    """Build every file, one process per project; return those that failed.

    The projects with the most data start first, so that none of them is left
    running alone at the end.
    """
    by_project: dict[str, list[tuple[Target, Path]]] = {}
    for target, path in files:
        by_project.setdefault(target.project, []).append((target, path))
    largest_first = sorted(
        by_project,
        key=lambda project: _json_bytes(project_data(site_dir, project)),
        reverse=True,
    )
    failures: dict[Path, AssemblyFailure] = {}
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        for failed in executor.map(
            lambda project: _assemble_project(
                repo_root, site_dir, project, by_project[project]
            ),
            largest_first,
        ):
            failures.update(failed)
    return failures
