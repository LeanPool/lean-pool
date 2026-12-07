"""Validate the registered Lean Pool challenge and submission pairs."""

from __future__ import annotations

import argparse
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

from lean_pool.registry import load_document
from lean_pool.validation_cache import run_ordered, validation_workers

PAIR_FILES = ("Challenge.lean", "Submission.lean")
CHECKER = "scripts/ci/CheckChallengePair.lean"


def project_names(cards: list[dict[str, Any]]) -> dict[str, list[str]]:
    """Index each card's main declarations by its top-level project name."""
    return {
        card["entry_module"].split(".")[1]: card["main_declarations"] for card in cards
    }


def path_errors(root: Path, projects: set[str]) -> list[str]:
    """Require exactly the two reserved files at the top of each project."""
    pool = root / "LeanPool"
    expected = {pool / name / filename for name in projects for filename in PAIR_FILES}
    actual = {path for filename in PAIR_FILES for path in pool.rglob(filename)}
    return [
        f"{path.relative_to(root)}: missing required challenge pair file"
        for path in sorted(expected)
        if not path.is_file() or path.is_symlink()
    ] + [
        f"{path.relative_to(root)}: reserved filename outside a registered project root"
        for path in sorted(actual - expected)
    ]


def check_pair(root: Path, project: str, declarations: list[str]) -> str:
    """Use Lean's parser and elaborator for proof shapes and reference resolution."""
    try:
        result = subprocess.run(
            ["lake", "env", "lean", "--run", CHECKER, project, *declarations],
            cwd=root,
            capture_output=True,
            text=True,
            timeout=600,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return f"{project}: pair validation exceeded 600 seconds"
    output = (result.stdout + result.stderr).strip()
    if result.returncode or output:
        return f"{project}: {output or f'Lean exited with status {result.returncode}'}"
    return ""


def main() -> int:
    """Check coverage and validate every pair, or check named pairs locally."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--project", action="append", default=[])
    args = parser.parse_args()
    root = args.repo.resolve()
    document = load_document(root / "LeanPool/projects")
    projects = project_names(document["projects"])
    if unknown := sorted(set(args.project) - projects.keys()):
        parser.error("unknown projects: " + ", ".join(unknown))
    errors = [] if args.project else path_errors(root, set(projects))
    if errors:
        print("\n".join(errors))
        return 1
    chosen = sorted(set(args.project) or projects.keys())
    checks: list[Callable[[], str]] = [
        lambda project=project: check_pair(root, project, projects[project])
        for project in chosen
    ]
    errors = list(filter(None, run_ordered(checks, validation_workers())))
    if errors:
        print("\n".join(errors))
        return 1
    print(f"Validated {len(checks)} challenge/submission pairs.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
