"""Validate the registered Lean Pool challenge and submission pairs."""

from __future__ import annotations

import argparse
import hashlib
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

from lean_pool.registry import load_document
from lean_pool.validation_cache import (
    Check,
    ValidationCache,
    read_receipts,
    run_ordered,
    unit_name,
    validation_workers,
    write_receipts,
)

PAIR_FILES = ("Challenge.lean", "Submission.lean")
CHECKER = "scripts/ci/CheckChallengePair.lean"
PAIR_CACHE = Path(".lake/build/challenge-validation/v1")
# Main saves the pool build only when a Lean source has changed, but the lint and
# quality passes after every run. A second copy beside those keeps the pairs' passes
# when only a checker has changed.
SAVED_PASSES = Path(".lake/validation-cache/v1/challenges")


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


def _pair_errors(root: Path, project: str, declarations: list[str]) -> list[str]:
    if error := check_pair(root, project, declarations):
        return [error]
    return []


def _save_passes(root: Path, cache: ValidationCache, projects: set[str]) -> None:
    """Save this run's passes twice, keeping saved ones of projects it left out."""
    cache.save()
    saved = read_receipts(root / SAVED_PASSES / "passes.json")
    others = {
        key: receipt
        for key, receipt in saved.items()
        if unit_name(key.split(":")[1]) not in projects
    }
    write_receipts(root / SAVED_PASSES, others | cache.used)


def check_pairs(root: Path, projects: dict[str, list[str]]) -> tuple[list[str], int]:
    """Recheck pairs whose sources, declarations, or import inputs have changed."""
    cache = ValidationCache(root, root / PAIR_CACHE)
    cache.receipts |= read_receipts(root / SAVED_PASSES / "passes.json")
    checks = []
    for project, declarations in sorted(projects.items()):
        challenge = root / "LeanPool" / project / "Challenge.lean"
        # The checker can load the project index to resolve a card declaration
        # that was not imported by Submission. Both import closures matter.
        modules = [f"LeanPool.{project}.{name}" for name in ("Submission", "Imports")]
        checks.append(
            Check(
                "challenge",
                modules,
                lambda project=project, declarations=declarations: _pair_errors(
                    root, project, declarations
                ),
                {
                    "challenge": hashlib.sha256(challenge.read_bytes()).hexdigest(),
                    "declarations": declarations,
                },
            )
        )
    errors = [error for outcome in cache.check_all(checks) for error in outcome]
    if not errors:
        _save_passes(root, cache, set(projects))
    return errors, cache.hits


def main() -> int:
    """Check coverage and validate every pair, or check named pairs locally."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--project", action="append", default=[])
    parser.add_argument(
        "--units",
        nargs="+",
        default=[],
        help="Check every pair's files, but validate only these projects' pairs, "
        "reusing and saving passes like a whole-pool run.",
    )
    args = parser.parse_args()
    root = args.repo.resolve()
    document = load_document(root / "LeanPool/projects")
    projects = project_names(document["projects"])
    if unknown := sorted({*args.project, *args.units} - projects.keys()):
        parser.error("unknown projects: " + ", ".join(unknown))
    errors = [] if args.project else path_errors(root, set(projects))
    if errors:
        print("\n".join(errors))
        return 1
    reused = 0
    if args.project:
        chosen = sorted(set(args.project))
        checks: list[Callable[[], str]] = [
            lambda project=project: check_pair(root, project, projects[project])
            for project in chosen
        ]
        errors = list(filter(None, run_ordered(checks, validation_workers())))
    else:
        chosen = sorted(set(args.units)) or list(projects)
        errors, reused = check_pairs(root, {name: projects[name] for name in chosen})
    if errors:
        print("\n".join(errors))
        return 1
    print(f"Validated {len(chosen)} challenge/submission pairs ({reused} reused).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
