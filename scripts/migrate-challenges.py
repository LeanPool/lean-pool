"""Generate paired project sources from compiled card declarations.

Run in a built checkout, using the Python tooling environment:

    PYTHONPATH=python python scripts/migrate-challenges.py --projects PROJECT ...

Review the generated statements and run the pinned challenge checker after
building the sources. Add genuine theorems to construction-only cards before
running this script. When the printer emits a generated proof name, use a
source-level statement with an explicit proof or a stable named lemma.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

from lean_pool.challenges import project_names  # noqa: E402
from lean_pool.registry import load_document  # noqa: E402
from lean_pool.validation_cache import run_ordered, validation_workers  # noqa: E402

HEADER = """\
/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

"""
CONTEXT = """\
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair
"""
GENERATED_PROOF = re.compile(r"\._?proof_\d[\d_]*(?![\w'])")


def declarations(project: str, names: list[str]) -> list[dict[str, Any]]:
    """Read theorem types and origins from the built project."""
    result = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "--run",
            "scripts/PrintChallengeStatements.lean",
            f"LeanPool.{project}.Imports",
            *names,
        ],
        capture_output=True,
        text=True,
        timeout=600,
        check=False,
    )
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    records = json.loads(result.stdout)
    absent = [record["name"] for record in records if record["kind"] == "missing"]
    if absent:
        raise ValueError(f"unresolved card declarations {absent}")
    return [record for record in records if record["kind"] == "theorem"]


def theorem_source(
    record: dict[str, Any], alias: str, proof: str, rendering: str
) -> str:
    """Print the explicit telescope as a theorem type in a common surface."""
    statement = record[rendering]
    if match := GENERATED_PROOF.search(statement):
        raise ValueError(
            f"{record['name']} includes the generated proof {match[0][1:]}. "
            "Write the shared statement with an explicit proof or a stable named lemma."
        )
    # Delaboration sometimes prints binders used only in inferred arguments.
    binders = re.compile(r"(?P<opening>[(\[{⦃])(?P<name>[^\W\d][\w'₀-₉]*) :(?![=]) ?")

    def mark_implicit(match: re.Match[str]) -> str:
        name = match["name"]
        occurrences = re.findall(rf"(?<![\w']){re.escape(name)}(?![\w'])", statement)
        if len(occurrences) != 1 or name.startswith("_"):
            return match[0]
        if match["opening"] == "[" and re.fullmatch(r"inst(?:_\d+)?", name):
            return "["
        return f"{match['opening']}_{name} : "

    statement = binders.sub(mark_implicit, statement)
    levels = [
        name
        for name in record["universes"]
        if re.search(rf"(?<![\w']){re.escape(name)}(?![\w'])", statement)
    ]
    universe = ".{" + ", ".join(levels) + "}" if levels else ""
    body = "\n".join("    " + line for line in statement.splitlines())
    return f"\npublic theorem {alias}{universe} :\n{body} :=\n  {proof}\n"


def render_pair(results: list[dict[str, Any]], rendering: str) -> tuple[str, str]:
    """Use a single template so only the proof terms can differ."""
    imports = sorted({module for record in results for module in record["imports"]})
    context = HEADER + "".join(f"public import {name}\n" for name in imports) + CONTEXT
    counters: Counter[str] = Counter()
    names = []
    for record in results:
        stem = re.sub(r"[^\w']", "_", record["name"].split(".")[-1])[:64].rstrip("_")
        counters[stem] += 1
        suffix = f"_{counters[stem]}" if counters[stem] > 1 else ""
        names.append("problem_" + stem + suffix)
    challenge = context + "".join(
        theorem_source(record, alias, "sorry", rendering)
        for record, alias in zip(results, names, strict=True)
    )
    submission = context + "".join(
        theorem_source(record, alias, "_root_." + record["name"], rendering)
        for record, alias in zip(results, names, strict=True)
    )
    return challenge, submission


def generate(project: str, main: list[str], rendering: str, overwrite: bool) -> str:
    """Write both sources together after finding all of the card's theorems."""
    try:
        directory = Path("LeanPool") / project
        paths = [directory / name for name in ("Challenge.lean", "Submission.lean")]
        if not overwrite and any(path.exists() for path in paths):
            return f"{project}: already has pair files (use --overwrite to regenerate)"
        records = declarations(project, main)
        if not records:
            return f"{project}: add a substantive theorem to the project card"
        expected_prefix = f"LeanPool.{project}"
        if any(
            record["module"] != expected_prefix
            and not record["module"].startswith(expected_prefix + ".")
            for record in records
        ):
            return f"{project}: a card theorem is defined outside this project"
        directory.mkdir(exist_ok=True)
        for path, source in zip(paths, render_pair(records, rendering), strict=True):
            path.write_text(source, encoding="utf-8")
    except (ValueError, OSError, subprocess.TimeoutExpired) as error:
        return f"{project}: {error}"
    return ""


def main() -> int:
    """Generate from the selected cards, with a deterministic output order."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--projects", nargs="+", required=True)
    parser.add_argument(
        "--rendering",
        default="statement",
        choices=("statement", "withUniverses", "withoutNotation", "explicit"),
    )
    parser.add_argument("--overwrite", action="store_true")
    args = parser.parse_args()
    cards = project_names(load_document(Path("LeanPool/projects"))["projects"])
    projects = sorted(set(args.projects))
    if unknown := set(projects) - cards.keys():
        parser.error("unregistered projects: " + ", ".join(sorted(unknown)))
    jobs = [
        lambda project=project: generate(
            project, cards[project], args.rendering, args.overwrite
        )
        for project in projects
    ]
    failures = list(filter(None, run_ordered(jobs, validation_workers())))
    for failure in failures:
        print(failure, file=sys.stderr)
    print(f"Generated {len(projects) - len(failures)} challenge/submission pairs.")
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
