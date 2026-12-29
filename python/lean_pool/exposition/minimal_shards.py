"""Plan which job compiles which minimal file, and join what the jobs report.

The plan lists every target with what is already known about it: why it has no
file, the saved result of an identical file, or the shard that compiles it. The
join accepts exactly one report of every planned shard, with exactly the files
planned for it, so a file that nobody compiled can never look verified.
"""

from __future__ import annotations

import hashlib
import json
import math
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path

from lean_pool.exposition.minimal_compile import describe
from lean_pool.exposition.minimal_files import AssemblyFailure, Target

VERSION = 1
MAX_SHARDS = 10
# Compile time, added up over the files, that is worth a runner of its own: with
# three files at once it takes seven minutes, after five minutes of setup.
SHARD_SECONDS = 1200
# What a file costs before anything is known about it: importing Mathlib, and
# elaborating its own text. A sample of 240 files took half of this on another
# machine, in the same proportion.
IMPORT_SECONDS = 5.0
SECONDS_PER_KIBIBYTE = 0.1
ASSEMBLY_STAGES = ("resolve", "build")


class CoverageError(Exception):
    """The reports do not cover exactly the planned targets."""


@dataclass
class PlannedFile:
    """One target of a run and what is known about its minimal file.

    ``stage`` is empty until the outcome is known. ``message`` is the compiler's,
    with a placeholder for ``path``, and ``seconds`` is how long it took. ``key``
    names the result for later runs; it is empty if they may not reuse it.
    """

    project: str
    name: str
    path: str
    stage: str = ""
    message: str = ""
    seconds: float = 0.0
    key: str = ""
    shard: str = ""

    def settle(self, result: dict) -> None:
        """Take over a compilation's outcome from a report or a saved result."""
        self.stage = result["stage"]
        self.message = result["message"]
        self.seconds = result["seconds"]


@dataclass
class Plan:
    """Every target of a run, and the projects that had no data to build from."""

    files: list[PlannedFile]
    projects_without_data: list[str]

    @property
    def shards(self) -> list[str]:
        """Name the shards that have files to compile."""
        return sorted({file.shard for file in self.files if file.shard})

    def digest(self) -> str:
        """Identify the plan that a shard's report answers."""
        return hashlib.sha256(self.to_json().encode()).hexdigest()

    def to_json(self) -> str:
        """Serialize the plan for the jobs that carry it out."""
        return json.dumps({"version": VERSION, **asdict(self)}, indent=1)

    @classmethod
    def from_json(cls, text: str) -> Plan:
        """Read a plan written by this version of the module."""
        document = json.loads(text)
        if document["version"] != VERSION:
            raise ValueError(f"unsupported plan version: {document['version']}")
        files = [PlannedFile(**file) for file in document["files"]]
        return cls(files, document["projects_without_data"])


def plan_files(
    files: list[tuple[Target, Path]],
    failures: dict[Path, AssemblyFailure],
    keys: dict[Path, str],
    results: dict[str, dict],
) -> list[PlannedFile]:
    """Settle the targets whose outcome is known; leave the others open."""
    planned = []
    for target, path in files:
        file = PlannedFile(target.project, target.name, str(path))
        if path in failures:
            file.stage, file.message = failures[path].stage, failures[path].detail
        else:
            file.key = keys[path]
            saved = results.get(file.key) if file.key else None
            if saved is not None:
                file.settle(saved)
        planned.append(file)
    return planned


def estimated_seconds(
    file: PlannedFile, size: int, seconds: dict[tuple[str, str], float]
) -> float:
    """Predict a file's compile time from its last one, or else from its size."""
    return seconds.get(
        (file.project, file.name),
        IMPORT_SECONDS + SECONDS_PER_KIBIBYTE * size / 1024,
    )


def assign_shards(costs: list[tuple[PlannedFile, float]]) -> None:
    """Give each file to the shard with the least work, costliest file first."""
    total = sum(cost for _, cost in costs)
    count = min(MAX_SHARDS, len(costs), max(1, math.ceil(total / SHARD_SECONDS)))
    loads = [0.0] * count
    for file, cost in sorted(costs, key=lambda item: item[1], reverse=True):
        lightest = loads.index(min(loads))
        loads[lightest] += cost
        file.shard = f"{lightest + 1:02d}"


def job_matrix(plan: Plan) -> dict:
    """Build the matrix of the compile job.

    A matrix without entries is an error in Actions, so a plan with nothing to
    compile names a shard that the job's own condition then skips.
    """
    return {"include": [{"shard": shard} for shard in plan.shards or ["none"]]}


def _shard_errors(plan: Plan, reports: list[dict]) -> list[str]:
    """Say which shards did not report once on this plan."""
    counts = Counter(report["shard"] for report in reports)
    errors = [
        f"shard {shard} reported {counts[shard]} times, not once"
        for shard in plan.shards
        if counts[shard] != 1
    ]
    errors += [
        f"shard {shard} is not in the plan"
        for shard in sorted(set(counts) - set(plan.shards))
    ]
    digest = plan.digest()
    errors += [
        f"shard {report['shard']} reports on another plan"
        for report in reports
        if report["plan"] != digest
    ]
    return errors


def _file_errors(plan: Plan, reports: list[dict]) -> list[str]:
    """Say which files a shard left out, repeated or added."""
    planned = Counter(
        (file.shard, file.project, file.name, file.path)
        for file in plan.files
        if file.shard
    )
    reported = Counter(
        (report["shard"], result["project"], result["name"], result["path"])
        for report in reports
        for result in report["results"]
    )
    errors = [
        f"shard {shard} did not report {project}/{name}"
        for shard, project, name, _ in (planned - reported)
    ]
    errors += [
        f"shard {shard} reported {project}/{name}, which it was not given"
        for shard, project, name, _ in (reported - planned)
    ]
    return errors


def coverage_errors(plan: Plan, registered: list[Target]) -> list[str]:
    """Compare the plan with the registry, independently of the job that planned."""
    expected = Counter(
        (target.project, target.name)
        for target in registered
        if target.project not in plan.projects_without_data
    )
    planned = Counter((file.project, file.name) for file in plan.files)
    return [
        f"{project}/{name} is not planned" for project, name in (expected - planned)
    ] + [
        f"{project}/{name} is planned but not registered"
        for project, name in (planned - expected)
    ]


def join_reports(plan: Plan, reports: list[dict], registered: list[Target]) -> None:
    """Settle the open files from the shards' reports.

    Raises:
        CoverageError: A target, shard or file is missing, repeated or unplanned.
    """
    errors = (
        coverage_errors(plan, registered)
        or _shard_errors(plan, reports)
        or _file_errors(plan, reports)
    )
    if errors:
        raise CoverageError("\n".join(errors))
    results = {
        result["path"]: result for report in reports for result in report["results"]
    }
    for file in plan.files:
        if file.shard:
            file.settle(results[file.path])
            if not results[file.path]["reusable"]:
                file.key = ""
    unsettled = [f"{file.project}/{file.name}" for file in plan.files if not file.stage]
    if unsettled:
        raise CoverageError(f"no outcome for {', '.join(unsettled)}")


def reusable_results(plan: Plan) -> dict[str, dict]:
    """Collect what later runs may reuse; files that are gone are not carried on."""
    return {
        file.key: {
            "project": file.project,
            "name": file.name,
            "stage": file.stage,
            "message": file.message,
            "seconds": file.seconds,
        }
        for file in plan.files
        if file.key
    }


def run_report(plan: Plan) -> dict:
    """Summarize a settled plan: the totals, and every file that did not pass."""
    failed = [file for file in plan.files if file.stage != "pass"]
    failed.sort(key=lambda file: file.stage not in ASSEMBLY_STAGES)
    return {
        "total": len(plan.files),
        "passed": len(plan.files) - len(failed),
        "failures": [
            {
                "project": file.project,
                "name": file.name,
                "stage": file.stage,
                "detail": describe(file.message, file.path),
            }
            for file in failed
        ],
    }
