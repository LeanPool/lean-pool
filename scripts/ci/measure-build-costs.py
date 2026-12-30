"""Measure per-project build cost from Lake logs, for `plan-build-shards.py`.

Sums the `✔ [i/n] Built LeanPool.<Project>… (Ns)` lines of a cold build
into CPU seconds per pool project and prints `build-costs.json`:

    python3 scripts/ci/measure-build-costs.py --run <run id> \
        > scripts/ci/build-costs.json
    python3 scripts/ci/measure-build-costs.py shard-*.log > build-costs.json

Use a full-pool sharded run (cold cache, toolchain bump, `force_full`):
a warm run replays cached modules and under-reports their cost. Projects
absent from the logs are left out; the planner estimates them from
source size.

A whole-pool cold run happens only at a toolchain bump, so by the next
bump the table lacks every project imported since, and the size estimate
is far off for certificate-heavy projects. `--fill-missing` adds those
projects without a cold run, each from the runs of the pull requests that
changed it, where CI compiled its files:

    python3 scripts/ci/measure-build-costs.py --fill-missing

It rewrites the table in place, keeps every existing entry, and leaves
out a project whose runs do not cover enough of its sources.

Only stdlib (plus the `gh` CLI for `--run` and `git` for
`--fill-missing`) is used, like the planner.
"""

import argparse
import functools
import json
import os
import re
import subprocess
import sys
import threading
import time
from collections import Counter
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

BUILT_LINE = re.compile(r"Built (LeanPool\.[^\s:]+) \((\d+(?:\.\d+)?)(ms|s)\)")
REPOSITORY_ROOT = Path(__file__).resolve().parents[2]
BUILD_COSTS_PATH = Path(__file__).with_name("build-costs.json")
LEAN_WORKFLOW = "lean_action_ci.yml"
DESCRIPTION = (
    "Seconds per pool project in a cold CI build: the elapsed build times of "
    "its modules, summed from Lake's `Built` lines. Regenerate with "
    "scripts/ci/measure-build-costs.py. "
    "`source` is the whole-pool run; a project imported after it is measured "
    "from the runs of the pull requests that changed it (`--fill-missing`)."
)
# A squash merge through the queue ends its subject with the pull request.
MERGED_SUBJECT = re.compile(r"\(#(\d+)\)$")
# Below this share of a project's source bytes the sum says little about the
# project, and an understated cost unbalances a shard more than the planner's
# size estimate does.
MINIMUM_COVERAGE = 0.8
# A merge that changed more units than this is a repository-wide change (a
# new file in every project, a toolchain bump), not work on one project.
REPOSITORY_WIDE_UNITS = 5
# Runs of one pull request read before giving up on the modules still unseen.
MAXIMUM_RUNS = 40
# Set once GitHub refuses a request for its rate limit. Every later request
# would be refused too, and other users of the same token are waiting for the
# limit to lift, so the remaining lookups stop without asking.
RATE_LIMITED = threading.Event()


def project_seconds(lines: Iterable[str]) -> dict[str, int]:
    """Sum Lake's per-module build times by pool project.

    A module `LeanPool.P` or `LeanPool.P.…` belongs to project `P`, which
    covers both a project directory with its umbrella module and a
    single-file project. Facet lines such as `LeanPool.P:c.o` are skipped:
    the pool build compiles no native code.
    """
    totals: Counter[str] = Counter()
    for line in lines:
        match = BUILT_LINE.search(line)
        if match is None:
            continue
        module, value, unit = match.groups()
        seconds = float(value) / 1000 if unit == "ms" else float(value)
        totals[module.split(".")[1]] += seconds
    return {name: round(seconds) for name, seconds in sorted(totals.items())}


def gh(arguments: list[str]) -> str:
    """Run a `gh` command, retrying GitHub's transient 5xx failures.

    A missing resource (an expired log, a deleted run) stays missing and a
    reached rate limit stays reached, so both are reported at once instead
    of after two waits.
    """
    command = ["gh", *arguments]
    for attempt in range(3):
        if RATE_LIMITED.is_set():
            raise subprocess.CalledProcessError(1, command, stderr="rate limited\n")
        try:
            return subprocess.check_output(
                command, text=True, errors="replace", stderr=subprocess.PIPE
            )
        except subprocess.CalledProcessError as error:
            message = error.stderr or ""
            if "rate limit" in message.lower():
                RATE_LIMITED.set()
            missing = re.search(r"HTTP 4(04|10)\b", message) is not None
            if attempt == 2 or missing or RATE_LIMITED.is_set():
                sys.stderr.write(message)
                raise
            time.sleep(10 * (attempt + 1))
    raise AssertionError("unreachable")


def shard_logs(run_id: str, repository: str) -> list[str]:
    """Download the `Build shard` job logs of a workflow run."""
    jobs = gh(
        [
            "run",
            "view",
            run_id,
            "--repo",
            repository,
            "--json",
            "jobs",
            "--jq",
            '.jobs[] | select(.name | startswith("Build shard")) | .databaseId',
        ]
    ).split()
    if not jobs:
        raise SystemExit(f"run {run_id} has no `Build shard` jobs")
    return [gh(["api", f"repos/{repository}/actions/jobs/{job}/logs"]) for job in jobs]


def module_seconds(lines: Iterable[str]) -> dict[str, float]:
    """Read Lake's build time of each pool module in one run's logs.

    A module built by two jobs of the run counts at the longer time.
    """
    longest: dict[str, float] = {}
    for line in lines:
        match = BUILT_LINE.search(line)
        if match is None:
            continue
        module, value, unit = match.groups()
        seconds = float(value) / 1000 if unit == "ms" else float(value)
        longest[module] = max(seconds, longest.get(module, 0.0))
    return longest


def unit_modules(root: Path) -> dict[str, dict[str, int]]:
    """Map each pool build unit to its modules and their source bytes.

    Units are the planner's (`unit_sources` in `plan-build-shards.py`): a
    project directory with its umbrella module, or a bare top-level module.
    """
    units: dict[str, dict[str, int]] = {}
    for entry in (root / "LeanPool").iterdir():
        if entry.is_dir() and entry.name != "projects":
            sources = list(entry.rglob("*.lean"))
            umbrella = entry.with_suffix(".lean")
            if umbrella.exists():
                sources.append(umbrella)
            name = entry.name
        elif entry.suffix == ".lean" and not entry.with_suffix("").is_dir():
            sources, name = [entry], entry.stem
        else:
            continue
        units[name] = {
            ".".join(path.relative_to(root).with_suffix("").parts): path.stat().st_size
            for path in sources
        }
    return units


def git(root: Path, *arguments: str) -> str:
    """Run a `git` command in the checkout at `root`."""
    return subprocess.check_output(["git", "-C", str(root), *arguments], text=True)


@functools.cache
def files_changed(root: Path, commit: str) -> tuple[tuple[str, str], ...]:
    """List a commit's changes under `LeanPool/` as (status letter, path)."""
    # A renamed file is a new module name, so it counts as added.
    changes = git(
        root,
        "diff-tree",
        "--no-commit-id",
        "-r",
        "--no-renames",
        "--name-status",
        commit,
        "--",
        "LeanPool",
    )
    return tuple(tuple(line.split("\t", 1)) for line in changes.splitlines())


def unit_of(name: str) -> str:
    """Name the pool unit a path under `LeanPool/` belongs to."""
    return Path(name).parts[1].removesuffix(".lean")


def unit_history(root: Path, unit: str) -> tuple[list[int], set[str]]:
    """Find the pull requests that changed a unit, and the modules they never built.

    Every merge that changed the unit's files counts, oldest first: an
    extension adds modules the import never compiled, and an optimization
    recompiles what it made cheaper. A repository-wide merge does not count:
    its runs are hundreds of large logs with little of any one project. The
    modules such a merge added are returned instead, as ones no run of the
    unit's own pull requests can show. A shallow checkout would name the
    pull request of its oldest commit for every unit, so the caller must
    refuse one.

    Returns:
        The pull request numbers and the modules added outside them.
    """
    # A project directory and its umbrella module, or a bare top-level module.
    paths = [f"LeanPool/{unit}", f"LeanPool/{unit}.lean"]
    history = git(root, "log", "--reverse", "--format=%H %s", "--", *paths)
    numbers: list[int] = []
    outside: set[str] = set()
    for line in history.splitlines():
        commit, _, subject = line.partition(" ")
        changes = files_changed(root, commit)
        units = {unit_of(name) for _, name in changes} - {"projects"}
        match = MERGED_SUBJECT.search(subject)
        if match and len(units) <= REPOSITORY_WIDE_UNITS:
            numbers.append(int(match.group(1)))
            continue
        outside |= {
            ".".join(Path(name).with_suffix("").parts)
            for status, name in changes
            if status == "A" and name.endswith(".lean") and unit_of(name) == unit
        }
    return numbers, outside


def own_runs(pull: dict, runs: list[dict]) -> list[int]:
    """Choose the runs that built a pull request, newest revision first.

    The listing is by branch name and dates, and another fork's branch of
    the same name can build the same project: a run counts only if it came
    from the pull request's own head repository and, where GitHub still
    names the pull requests of a run, names this one. Runs are ordered by
    run number, not by start: re-running an old run restarts it, and its
    timings are still those of the old revision.

    Args:
        pull: The pull request, as the API returns it.
        runs: Each run's ``id``, ``run_number``, ``repository`` (full name
            of its head repository) and ``pulls`` (pull request numbers).
    """
    head = (pull["head"].get("repo") or {}).get("full_name")
    chosen = [
        run
        for run in runs
        if head is not None
        and run["repository"] == head
        and (not run["pulls"] or pull["number"] in run["pulls"])
    ]
    chosen.sort(key=lambda run: run["run_number"], reverse=True)
    return [run["id"] for run in chosen]


def pull_request_logs(
    number: int, repository: str, maximum_runs: int = MAXIMUM_RUNS
) -> Iterator[list[str]]:
    """Yield the build logs of a pull request's Lean CI runs, newest first.

    Runs are listed by head branch between the pull request's opening and
    its merge, and `own_runs` keeps the pull request's own. Of each run's
    latest attempt, the jobs whose build step ran are read. A log that
    cannot be downloaded raises: without it the timings of an older run
    would pass for the most recent ones.
    """
    pull = json.loads(gh(["api", f"repos/{repository}/pulls/{number}"]))
    window = f"{pull['created_at']}..{pull['merged_at'] or pull['updated_at']}"
    listed = gh(
        [
            "api",
            "--method=GET",
            f"repos/{repository}/actions/workflows/{LEAN_WORKFLOW}/runs",
            "--raw-field=event=pull_request",
            f"--raw-field=branch={pull['head']['ref']}",
            f"--raw-field=created={window}",
            "--raw-field=per_page=100",
            "--jq=[.workflow_runs[] | {id, run_number,"
            " repository: .head_repository.full_name,"
            " pulls: [.pull_requests[].number]}]",
        ]
    )
    for run in own_runs(pull, json.loads(listed))[:maximum_runs]:
        jobs = gh(
            [
                "api",
                f"repos/{repository}/actions/runs/{run}/jobs?per_page=100",
                "--jq",
                # A job stopped before its build step compiled nothing and
                # may have no log at all.
                '.jobs[] | select([.steps[]? | select(.name | startswith("Build"))'
                ' | select(.conclusion != null and .conclusion != "skipped")]'
                " | length > 0) | .id",
            ]
        ).split()
        yield [
            gh(["api", f"repos/{repository}/actions/jobs/{job}/logs"]) for job in jobs
        ]


def covered_seconds(
    modules: dict[str, int],
    runs: Iterable[list[str]],
    unseen: frozenset[str] = frozenset(),
) -> tuple[float, float]:
    """Sum the most recent build time of each module over a unit's runs.

    One run rarely compiles a whole project: a failed build stops early and
    a later push compiles only what it edited. So each module counts once,
    and reading stops when every module the runs can show has been seen. The
    most recent build is the one of the merged source: earlier runs timed
    versions the pull request went on to change, and on the two costliest
    projects their longest times summed to half as much again as the final
    run.

    Args:
        modules: The unit's modules and their source bytes.
        runs: The build-job logs of each run, newest first.
        unseen: Modules that no run is expected to show. Reading does not
            wait for them, and they count as uncovered unless a run shows
            them after all.

    Returns:
        The summed seconds and the share of all the unit's source bytes
        that the timed modules make up.
    """
    latest: dict[str, float] = {}
    awaited = set(modules) - unseen
    for texts in runs:
        seen = module_seconds(line for text in texts for line in text.splitlines())
        for module, seconds in seen.items():
            if module in modules:
                latest.setdefault(module, seconds)
        if awaited <= latest.keys():
            break
    size = sum(modules.values())
    covered = sum(modules[module] for module in latest)
    return sum(latest.values()), covered / size if size else 0.0


def measure_unit(
    root: Path, unit: str, modules: dict[str, int], repository: str
) -> tuple[float, float] | str:
    """Measure one unit from the pull requests that changed it, or say why not.

    A file that a repository-wide merge put into every project is in none
    of those pull requests' runs. It is not waited for, and it lowers the
    coverage like any other source that was not timed.
    """
    try:
        numbers, outside = unit_history(root, unit)
        if not numbers:
            return "no pull request of its own in the unit's history"
        runs = (
            texts
            for number in reversed(numbers)
            for texts in pull_request_logs(number, repository)
        )
        return covered_seconds(modules, runs, frozenset(outside))
    except (subprocess.CalledProcessError, json.JSONDecodeError, KeyError) as error:
        return f"lookup failed: {error!r}"


def filled(
    seconds: dict[str, int],
    measurements: dict[str, tuple[float, float] | str],
    minimum_coverage: float = MINIMUM_COVERAGE,
) -> dict[str, int]:
    """Add sufficiently covered measurements to a table, changing no entry."""
    table = dict(seconds)
    for unit, measurement in sorted(measurements.items()):
        if unit in table:
            continue
        if isinstance(measurement, str):
            print(f"left out {unit}: {measurement}", file=sys.stderr)
            continue
        total, coverage = measurement
        if coverage < minimum_coverage:
            print(
                f"left out {unit}: runs cover {coverage:.0%} of its sources",
                file=sys.stderr,
            )
            continue
        table[unit] = round(total)
    return dict(sorted(table.items()))


def fill_missing(root: Path, table_path: Path, repository: str, workers: int) -> None:
    """Add unmeasured pool units to the table at `table_path`, in place."""
    if git(root, "rev-parse", "--is-shallow-repository").strip() == "true":
        raise SystemExit("--fill-missing needs full history: fetch it first")
    document = json.loads(table_path.read_text())
    units = unit_modules(root)
    missing = sorted(set(units) - set(document["seconds"]))
    measurements: dict[str, tuple[float, float] | str] = {}
    with ThreadPoolExecutor(max_workers=workers) as executor:
        results = executor.map(
            lambda unit: measure_unit(root, unit, units[unit], repository), missing
        )
        for unit, measurement in zip(missing, results, strict=True):
            measurements[unit] = measurement
            print(f"{unit}: {measurement}", file=sys.stderr, flush=True)
    seconds = filled(document["seconds"], measurements)
    added = len(seconds) - len(document["seconds"])
    print(f"added {added} of {len(missing)} unmeasured units", file=sys.stderr)
    if not added:
        return
    document = {**document, "description": DESCRIPTION, "seconds": seconds}
    temporary = table_path.with_name(table_path.name + ".new")
    temporary.write_text(json.dumps(document, indent=1) + "\n")
    os.replace(temporary, table_path)


def main() -> None:
    """Print measured build costs as JSON, or fill the table's gaps in place."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("logs", nargs="*", type=Path, help="Lake build logs")
    parser.add_argument("--run", help="workflow run whose shard logs to fetch")
    parser.add_argument("--repository", default="LeanPool/lean-pool")
    parser.add_argument(
        "--fill-missing",
        action="store_true",
        help="add unmeasured projects to the table from their import runs",
    )
    parser.add_argument("--table", type=Path, default=BUILD_COSTS_PATH)
    parser.add_argument("--workers", type=int, default=4, help="parallel lookups")
    arguments = parser.parse_args()
    if arguments.fill_missing:
        if arguments.logs or arguments.run:
            parser.error("--fill-missing takes neither log files nor --run")
        fill_missing(
            REPOSITORY_ROOT, arguments.table, arguments.repository, arguments.workers
        )
        return
    if bool(arguments.logs) == bool(arguments.run):
        parser.error("pass either log files or --run")
    if arguments.run:
        texts = shard_logs(arguments.run, arguments.repository)
        source = (
            f"https://github.com/{arguments.repository}/actions/runs/{arguments.run}"
        )
    else:
        texts = [path.read_text(errors="replace") for path in arguments.logs]
        source = ", ".join(path.name for path in arguments.logs)
    seconds = project_seconds(line for text in texts for line in text.splitlines())
    if not seconds:
        raise SystemExit("no `Built LeanPool.…` lines found")
    document = {"description": DESCRIPTION, "source": source, "seconds": seconds}
    json.dump(document, sys.stdout, indent=1)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
