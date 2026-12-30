"""Decide how the CI build is parallelized, from the change and saved results.

Emits a JSON plan on stdout for the `Lean Action CI` workflow:

    {"mode": "skip" | "projects" | "single" | "sharded",
     "projects": "ProjA ProjB",  (only for `projects`)
     "shard_count": <int>,
     "matrix": {"include": [{"shard": "00", "projects": "ProjA ProjB"}, ...]},
     "shard_seconds": [<predicted CPU seconds per shard>, ...],
     "reason": "<human-readable explanation>"}

`skip` handles a change that the Lean jobs never read: an exact README-only
change, or a pull request or queue group that touches only documentation,
other workflows and explicitly listed review tooling. Unknown paths count
as inputs. `projects` is for a pull request or queue group that touches only
pool content: its job builds and checks the changed projects and all that import
them, without the pool build, which takes longer to restore than most projects
take to compile (`affected_projects`). Checks of the repository as a whole still
read every source. A queue group needs a green main for it, as main has checked
all other projects (`checks_projects_alone`).
`single` keeps the classic one-job pipeline, for other small changes. `sharded`
splits the build across
parallel jobs for the cases that take hours serially: a cold cache, a
toolchain/manifest bump, a refactor touching many projects, or saved lint and
quality results that the current checkers did not produce. That last case
replays the build from the warm cache, but every project must be linted and
audited again (about 100 minutes in one job), which each shard does for its own
projects. It is read from the saved results themselves (`stale_validation`), so
it holds for a run whose own change edits a checker, for one that follows such a
change before main has validated it, and for one that finds no saved results. A
pull request that edits the workflow also builds two projects in shards, because
its queue group, planned from saved results, will not run those jobs.

Everything is computed at run time from the repository tree and the diff,
so there is no static shard assignment to maintain as the pool grows.
Projects are the shard unit because few pool projects import each other;
a shard compiles again what its projects import from another shard.
Shards are balanced by predicted build cost using greedy
longest-processing-time assignment, deterministically (ties break on
name). A project's cost is its measured CPU seconds from a cold build
(`build-costs.json`, written by `measure-build-costs.py`); a project
without a measurement is estimated from its Lean source size, scaled by
the measured projects' seconds per byte. File count is a poor proxy: a
certificate project can hold a few files that each take 15 minutes of
kernel checking. Whether to shard, and how many shards, still depends on
file count.

Environment:
    CHANGED_FILES_PATH
                    File listing the changed paths, one per line (unset or
                    empty when none).
    DIFF_AVAILABLE  "false" when no diff exists for this event
                    (workflow_dispatch, force-push); default "true".
    COLD            "true" when no warm Actions build cache matched.
    FORCE_FULL      "true" to shard-build the whole pool regardless.
    EVENT_NAME      The triggering event. Beyond README-only changes, only
                    `pull_request` and `merge_group` may skip. A push to main
                    replaces a pending run, whose build is then never saved, so
                    it must build whatever the cache still lacks.
    MAIN_PASSED     "true" when main's newest finished run succeeded. Read for
                    `merge_group` only.
    MINIMAL_BUILD   "true" when Exposition Verify waits for this run's build.
    SAVED_RECEIPTS  The file of saved lint and quality passes that this run can
                    reuse (it may be missing). Unset: do not consider them.
"""

import ast
import json
import math
import os
import re
import subprocess
import sys
from itertools import batched
from pathlib import Path

try:
    from yaml import YAMLError

    from lean_pool.registry import combine
    from lean_pool.validation_cache import read_receipts, unvalidated_units
except ImportError:  # The Lake cache workflow plans without the Python tooling.
    combine = None

# Shards also validate their projects, so a whole-pool run is bounded by its
# slowest shard. File count alone asks for at most this many shards.
MAX_SHARDS = 14
FILES_PER_SHARD = 250
# Seconds one shard should carry, counted as `build-costs.json` counts them:
# the elapsed build times of the modules, summed. A job ends after six hours,
# and a four-core runner gets through about 3.7 such seconds a second
# (ErdosNesetril alone: 66,286 s in 4 h 59 min, run 50909774185), so this is
# about 3 h 15 min. The rest is for setup, upload and validation, and for
# costs that are off. Balancing fourteen shards to the costliest project had
# put every one of them near the limit: 19.7 such hours each on 2026-12-29.
SHARD_SECONDS = 12 * 3600
# Predicted cost may ask for more shards than files do, up to this many: a
# whole-pool run must leave runners for the other pull requests.
SHARD_LIMIT = 40
# Below either threshold a serial build is already fast; sharding would
# only add scheduling and artifact overhead to the common import PR.
SHARD_MIN_PROJECTS = 4
SHARD_MIN_FILES = 500
# CPU seconds of unchanged sources that a `projects` job may compile again
# instead of restoring the pool build: ten minutes on a runner's four cores.
# The restore takes eleven, and replaying and reading the build several more
# (2026-12-28). An upper bound, because Lake compiles only the modules that are
# imported. 88% of the projects stay below it.
RECOMPILE_SECONDS = 2400
# Changes to any of these invalidate the whole pool's build.
GLOBAL_BUILD_INPUTS = {
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "scripts/ci/LeanPoolLinters.lean",
}
# One job validates a project in about eight seconds, so a quarter of the pool
# takes about 25 minutes: as long as the shards need before they save any time.
UNVALIDATED_SHARE = 0.25
BUILD_COSTS_PATH = Path(__file__).with_name("build-costs.json")
REPOSITORY = Path(__file__).resolve().parents[2]
LEAN_WORKFLOW = ".github/workflows/lean_action_ci.yml"
SKIPPABLE_EVENTS = {"pull_request", "merge_group"}
# Files that no step of the Lean jobs reads. Python CI and Workflow Lint still
# check them.
NON_INPUTS = re.compile(
    r"[^/]+\.md|NOTICE|NOTICE\.extra\.yml|\.github/.+\.md"
    r"|\.github/workflows/[^/]+\.yml"
)
PROJECT_CONTENT = re.compile(r"LeanPool/(?!projects/)([A-Za-z]\w*)(?:\.lean|/.+)")
PROJECT_CARD = re.compile(r"LeanPool/projects/[^/]+\.yaml")
# A dependency scan can require a build for these known review entry points.
# Every other Python path needs a build because imports may be dynamic.
REVIEW_ONLY_PYTHON = {
    path
    for module in ("queue_guard", "review")
    for path in (f"python/lean_pool/{module}.py", f"python/tests/test_{module}.py")
}
MODULE_MENTION = re.compile(r"\blean_pool((?:[./]\w+)+)")
TEST_MENTION = re.compile(r"\bpython/tests/test_\w+\.py\b")


def _module_files(name: str) -> set[str]:
    """Every file that importing the dotted `lean_pool` name could execute."""
    parts = name.split(".")
    files = {"python/lean_pool/__init__.py"}
    for length in range(2, len(parts) + 1):
        stem = "python/" + "/".join(parts[:length])
        files |= {f"{stem}.py", f"{stem}/__init__.py"}
    return files


def _mentioned_files(text: str) -> set[str]:
    """Modules and tests that a workflow, action or build script names."""
    files = set(TEST_MENTION.findall(text))
    for mention in MODULE_MENTION.findall(text):
        name = "lean_pool" + mention.replace("/", ".")
        files |= _module_files(name.removesuffix(".py"))
    return files


def _imported_files(path: Path, root: Path) -> set[str]:
    """Files that a module imports anywhere in its code or runs by module name."""
    package = path.relative_to(root / "python").parent.parts
    files: set[str] = set()
    for node in ast.walk(ast.parse(path.read_text())):
        names: list[str] = []
        if isinstance(node, ast.Import):
            names = [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            parents = package[: len(package) - node.level + 1] if node.level else ()
            base = ".".join((*parents, *filter(None, [node.module])))
            names = [f"{base}.{alias.name}" for alias in node.names]
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            # `python -m lean_pool.<module>` in a subprocess call.
            names = [node.value] if MODULE_MENTION.fullmatch(node.value) else []
        if (
            any(name.split(".")[0] == "importlib" for name in names)
            or isinstance(node, ast.Name)
            and node.id == "__import__"
        ):
            files.update(REVIEW_ONLY_PYTHON)
        for name in names:
            if name.split(".")[0] == "lean_pool":
                files |= _module_files(name)
    return files


def lean_job_python(root: Path = REPOSITORY) -> set[str]:
    """Follow statically visible dependencies of Lean jobs and their tests.

    A name without a file stays in the result, so a deleted static dependency
    still counts as an input.
    """
    entries = [
        root / LEAN_WORKFLOW,
        *sorted((root / ".github/actions").rglob("*.yml")),
        *sorted((root / "scripts").glob("*")),
        *sorted((root / "scripts/ci").rglob("*")),
    ]
    pending = {"python/tests/conftest.py"}.union(
        *(_mentioned_files(path.read_text()) for path in entries if path.is_file())
    )
    reached: set[str] = set()
    while pending:
        name = pending.pop()
        reached.add(name)
        if (root / name).is_file():
            pending |= _imported_files(root / name, root) - reached
    return reached


def is_lean_input(path: str, python: set[str]) -> bool:
    """Whether the Lean jobs may read a changed path; unknown paths count."""
    if path == LEAN_WORKFLOW:
        return True
    if path in REVIEW_ONLY_PYTHON:
        return path in python
    return NON_INPUTS.fullmatch(path) is None


def skip_reason(changed_files: list[str]) -> str | None:
    """Why this change needs no Lean job, or None when it needs one."""
    event = os.environ.get("EVENT_NAME")
    # A cold queue group follows a queued toolchain bump. Main reuses the build
    # of the last group in the queue, so that group has to produce one.
    cold_queue = event == "merge_group" and os.environ.get("COLD") == "true"
    if cold_queue or os.environ.get("MINIMAL_BUILD") == "true":
        return None
    if changed_files == ["README.md"]:
        return "README-only change"
    if not changed_files or event not in SKIPPABLE_EVENTS:
        return None
    try:
        python = (
            lean_job_python()
            if REVIEW_ONLY_PYTHON.intersection(changed_files)
            else set()
        )
    except (OSError, SyntaxError, UnicodeError):
        return None
    if any(is_lean_input(path, python) for path in changed_files):
        return None
    return f"the Lean jobs read none of the {len(changed_files)} changed files"


def stale_validation(units: set[str]) -> str | None:
    """Why this run must validate the pool in shards, or None if it need not.

    An edited checker voids the saved results of every project. The results
    themselves tell, so no assumption about what main has validated is needed.
    """
    path = os.environ.get("SAVED_RECEIPTS")
    if not path:
        return None
    missing = unvalidated_units(Path.cwd(), read_receipts(Path(path))) & units
    if len(missing) <= UNVALIDATED_SHARE * len(units):
        return None
    return (
        f"{len(missing)} of {len(units)} projects have no saved lint and quality "
        "result from the current checkers"
    )


def full_reason(changed_files: list[str], units: set[str]) -> str | None:
    """Why the whole pool is built or validated in shards, or None if it is not."""
    if os.environ.get("FORCE_FULL", "") == "true":
        return "full rebuild requested"
    if os.environ.get("COLD", "") == "true":
        return "no warm build cache"
    if GLOBAL_BUILD_INPUTS.intersection(changed_files):
        return "shared compiler or build inputs changed"
    if os.environ.get("DIFF_AVAILABLE", "true") == "false":
        return "no diff available for this event"
    return stale_validation(units)


def unit_sources() -> dict[str, list[Path]]:
    """Map each pool build unit to its Lean sources.

    A unit is a project directory (plus its umbrella module) or, for
    single-file projects like `LeanPool/CramerWold.lean`, the bare
    top-level module itself.
    """
    units: dict[str, list[Path]] = {}
    for entry in Path("LeanPool").iterdir():
        if entry.is_dir() and entry.name != "projects":
            sources = list(entry.rglob("*.lean"))
            umbrella = entry.with_suffix(".lean")
            if umbrella.exists():
                sources.append(umbrella)
            units[entry.name] = sources
        elif entry.suffix == ".lean" and not entry.with_suffix("").is_dir():
            units[entry.stem] = [entry]
    return units


def load_measured_costs(path: Path = BUILD_COSTS_PATH) -> dict[str, float]:
    """Read measured CPU seconds per project; empty if unavailable.

    A missing or malformed file only degrades balance, so it must not
    fail the build plan.
    """
    try:
        seconds = json.loads(path.read_text())["seconds"]
        costs = {str(name): float(value) for name, value in seconds.items()}
        if any(not math.isfinite(cost) or cost < 0 for cost in costs.values()):
            raise ValueError("build costs must be finite and non-negative")
        return costs
    except (
        OSError,
        ValueError,
        OverflowError,
        KeyError,
        TypeError,
        AttributeError,
    ) as error:
        print(f"warning: ignoring build costs {path}: {error!r}", file=sys.stderr)
        return {}


def project_costs(
    source_bytes: dict[str, int], measured: dict[str, float]
) -> dict[str, float]:
    """Predict each unit's build cost in CPU seconds.

    Measured units keep their measurement. Others get their source size
    times the measured units' aggregate seconds per byte, so estimates and
    measurements share a scale.
    """
    try:
        known = [name for name in source_bytes if name in measured]
        known_bytes = sum(source_bytes[name] for name in known)
        rate = (
            sum(measured[name] for name in known) / known_bytes if known_bytes else 1.0
        )
        costs = {
            name: measured[name] if name in measured else size * rate
            for name, size in source_bytes.items()
        }
        if any(not math.isfinite(cost) or cost < 0 for cost in costs.values()):
            raise ValueError("build cost estimates must be finite and non-negative")
        if not math.isfinite(math.fsum(costs.values())):
            raise ValueError("aggregate build cost must be finite")
        return costs
    except (ValueError, OverflowError) as error:
        print(
            f"warning: ignoring build costs during calibration: {error!r}",
            file=sys.stderr,
        )
        return {name: float(size) for name, size in source_bytes.items()}


def predicted_costs(sources: dict[str, list[Path]]) -> dict[str, float]:
    """Predict every unit's build cost from its sources and the measurements."""
    source_bytes = {
        name: sum(path.stat().st_size for path in paths)
        for name, paths in sources.items()
    }
    return project_costs(source_bytes, load_measured_costs())


def dirty_projects(changed_files: list[str], known: set[str]) -> set[str]:
    """Projects whose directory or umbrella module appears in the diff."""
    dirty: set[str] = set()
    for path in changed_files:
        parts = path.split("/")
        if parts[0] != "LeanPool" or len(parts) < 2:
            continue
        if len(parts) == 3 and parts[2] == "formalization.yaml":
            continue
        name = parts[1].removesuffix(".lean") if len(parts) == 2 else parts[1]
        if name in known:
            dirty.add(name)
    return dirty


def imported_modules(paths: tuple[Path, ...]) -> list[list[str]]:
    """Read direct imports using the pinned Lean toolchain, without elaboration."""
    names = [path.as_posix() for path in paths]
    if any("\n" in name or "\r" in name for name in names):
        raise ValueError("Lean import parser cannot read a multiline path")
    parsed = subprocess.run(
        ["lean", "--deps-json", "--stdin"],
        input="\n".join(names) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    results = json.loads(parsed.stdout)["imports"]
    imports = []
    for path, result in zip(paths, results, strict=True):
        if result["errors"] or result["result"] is None:
            raise ValueError(
                f"could not parse the imports of {path}: {result['errors']}"
            )
        modules = [entry["module"] for entry in result["result"]["imports"]]
        if not all(isinstance(module, str) for module in modules):
            raise ValueError(f"invalid import data for {path}")
        imports.append(modules)
    return imports


def project_imports(sources: dict[str, list[Path]]) -> dict[str, set[str]]:
    """Map each project to its direct dependencies on other pool projects."""
    owners = {path: project for project, paths in sources.items() for path in paths}
    imports: dict[str, set[str]] = {}
    for paths in batched(owners, 2048):
        for path, modules in zip(paths, imported_modules(paths), strict=True):
            project = owners[path]
            for module in modules:
                prefix, _, remainder = module.partition(".")
                imported = remainder.split(".", 1)[0]
                if prefix == "LeanPool" and imported in sources and imported != project:
                    imports.setdefault(project, set()).add(imported)
    return imports


def card_project(card: Path) -> str | None:
    """The project that a card registers, as the challenge check reads it.

    None when the card cannot be read, so that the whole pool is checked. Its
    text alone does not tell: a quoted description may contain any line.
    """
    if combine is None:
        return None
    try:
        (project,) = combine({card.name: card.read_text()})["projects"]
        return project["entry_module"].split(".")[1]
    except (YAMLError, ValueError, KeyError, AttributeError, IndexError) as error:
        print(f"warning: ignoring card {card}: {error!r}", file=sys.stderr)
        return None


def touched_project(path: str) -> str | None:
    """The project that a changed source, metadata file or card belongs to."""
    if match := PROJECT_CONTENT.fullmatch(path):
        return match[1]
    if PROJECT_CARD.fullmatch(path) and Path(path).is_file():
        return card_project(Path(path))
    return None


def reachable(start: set[str], edges: dict[str, set[str]]) -> set[str]:
    """Every project that the edges lead to from these ones, themselves included."""
    seen, queue = set(start), list(start)
    while queue:
        found = edges.get(queue.pop(), set()) - seen
        seen |= found
        queue.extend(found)
    return seen


def affected_projects(
    changed_files: list[str], sources: dict[str, list[Path]]
) -> set[str]:
    """The changed projects and all that import them, if compiling them is cheap.

    A job for these projects alone starts from an empty build, so it compiles
    them and their imports in full. Files that the change writes are compiled
    in any plan; the others may cost at most `RECOMPILE_SECONDS`. Empty when
    they cost more, or when a changed file belongs to no present project.
    """
    touched = {touched_project(path) for path in changed_files}
    projects = {name for name in touched if name is not None}
    if touched != projects or not projects <= sources.keys():
        return set()
    try:
        imports = project_imports(sources)
    except (
        OSError,
        subprocess.SubprocessError,
        ValueError,
        TypeError,
        KeyError,
    ) as error:
        print(f"warning: falling back to a pool build: {error}", file=sys.stderr)
        return set()
    importers: dict[str, set[str]] = {}
    for project, imported in imports.items():
        for name in imported:
            importers.setdefault(name, set()).add(project)
    affected = reachable(projects, importers)
    compiled = reachable(affected, imports)
    if needs_shards(compiled, {name: len(sources[name]) for name in compiled}):
        return set()
    changed, costs = set(changed_files), predicted_costs(sources)
    recompiled = math.fsum(
        costs[name]
        for name in compiled
        if any(path.as_posix() not in changed for path in sources[name])
    )
    return affected if recompiled <= RECOMPILE_SECONDS else set()


def assign_shards(
    targets: dict[str, float], shard_count: int
) -> list[tuple[float, list[str]]]:
    """Greedy LPT bin-packing of projects into `shard_count` balanced shards.

    Returns each non-empty shard's total cost and members.
    """
    loads = [0.0] * shard_count
    members: list[list[str]] = [[] for _ in range(shard_count)]
    for name, cost in sorted(targets.items(), key=lambda kv: (-kv[1], kv[0])):
        index = min(
            range(shard_count),
            key=lambda shard: (loads[shard], len(members[shard]), shard),
        )
        members[index].append(name)
        loads[index] += cost
    return [(load, names) for load, names in zip(loads, members) if names]


def planned_shards(
    sources: dict[str, list[Path]],
    targets: set[str],
    measured: dict[str, float] | None = None,
) -> int:
    """Choose how many shards build `targets`.

    File count decides for ordinary changes. Predicted cost raises the
    number when the files are expensive, so that each shard's build fits a
    job with time to spare. A project that costs more than a shard's share
    fills one shard whatever it costs, so it counts as one; the others are
    divided by the share.

    Costs count only when they are seconds. `project_costs` falls back to
    source bytes when it cannot calibrate, and with no measured unit in
    the pool its estimates are bytes too; then only the file count is used.

    Args:
        sources: Every unit's source files.
        targets: The units to build.
        measured: Measured seconds per unit; the checked-in table if None.
    """
    files = sum(len(sources[name]) for name in targets)
    by_files = min(MAX_SHARDS, math.ceil(files / FILES_PER_SHARD))
    measured = load_measured_costs() if measured is None else measured
    source_bytes = {
        name: sum(path.stat().st_size for path in paths)
        for name, paths in sources.items()
    }
    costs = project_costs(source_bytes, measured)
    known = [name for name in sources if name in measured]
    calibrated = sum(source_bytes[name] for name in known) > 0 and all(
        costs[name] == measured[name] for name in known
    )
    by_cost = 0
    if calibrated:
        alone = [name for name in targets if costs[name] > SHARD_SECONDS]
        shared = math.fsum(costs[name] for name in targets if name not in alone)
        by_cost = len(alone) + math.ceil(shared / SHARD_SECONDS)
    return min(SHARD_LIMIT, max(2, by_files, by_cost))


def sharded_plan(
    sources: dict[str, list[Path]], targets: set[str], shard_count: int, reason: str
) -> dict:
    """Bin-pack `targets` into cost-balanced shards and describe the plan."""
    costs = predicted_costs(sources)
    shards = assign_shards({name: costs[name] for name in targets}, shard_count)
    return {
        "mode": "sharded",
        "shard_count": len(shards),
        "matrix": {
            "include": [
                {"shard": f"{index:02d}", "projects": " ".join(sorted(members))}
                for index, (_, members) in enumerate(shards)
            ]
        },
        "shard_seconds": [round(load) for load, _ in shards],
        "reason": f"sharded ({len(shards)}): {reason}",
    }


def needs_shards(targets: set[str], file_counts: dict[str, int]) -> bool:
    """Whether building these projects one after another would take hours."""
    files = sum(file_counts[name] for name in targets)
    return len(targets) >= SHARD_MIN_PROJECTS and files >= SHARD_MIN_FILES


def projects_plan(affected: set[str]) -> dict:
    """Build and check only these projects, without restoring the pool build."""
    return {
        "mode": "projects",
        "shard_count": 1,
        "matrix": {"include": [{"shard": "00", "projects": ""}]},
        "projects": " ".join(sorted(affected)),
        "reason": f"{len(affected)} affected project(s), cheap to compile",
    }


def checks_projects_alone() -> bool:
    """Whether this run may leave the projects its change cannot affect unchecked.

    A queue group may: its diff starts at the group ahead of it, or at main. Every
    project outside the affected ones has the sources, imports, pins and checkers
    with which it passed there, and all groups ahead must pass first (`ALLGREEN`).
    This holds only while main itself is green. A cold group builds the pool,
    because main then takes over that build.
    """
    if (
        os.environ.get("MINIMAL_BUILD") == "true"
        or os.environ.get("FORCE_FULL") == "true"
        or os.environ.get("DIFF_AVAILABLE", "true") == "false"
    ):
        return False
    event = os.environ.get("EVENT_NAME")
    if event == "merge_group":
        return (
            os.environ.get("COLD") != "true" and os.environ.get("MAIN_PASSED") == "true"
        )
    return event == "pull_request"


def plan_build(changed_files: list[str]) -> dict:
    """Plan a run that is not skipped."""
    sources = unit_sources()
    event = os.environ.get("EVENT_NAME")
    if checks_projects_alone():
        affected = affected_projects(changed_files, sources)
        if affected:
            return projects_plan(affected)

    reason = full_reason(changed_files, set(sources))
    if reason:
        targets = set(sources)
        return sharded_plan(sources, targets, planned_shards(sources, targets), reason)
    file_counts = {name: len(paths) for name, paths in sources.items()}
    targets = dirty_projects(changed_files, set(sources))
    files = sum(file_counts[name] for name in targets)
    reason = f"{len(targets)} dirty project(s), {files} files"
    if needs_shards(targets, file_counts):
        return sharded_plan(sources, targets, planned_shards(sources, targets), reason)
    if event == "pull_request" and LEAN_WORKFLOW in changed_files:
        costs = predicted_costs(sources)
        cheapest = sorted(costs, key=lambda name: (costs[name], name))[:2]
        return sharded_plan(sources, set(cheapest), 2, "try the edited workflow's jobs")
    return {
        "mode": "single",
        "shard_count": 1,
        # Placeholder so the matrix expression always parses; the
        # shard jobs are skipped by their `if:` in single mode.
        "matrix": {"include": [{"shard": "00", "projects": ""}]},
        "reason": f"single: {reason}",
    }


def main() -> None:
    """Read the change set from the environment and print the build plan."""
    changed_files_path = os.environ.get("CHANGED_FILES_PATH", "")
    changed_files = (
        Path(changed_files_path).read_text().splitlines() if changed_files_path else []
    )
    diff_available = os.environ.get("DIFF_AVAILABLE", "true") != "false"
    force_full = os.environ.get("FORCE_FULL", "") == "true"
    skipped = skip_reason(changed_files) if diff_available and not force_full else None
    if skipped:
        plan = {
            "mode": "skip",
            "shard_count": 0,
            # Keep the matrix expression valid even though its jobs are skipped.
            "matrix": {"include": [{"shard": "00", "projects": ""}]},
            "reason": skipped,
        }
    else:
        plan = plan_build(changed_files)
    print(json.dumps(plan))


if __name__ == "__main__":
    main()
