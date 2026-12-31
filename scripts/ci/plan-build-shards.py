"""Decide how the CI build is parallelized, from the change and saved results.

Emits a JSON plan on stdout for the `Lean Action CI` workflow:

    {"mode": "skip" | "projects" | "single" | "sharded",
     "projects": "ProjA ProjB",  (only for `projects`)
     "shard_count": <int>,
     "matrix": {"include": [{"shard": "00", "projects": "ProjA ProjB",
                             "parts": "ProjC (part 1 of 2)"}, ...]},
     "shard_seconds": [<predicted CPU seconds per shard>, ...],
     "tail_seconds": <predicted CPU seconds left to the assembling job>,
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
a shard compiles again what its projects import from another shard. Projects that
share much of what they compile are kept together, and work that takes longer than
one job should (`SHARD_SECONDS`) is divided into parts by its import graph
(`lean_pool.project_split`). The few modules that need several parts are left to
the job that assembles the pool. A pull
request that changes a single project is sharded too when one job would take
that long.
Shards are balanced by predicted build cost using greedy
longest-processing-time assignment, deterministically (ties break on
name). A module's cost is the time that CI recorded when it last compiled it
(`lean_pool.build_times`). A module without one gets an equal share of what its
project costs. That comes from the project's recorded modules, else from
`build-costs.json` (written by `measure-build-costs.py`), else from the
project's source size and the pool's seconds per byte. Costs only balance the
shards: with wrong ones a job takes longer, and the assembling job still
compiles whatever is missing. File count is a poor proxy: a certificate project
can hold a few files that each take 15 minutes of kernel checking.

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
    BUILD_TIMES     The file of recorded build times (it may be missing).
    SHARD_MODULES   Directory that gets `<shard>.txt`, the modules each shard
                    builds, one per line. Unset: the caller builds the shards'
                    `projects`, so no project is divided.
"""

import ast
import functools
import json
import math
import os
import re
import subprocess
import sys
from collections.abc import Iterable
from itertools import batched
from pathlib import Path

# These two need only the standard library, so any `python3` can plan with them.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))
from lean_pool.build_times import load as load_build_times
from lean_pool.project_split import Item, build_items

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
# A project without any measurement may cost this many times what its size
# suggests (nine in ten cost less than 3.2 times, 2026-12-29). It counts at this
# much when the question is whether one job can compile it.
UNMEASURED_CAUTION = 4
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
# How reading the sources' imports can fail; the plan then does without them.
IMPORT_ERRORS = (
    OSError,
    subprocess.SubprocessError,
    ValueError,
    TypeError,
    KeyError,
)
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


def rebuild_reason(changed_files: list[str]) -> str | None:
    """Why the whole pool is built in shards, or None if it is not."""
    if os.environ.get("FORCE_FULL", "") == "true":
        return "full rebuild requested"
    if os.environ.get("COLD", "") == "true":
        return "no warm build cache"
    if GLOBAL_BUILD_INPUTS.intersection(changed_files):
        return "shared compiler or build inputs changed"
    if os.environ.get("DIFF_AVAILABLE", "true") == "false":
        return "no diff available for this event"
    return None


class PoolSources(dict[str, list[Path]]):
    """The sources of each unit; their imports and costs once somebody asks."""

    @functools.cached_property
    def imports(self) -> dict[Path, list[str]]:
        """The modules each source imports; reading them takes 20 seconds."""
        paths = [path for unit in self.values() for path in unit]
        return {
            path: modules
            for batch in batched(paths, 2048)
            for path, modules in zip(batch, imported_modules(batch), strict=True)
        }

    @functools.cached_property
    def module_imports(self) -> dict[str, list[str]]:
        """The same by module name; naming the whole pool takes a while."""
        return {module_name(path): names for path, names in self.imports.items()}

    @functools.cached_property
    def costs(self) -> "PoolCosts":
        """The predicted build time of each source."""
        return PoolCosts(self)


def module_name(path: Path) -> str:
    """`LeanPool/A/B.lean` -> `LeanPool.A.B`."""
    return ".".join(path.with_suffix("").parts)


def unit_sources() -> PoolSources:
    """Map each pool build unit to its Lean sources.

    A unit is a project directory (plus its umbrella module) or, for
    single-file projects like `LeanPool/CramerWold.lean`, the bare
    top-level module itself.
    """
    units = PoolSources()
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


class PoolCosts:
    """Predicted build seconds of every source, from what CI measured."""

    def __init__(self, sources: PoolSources) -> None:
        """Take recorded times where there are any, and estimate the others."""
        recorded = os.environ.get("BUILD_TIMES")
        times = load_build_times(Path(recorded)) if recorded else {}
        self.measured = load_measured_costs()
        self.sources: dict[Path, float] = {}
        unit_bytes = {
            name: sum(path.stat().st_size for path in paths)
            for name, paths in sources.items()
        }
        for name, paths in sources.items():
            known = [times[m] for m in map(module_name, paths) if m in times]
            # The recorded modules speak for the project once they are half of it.
            if known and 2 * len(known) >= len(paths):
                self.measured[name] = math.fsum(known) * len(paths) / len(known)
        costs = project_costs(unit_bytes, self.measured)
        # Without a measurement the costs above are source bytes, not seconds.
        known_units = [name for name in sources if name in self.measured]
        self.in_seconds = sum(unit_bytes[name] for name in known_units) > 0 and all(
            costs[name] == self.measured[name] for name in known_units
        )
        for name, paths in sources.items():
            for path in paths:
                # Every file its equal share. By size, a few large files of data
                # hide the proofs that take the time: SandierSerfaty would leave
                # 295 minutes to the assembling job, instead of none.
                share = costs[name] / len(paths)
                self.sources[path] = times.get(module_name(path), share)

    def of(self, paths: Iterable[Path]) -> float:
        """The summed build seconds of these sources."""
        return math.fsum(self.sources[path] for path in paths)

    def fits_one_job(self, units: dict[str, list[Path]]) -> bool:
        """Whether one job can compile these sources of these units in time."""
        seconds = math.fsum(
            self.of(paths) * (1 if name in self.measured else UNMEASURED_CAUTION)
            for name, paths in units.items()
        )
        return not self.in_seconds or seconds <= SHARD_SECONDS


def predicted_costs(sources: PoolSources) -> dict[str, float]:
    """Predict every unit's build cost from its sources and the measurements."""
    return {name: sources.costs.of(paths) for name, paths in sources.items()}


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


def project_imports(sources: PoolSources) -> dict[str, set[str]]:
    """Map each project to its direct dependencies on other pool projects."""
    owners = {path: project for project, paths in sources.items() for path in paths}
    imports: dict[str, set[str]] = {}
    for path, modules in sources.imports.items():
        project = owners[path]
        for module in modules:
            prefix, _, remainder = module.partition(".")
            imported = remainder.split(".", 1)[0]
            if prefix == "LeanPool" and imported in sources and imported != project:
                imports.setdefault(project, set()).add(imported)
    return imports


def recompiled_sources(
    changed_files: list[str], sources: PoolSources
) -> dict[str, list[Path]] | None:
    """The sources that a change makes Lake compile again, by unit.

    Those are the changed ones and all that import them. None when the imports
    cannot be read.
    """
    importers: dict[str, set[str]] = {}
    try:
        for path, modules in sources.imports.items():
            for module in modules:
                importers.setdefault(module, set()).add(module_name(path))
    except IMPORT_ERRORS as error:
        print(f"warning: planning without imports: {error}", file=sys.stderr)
        return None
    changed = {module_name(Path(path)) for path in changed_files}
    stale = reachable(changed, importers)
    found = {
        name: [path for path in paths if module_name(path) in stale]
        for name, paths in sources.items()
    }
    return {name: paths for name, paths in found.items() if paths}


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
    """All that the edges lead to from these names, themselves included."""
    seen, queue = set(start), list(start)
    while queue:
        found = edges.get(queue.pop(), set()) - seen
        seen |= found
        queue.extend(found)
    return seen


def affected_projects(changed_files: list[str], sources: PoolSources) -> set[str]:
    """The changed projects and all that import them, if compiling them is cheap.

    A job for these projects alone starts from an empty build, so it compiles
    them and their imports in full. Files that the change writes are compiled
    in any plan; the others may cost at most `RECOMPILE_SECONDS`. Empty when
    they cost more, when one job cannot compile them all in time, or when a
    changed file belongs to no present project.
    """
    touched = {touched_project(path) for path in changed_files}
    projects = {name for name in touched if name is not None}
    if touched != projects or not projects <= sources.keys():
        return set()
    try:
        imports = project_imports(sources)
    except IMPORT_ERRORS as error:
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
    changed, costs = set(changed_files), sources.costs
    if not costs.fits_one_job({name: sources[name] for name in compiled}):
        return set()
    recompiled = math.fsum(
        costs.of(sources[name])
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


def planned_shards(files: int, costs: list[float], in_seconds: bool) -> int:
    """Choose how many shards build these files.

    File count decides for ordinary changes. Predicted cost raises the number
    when the files are expensive, so that each shard's build fits a job with
    time to spare. An item that costs more than a shard's share fills one shard
    whatever it costs, so it counts as one; the others are divided by the share.

    Args:
        files: How many sources the shards build.
        costs: The cost of each item to assign, a project or a part of one.
        in_seconds: Whether the costs are seconds. Uncalibrated ones are source
            bytes; then only the file count is used.
    """
    by_files = min(MAX_SHARDS, math.ceil(files / FILES_PER_SHARD))
    by_cost = 0
    if in_seconds:
        shared = [cost for cost in costs if cost <= SHARD_SECONDS]
        alone = len(costs) - len(shared)
        by_cost = alone + math.ceil(math.fsum(shared) / SHARD_SECONDS)
    return min(SHARD_LIMIT, max(2, by_files, by_cost))


def job_items(
    sources: PoolSources, targets: set[str], seconds: dict[str, float], limits: dict
) -> tuple[list[Item], float]:
    """Divide these units into items that a job can build within its share.

    `seconds` holds the build time of every module of the pool, by name.
    """
    return build_items(
        {name: [module_name(path) for path in sources[name]] for name in targets},
        sources.module_imports,
        seconds,
        limits,
    )


def sharded_plan(
    sources: PoolSources,
    targets: set[str],
    reason: str,
    *,
    limits: dict[str, float] | None = None,
    recompiled: dict[str, list[Path]] | None = None,
) -> dict:
    """Bin-pack `targets` into cost-balanced shards and describe the plan.

    Args:
        sources: Every unit's sources.
        targets: The units to build.
        reason: Why the build is sharded.
        limits: For each unit, the summed build seconds one job should carry.
            None: assign whole units, whatever they cost and import.
        recompiled: The sources that Lake compiles again, by unit; the others
            cost nothing. None: all of them.
    """
    costs = sources.costs
    seconds = costs.sources
    if recompiled is not None:
        stale = {path for paths in recompiled.values() for path in paths}
        seconds = {path: cost * (path in stale) for path, cost in seconds.items()}
    items, tail = None, 0.0
    if limits and costs.in_seconds and os.environ.get("SHARD_MODULES"):
        try:
            named = {module_name(path): cost for path, cost in seconds.items()}
            items, tail = job_items(sources, targets, named, limits)
        except IMPORT_ERRORS as error:
            print(f"warning: dividing no project: {error}", file=sys.stderr)
    if items is None:
        items = [
            Item(
                (name,),
                tuple(module_name(path) for path in sources[name]),
                math.fsum(seconds[path] for path in sources[name]),
            )
            for name in sorted(targets)
        ]
    labels = {item_label(item): item for item in items}
    files = sum(len(sources[name]) for name in targets)
    count = planned_shards(files, [item.seconds for item in items], costs.in_seconds)
    shards = assign_shards({name: i.seconds for name, i in labels.items()}, count)
    members = {
        f"{index:02d}": [labels[name] for name in sorted(names)]
        for index, (_, names) in enumerate(shards)
    }
    # A shard validates the projects that it has completely, each project once.
    complete: dict[str, str] = {}
    for shard, held in members.items():
        for item in held:
            modules = set(item.modules)
            for name in item.projects:
                if modules.issuperset(module_name(path) for path in sources[name]):
                    complete.setdefault(name, shard)
    divided = [item for item in items if item.part == 1]
    return {
        "mode": "sharded",
        "shard_count": len(shards),
        "matrix": {
            "include": [
                {
                    "shard": shard,
                    "projects": " ".join(
                        sorted(name for name in complete if complete[name] == shard)
                    ),
                    "parts": "; ".join(item_label(i) for i in held if i.part),
                }
                for shard, held in members.items()
            ]
        },
        "shard_seconds": [round(load) for load, _ in shards],
        "tail_seconds": round(tail),
        "reason": "; ".join(
            [f"sharded ({len(shards)}): {reason}"]
            + [f"{', '.join(i.projects)} in {i.parts} parts" for i in divided]
        ),
        "modules": {
            shard: sorted({module for item in held for module in item.modules})
            for shard, held in members.items()
        },
    }


def item_label(item: Item) -> str:
    """Name an item in the plan and the job log."""
    names = ", ".join(item.projects)
    return f"{names} (part {item.part} of {item.parts})" if item.part else names


def trial_plan(sources: PoolSources) -> dict:
    """Try an edited workflow's shard jobs on cheap projects, one of them divided."""
    costs = predicted_costs(sources)
    cheap = sorted(costs, key=lambda name: (costs[name], name))
    # The two cheapest stay whole; an item never costs more than this.
    limits = dict.fromkeys(cheap[:2], math.inf)
    if os.environ.get("SHARD_MODULES"):
        try:
            limits |= divisible(sources, costs, cheap[2:], limits)
        except IMPORT_ERRORS as error:
            print(f"warning: trying no divided project: {error}", file=sys.stderr)
    return sharded_plan(
        sources, set(limits), "try the edited workflow's jobs", limits=limits
    )


def divisible(
    sources: PoolSources,
    costs: dict[str, float],
    names: list[str],
    whole: dict[str, float],
) -> dict[str, float]:
    """The first project here that is divided next to `whole`, with its limit.

    Divisions are chosen for all projects of a plan together, so one that would be
    divided alone may stay whole beside others. Most cheap projects are one chain of
    imports, so this may try a hundred.
    """
    seconds = {module_name(path): cost for path, cost in sources.costs.sources.items()}
    for name in names:
        limits = whole | {name: 0.75 * costs[name]}
        items, _ = job_items(sources, set(limits), seconds, limits)
        if any(item.part for item in items):
            return {name: limits[name]}
    print("warning: trying no divided project: none can be divided", file=sys.stderr)
    return {}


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

    limits = dict.fromkeys(sources, float(SHARD_SECONDS))
    if reason := rebuild_reason(changed_files):
        return sharded_plan(sources, set(sources), reason, limits=limits)
    # Here the saved build is replayed, so no project takes long to build.
    if reason := stale_validation(set(sources)):
        return sharded_plan(sources, set(sources), reason)
    file_counts = {name: len(paths) for name, paths in sources.items()}
    targets = dirty_projects(changed_files, set(sources))
    files = sum(file_counts[name] for name in targets)
    reason = f"{len(targets)} dirty project(s), {files} files"
    recompiled = None
    # The queue and main start from the outputs of the pull request's own run.
    if event == "pull_request" and targets:
        recompiled = recompiled_sources(changed_files, sources)
    slow = recompiled is not None and not sources.costs.fits_one_job(recompiled)
    if slow or needs_shards(targets, file_counts):
        targets |= (recompiled or {}).keys()
        return sharded_plan(
            sources, targets, reason, limits=limits, recompiled=recompiled
        )
    if event == "pull_request" and LEAN_WORKFLOW in changed_files:
        return trial_plan(sources)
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
    modules = plan.pop("modules", {})
    if directory := os.environ.get("SHARD_MODULES"):
        Path(directory).mkdir(parents=True, exist_ok=True)
        for shard, names in modules.items():
            Path(directory, f"{shard}.txt").write_text("\n".join(names) + "\n")
    print(json.dumps(plan))


if __name__ == "__main__":
    main()
