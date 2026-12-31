"""Cost-balanced CI build sharding (`scripts/ci/plan-build-shards.py`)."""

from __future__ import annotations

import json
import math
import os
import re
import runpy
import shutil
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

from lean_pool.validation_cache import GLOBAL_INPUTS

ROOT = Path(__file__).resolve().parents[2]
PLANNER = runpy.run_path(str(ROOT / "scripts/ci/plan-build-shards.py"))
MEASURER = runpy.run_path(str(ROOT / "scripts/ci/measure-build-costs.py"))


def test_measured_seconds_sum_by_project() -> None:
    """Lake `Built` lines sum per project in both of Lake's duration units."""
    log = [
        "2026-11-06T14:54:55Z ✔ [8855/8879] Built "
        "LeanPool.MovingSofa.PartE.Bundle004 (865s)",
        "✔ [8858/8879] Built LeanPool.MovingSofa.Core.Bundle007 (87.4s)",
        "✔ [8859/8879] Built LeanPool.MovingSofa (250ms)",
        "✔ [10/20] Built LeanPool.CramerWold (2.6s)",
        "✔ [11/20] Built LeanPool.CramerWold:c.o (9s)",
        "✔ [3451/3818] Built LeanPoolLinters (933ms)",
        "⣿ [12/20] Running LeanPool.Other (5s)",
    ]
    assert MEASURER["project_seconds"](log) == {"CramerWold": 3, "MovingSofa": 953}


def test_unmeasured_projects_are_scaled_by_measured_rate() -> None:
    """A new project's size is converted to seconds on the measured scale."""
    costs = PLANNER["project_costs"](
        {"Measured": 1_000, "Heavy": 100, "New": 500},
        {"Measured": 20.0, "Heavy": 3_600.0, "Deleted": 99.0},
    )
    rate = (20.0 + 3_600.0) / 1_100
    assert costs == {"Measured": 20.0, "Heavy": 3_600.0, "New": 500 * rate}


def test_without_measurements_costs_are_source_bytes() -> None:
    """With no cost file at all, source size alone still ranks the projects."""
    assert PLANNER["project_costs"]({"A": 10, "B": 30}, {}) == {"A": 10, "B": 30}


@pytest.mark.parametrize(
    "content",
    [
        None,
        "not json",
        "[]",
        '{"seconds": [1, 2]}',
        '{"other": {}}',
        '{"seconds": {"A": "NaN"}}',
        '{"seconds": {"A": 1e309}}',
        json.dumps({"seconds": {"A": 10**400}}),
        '{"seconds": {"A": -1}}',
    ],
)
def test_unusable_cost_file_degrades_to_estimates(
    tmp_path: Path, content: str | None, capsys: pytest.CaptureFixture[str]
) -> None:
    """A bad cost file must never break the plan job; it only warns."""
    path = tmp_path / "build-costs.json"
    if content is not None:
        path.write_text(content)
    assert PLANNER["load_measured_costs"](path) == {}
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "ignoring build costs" in captured.err


@pytest.mark.parametrize(
    ("source_bytes", "measured"),
    [
        ({"A": 1, "B": 1}, {"A": 1e308, "B": 1e308}),
        ({"A": 1, "B": 1_000}, {"A": 1e308}),
        ({"A": 100, "B": 100}, {"A": 1e308, "B": 1e308}),
    ],
)
def test_overflowing_calibration_falls_back_to_source_bytes(
    source_bytes: dict[str, int],
    measured: dict[str, float],
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Finite inputs may overflow their sum or estimates; bytes remain usable."""
    assert PLANNER["project_costs"](source_bytes, measured) == source_bytes
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "ignoring build costs during calibration" in captured.err


@pytest.mark.parametrize("project_count", [2, 10, 23])
def test_zero_costs_keep_requested_parallelism_and_exact_coverage(
    project_count: int,
) -> None:
    """Zero-cost ties spread projects before reusing equally loaded bins."""
    costs = {f"Project{index:02d}": 0.0 for index in range(project_count)}
    shards = PLANNER["assign_shards"](costs, 10)
    assert len(shards) == min(10, project_count)
    assert all(load == 0 for load, _ in shards)
    counts = [len(names) for _, names in shards]
    assert max(counts) - min(counts) <= 1
    assert sorted(name for _, names in shards for name in names) == sorted(costs)
    assert shards == PLANNER["assign_shards"](dict(reversed(list(costs.items()))), 10)


def test_zero_measured_costs_are_valid(tmp_path: Path) -> None:
    """Subsecond measurements may round to zero without being malformed."""
    path = tmp_path / "build-costs.json"
    path.write_text('{"seconds": {"A": 0}}')
    assert PLANNER["load_measured_costs"](path) == {"A": 0.0}


def test_equal_positive_costs_keep_deterministic_coverage() -> None:
    """Stable name and bin ties retain every project once."""
    costs = {f"Project{index:02d}": 1.0 for index in range(23)}
    shards = PLANNER["assign_shards"](costs, 10)
    assert len(shards) == 10
    assert sorted(name for _, names in shards for name in names) == sorted(costs)
    assert max(load for load, _ in shards) - min(load for load, _ in shards) <= 1
    assert shards == PLANNER["assign_shards"](dict(reversed(list(costs.items()))), 10)


def test_assign_shards_isolates_expensive_few_file_project() -> None:
    """The run-42209045242 failure: cost, not file count, drives packing."""
    costs = {"MovingSofa": 21_000.0, "ConwaySoifer": 14_400.0}
    costs |= {f"Light{index:02d}": 1_000.0 for index in range(30)}
    shards = PLANNER["assign_shards"](costs, 3)
    loads = [load for load, _ in shards]
    assert sum(loads) == sum(costs.values())
    assert max(loads) <= 22_000.0
    homes = [
        names for _, names in shards if {"MovingSofa", "ConwaySoifer"} & set(names)
    ]
    assert len(homes) == 2
    assert sorted(name for _, names in shards for name in names) == sorted(costs)


def test_assign_shards_is_deterministic_and_drops_empty_shards() -> None:
    """Equal costs break ties on name; spare shards are not emitted."""
    costs = {"B": 1.0, "A": 1.0}
    assert PLANNER["assign_shards"](costs, 4) == [(1.0, ["A"]), (1.0, ["B"])]


def _plan(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    changed: list[str] | None = None,
    *,
    root: Path = ROOT,
    **environment: str,
) -> dict:
    """Run the planner's entry point against the repository tree."""
    monkeypatch.chdir(root)
    for name in (
        "COLD",
        "FORCE_FULL",
        "DIFF_AVAILABLE",
        "CHANGED_FILES_PATH",
        "EVENT_NAME",
        "MAIN_PASSED",
        "MINIMAL_BUILD",
    ):
        monkeypatch.delenv(name, raising=False)
    for name, value in environment.items():
        monkeypatch.setenv(name, value)
    if changed is not None:
        listing = Path(environment["CHANGED_FILES_PATH"])
        listing.write_text("\n".join(changed) + "\n")
    PLANNER["main"]()
    return json.loads(capsys.readouterr().out)


def _assert_greedy_balance(shards: list[list[str]], costs: dict[str, float]) -> None:
    """No shard exceeds the mean load by more than its cheapest project.

    Greedy assignment gives each project to the least loaded shard, which
    holds at most the mean at that moment, and a shard's last project is its
    cheapest. Unlike a fixed ratio to the mean, this holds for every pool,
    including one whose costliest project outweighs the mean shard: the pool's
    contents change in PRs that do not run this test.
    """
    loads = [math.fsum(costs[name] for name in names) for names in shards]
    mean = math.fsum(loads) / len(loads)
    for names, load in zip(shards, loads):
        cheapest = min(costs[name] for name in names)
        assert load - cheapest <= mean * (1 + 1e-9), names


def test_cold_plan_covers_pool_in_balanced_shards(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """A cold rebuild uses every shard, builds each project once, and balances."""
    plan = _plan(monkeypatch, capsys, COLD="true")
    shards = plan["matrix"]["include"]
    assert plan["mode"] == "sharded"
    assert len(shards) == plan["shard_count"]
    # Files alone ask for `MAX_SHARDS`; predicted cost may ask for more.
    assert PLANNER["MAX_SHARDS"] <= plan["shard_count"] <= PLANNER["SHARD_LIMIT"]
    members = [shard["projects"].split() for shard in shards]
    sources = PLANNER["unit_sources"]()
    assert sorted(name for names in members for name in names) == sorted(sources)
    costs = PLANNER["predicted_costs"](sources)
    reported = plan["shard_seconds"]
    assert len(reported) == len(shards)
    for names, seconds in zip(members, reported):
        assert abs(seconds - math.fsum(costs[name] for name in names)) <= 1
    _assert_greedy_balance(members, costs)


def test_balance_bound_holds_when_one_project_outweighs_a_shard() -> None:
    """LeanPool #1035: one import cost more than 1.25 times the mean shard."""
    costs = {"Dominant": 44_000.0, "MovingSofa": 21_000.0}
    costs |= {f"Light{index:03d}": 700.0 for index in range(400)}
    shards = PLANNER["assign_shards"](costs, 14)
    loads = [load for load, _ in shards]
    assert max(loads) > 1.25 * sum(loads) / len(loads)
    assert [names for _, names in shards if "Dominant" in names] == [["Dominant"]]
    _assert_greedy_balance([names for _, names in shards], costs)
    with pytest.raises(AssertionError):
        _assert_greedy_balance([["Dominant", "MovingSofa"], ["Light000"]], costs)


def test_dirty_projects_are_sharded_by_cost_only_when_large(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    """A many-project refactor shards just those projects; a small edit does not."""
    monkeypatch.chdir(ROOT)
    counts = {name: len(paths) for name, paths in PLANNER["unit_sources"]().items()}
    largest = sorted(counts, key=lambda name: (-counts[name], name))[:6]
    assert sum(counts[name] for name in largest) >= PLANNER["SHARD_MIN_FILES"]
    listing = str(tmp_path / "changed.txt")
    changed = [f"LeanPool/{name}/Changed.lean" for name in largest]
    plan = _plan(monkeypatch, capsys, changed, CHANGED_FILES_PATH=listing)
    assert plan["mode"] == "sharded"
    projects = [
        name
        for shard in plan["matrix"]["include"]
        for name in shard["projects"].split()
    ]
    assert sorted(projects) == sorted(largest)
    single = _plan(monkeypatch, capsys, changed[:1], CHANGED_FILES_PATH=listing)
    assert single["mode"] == "single"


@pytest.fixture
def small_pool(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """Projects without measured costs, whose predicted seconds are their bytes.

    `Consumer` imports `Library`, with a comment and a line break, and
    `Library` imports `Base`; `Heavy` costs more than a pull request's job may
    compile again, and `UsesHeavy` imports it.
    """
    imports = {"Consumer": "Library", "Library": "Base", "UsesHeavy": "Heavy"}
    for name in ("Base", "Consumer", "Heavy", "Library", "Other", "UsesHeavy"):
        project = tmp_path / "pool/LeanPool" / name
        project.mkdir(parents=True)
        imported = imports.get(name)
        gap = " /- dependency -/\n    " if name == "Consumer" else " "
        header = f"public import{gap}LeanPool.{imported}.Main\n" if imported else ""
        (project / "Main.lean").write_text(f"module\n{header}-- proof\n")
        (project / "Imports.lean").write_text(f"import LeanPool.{name}.Main\n")
    padding = "-" * PLANNER["RECOMPILE_SECONDS"]
    (tmp_path / "pool/LeanPool/Heavy/Main.lean").write_text(padding)
    cards = tmp_path / "pool/LeanPool/projects"
    cards.mkdir()
    (cards / "other.yaml").write_text("slug: other\nentry_module: LeanPool.Other\n")
    monkeypatch.chdir(tmp_path / "pool")
    subprocess.run(["git", "init", "-q"], check=True)
    subprocess.run(["git", "add", "LeanPool"], check=True)
    return tmp_path / "pool"


def test_plans_the_whole_pool_without_the_python_tooling(small_pool: Path) -> None:
    """The Lake cache workflow runs the planner with the system's bare `python3`."""
    environment = {
        name: value for name, value in os.environ.items() if name != "PYTHONPATH"
    }
    result = subprocess.run(
        # `-S` leaves out the installed packages, PyYAML among them.
        [sys.executable, "-S", str(ROOT / "scripts/ci/plan-build-shards.py")],
        env=environment | {"FORCE_FULL": "true", "DIFF_AVAILABLE": "false"},
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    plan = json.loads(result.stdout)
    assert plan["mode"] == "sharded"
    built = [
        name for job in plan["matrix"]["include"] for name in job["projects"].split()
    ]
    assert {"Base", "Consumer", "Heavy", "Library", "Other", "UsesHeavy"} <= set(built)
    assert len(built) == len(set(built))


@pytest.fixture
def fixture_import_graph(monkeypatch: pytest.MonkeyPatch) -> dict[str, set[str]]:
    """Give planner-only tests their dependency graph without installing Lean."""
    graph = {"Consumer": {"Library"}, "Library": {"Base"}, "UsesHeavy": {"Heavy"}}
    monkeypatch.setitem(
        PLANNER["affected_projects"].__globals__, "project_imports", lambda _: graph
    )
    return graph


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean toolchain unavailable")
def test_lean_import_parser_keeps_commented_imports(
    small_pool: Path,
) -> None:
    """The pinned parser recognizes comments and newlines inside an import."""
    sources = PLANNER["unit_sources"]()
    assert PLANNER["project_imports"](sources)["Consumer"] == {"Library"}
    assert PLANNER["affected_projects"](["LeanPool/Base/Main.lean"], sources) == {
        "Base",
        "Consumer",
        "Library",
    }


def test_failed_import_parsing_uses_whole_pool(
    small_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """A failed parser cannot produce a partial project plan."""

    def failed_parse(_):
        raise subprocess.CalledProcessError(1, "lean")

    monkeypatch.setitem(
        PLANNER["project_imports"].__globals__, "imported_modules", failed_parse
    )
    plan = _plan(
        monkeypatch,
        capsys,
        ["LeanPool/Base/Main.lean"],
        root=small_pool,
        EVENT_NAME="pull_request",
        CHANGED_FILES_PATH=str(small_pool / "changed"),
    )
    assert plan["mode"] == "single"


@pytest.mark.parametrize(
    ("changed", "affected"),
    [
        (["LeanPool/Other/Main.lean"], {"Other"}),
        (["LeanPool/projects/other.yaml"], {"Other"}),
        (["LeanPool/Other/formalization.yaml"], {"Other"}),
        # Everything that imports a changed project is checked again with it.
        (["LeanPool/Base/Main.lean"], {"Base", "Library", "Consumer"}),
        (["LeanPool/Consumer/Main.lean"], {"Consumer"}),
        (
            ["LeanPool/Consumer/Main.lean", "LeanPool/Other/Main.lean"],
            {"Consumer", "Other"},
        ),
        # Too expensive to compile again, itself or through an import.
        (["LeanPool/Heavy/Imports.lean"], set()),
        (["LeanPool/UsesHeavy/Main.lean"], set()),
        # A new project is compiled in full whatever the plan.
        (
            ["LeanPool/Heavy/Imports.lean", "LeanPool/Heavy/Main.lean"],
            {"Heavy", "UsesHeavy"},
        ),
        # Deleted projects and cards, and files outside the pool.
        (["LeanPool/Deleted/Main.lean"], set()),
        (["LeanPool/projects/deleted.yaml"], set()),
        (["LeanPool/Other/Main.lean", "README.md"], set()),
        (["LeanPool/Other/Main.lean", "lakefile.toml"], set()),
        (["LeanPool.lean"], set()),
        ([], set()),
    ],
)
@pytest.mark.usefixtures("fixture_import_graph")
def test_affected_projects_are_the_changed_ones_and_their_importers(
    small_pool: Path, changed: list[str], affected: set[str]
) -> None:
    """Only changes whose whole check is cheap leave the pool build aside."""
    sources = PLANNER["unit_sources"]()
    assert PLANNER["affected_projects"](changed, sources) == affected


@pytest.mark.parametrize(
    ("card", "affected"),
    [
        # The line inside the description is text, and the checks ignore it.
        (
            'slug: other\ndescription: "Text\nentry_module: LeanPool.Base\n"\n'
            "entry_module: LeanPool.Other\n",
            {"Other"},
        ),
        (
            'slug: other\ndescription: "Text\nentry_module: LeanPool.Base\n"\n'
            '"entry\\x5fmodule": LeanPool.Other.Imports\n',
            {"Other"},
        ),
        # Without one clear owner, the whole pool is checked.
        ("slug: other\n", set()),
        ("slug: other\nentry_module: LeanPool\n", set()),
        ("slug: other\nentry_module: [LeanPool.Other]\n", set()),
        ("slug: base\nentry_module: LeanPool.Other\n", set()),
        (
            "slug: other\nentry_module: LeanPool.Other\nentry_module: LeanPool.Base\n",
            set(),
        ),
        ('slug: other\nentry_module: "LeanPool.Other\n', set()),
        ("- entry_module: LeanPool.Other\n", set()),
        ("", set()),
    ],
)
@pytest.mark.usefixtures("fixture_import_graph")
def test_card_belongs_to_the_project_its_parsed_fields_name(
    small_pool: Path, card: str, affected: set[str]
) -> None:
    """The planner and the scoped checks agree on which project a card is for."""
    path = "LeanPool/projects/other.yaml"
    (small_pool / path).write_text(card)
    sources = PLANNER["unit_sources"]()
    assert PLANNER["affected_projects"]([path], sources) == affected


@pytest.mark.parametrize(
    "path", ["lakefile.toml", "python/lean_pool/quality.py", "LeanPool.lean"]
)
def test_queue_group_with_other_changes_checks_the_whole_pool(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    path: str,
) -> None:
    """A change of the pins, a checker or the root can affect every project."""
    plan = _plan(
        monkeypatch,
        capsys,
        ["LeanPool/RowlandPrimes/Imports.lean", path],
        EVENT_NAME="merge_group",
        MAIN_PASSED="true",
        CHANGED_FILES_PATH=str(tmp_path / "changed.txt"),
    )
    assert plan["mode"] in {"single", "sharded"}


@pytest.mark.usefixtures("fixture_import_graph")
def test_card_change_checks_the_whole_pool_without_a_yaml_parser(
    small_pool: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Plain Python can still plan; it only cannot narrow a card change."""
    monkeypatch.setitem(PLANNER["card_project"].__globals__, "combine", None)
    sources = PLANNER["unit_sources"]()
    affected = PLANNER["affected_projects"]
    assert affected(["LeanPool/projects/other.yaml"], sources) == set()
    assert affected(["LeanPool/Other/Main.lean"], sources) == {"Other"}


@pytest.mark.parametrize(
    ("environment", "mode"),
    [
        ({"EVENT_NAME": "pull_request"}, "projects"),
        # No pool build to restore: compiling the projects is all the more apt.
        ({"EVENT_NAME": "pull_request", "COLD": "true"}, "projects"),
        ({"EVENT_NAME": "merge_group", "MAIN_PASSED": "true"}, "projects"),
        # Without a green main, nothing vouches for the other projects.
        ({"EVENT_NAME": "merge_group", "MAIN_PASSED": "false"}, "single"),
        ({"EVENT_NAME": "merge_group"}, "single"),
        # Main takes over a cold group's build, so that has to be the whole pool.
        (
            {"EVENT_NAME": "merge_group", "MAIN_PASSED": "true", "COLD": "true"},
            "sharded",
        ),
        (
            {"EVENT_NAME": "merge_group", "MAIN_PASSED": "true", "FORCE_FULL": "true"},
            "sharded",
        ),
        (
            {
                "EVENT_NAME": "merge_group",
                "MAIN_PASSED": "true",
                "DIFF_AVAILABLE": "false",
            },
            "sharded",
        ),
        ({"EVENT_NAME": "push"}, "single"),
        ({"EVENT_NAME": "push", "MAIN_PASSED": "true"}, "single"),
        ({}, "single"),
        ({"EVENT_NAME": "pull_request", "MINIMAL_BUILD": "true"}, "single"),
        ({"EVENT_NAME": "pull_request", "FORCE_FULL": "true"}, "sharded"),
        ({"EVENT_NAME": "pull_request", "DIFF_AVAILABLE": "false"}, "sharded"),
    ],
)
@pytest.mark.usefixtures("fixture_import_graph")
def test_only_pull_requests_and_queue_groups_leave_the_pool_build_aside(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    environment: dict[str, str],
    mode: str,
) -> None:
    """Main and requested full builds check the whole pool whatever changed."""
    environment["CHANGED_FILES_PATH"] = str(tmp_path / "changed.txt")
    changed = ["LeanPool/RowlandPrimes/Imports.lean"]
    plan = _plan(monkeypatch, capsys, changed, **environment)
    assert plan["mode"] == mode
    assert plan.get("projects", "") == ("RowlandPrimes" if mode == "projects" else "")


def test_rebase_validates_new_importer_outside_project_budget(
    small_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    fixture_import_graph: dict[str, set[str]],
) -> None:
    """A scoped build artifact cannot substitute for checking a new importer."""
    changed = ["LeanPool/Other/Main.lean"]
    env = {
        "EVENT_NAME": "pull_request",
        "CHANGED_FILES_PATH": str(small_pool / "changed"),
    }
    prior = _plan(monkeypatch, capsys, changed, root=small_pool, **env)
    assert prior["mode"] == "projects"
    assert prior["projects"] == "Other"

    importer = small_pool / "LeanPool/NewImporter"
    importer.mkdir()
    (importer / "Main.lean").write_text(
        "module\npublic import LeanPool.Other.Main\n"
        + "-" * PLANNER["RECOMPILE_SECONDS"]
    )
    (importer / "Imports.lean").write_text("import LeanPool.NewImporter.Main\n")
    subprocess.run(["git", "add", "LeanPool/NewImporter"], check=True)
    fixture_import_graph["NewImporter"] = {"Other"}
    after = _plan(monkeypatch, capsys, changed, root=small_pool, **env)
    assert after["mode"] == "single"

    workflow = yaml.safe_load((ROOT / PLANNER["LEAN_WORKFLOW"]).read_text())
    steps = workflow["jobs"]["rebase"]["steps"]
    commands = [step.get("run", "") for step in steps]
    restore = next(
        i for i, run in enumerate(commands) if "rebase_fastpath restore " in run
    )
    receipts = next(
        i for i, run in enumerate(commands) if "ci_validation_artifacts" in run
    )
    validation = next(
        i for i, run in enumerate(commands) if "validation_cache lint" in run
    )
    assert restore < receipts < validation
    assert "if" not in steps[validation]
    assert "lint-style LeanPool" in commands[validation]
    assert "validation_cache quality" in commands[validation]
    assert "--units" not in commands[validation]


def test_formalization_metadata_does_not_add_dirty_projects(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    """Metadata alone uses the warm build, and a mixed diff shards Lean changes."""
    monkeypatch.chdir(ROOT)
    sources = PLANNER["unit_sources"]()
    largest = sorted(sources, key=lambda name: (-len(sources[name]), name))[:6]
    metadata = [f"LeanPool/{name}/formalization.yaml" for name in sources]
    listing = str(tmp_path / "changed.txt")
    metadata_only = _plan(monkeypatch, capsys, metadata, CHANGED_FILES_PATH=listing)
    assert metadata_only["mode"] == "single"
    assert "0 dirty project(s)" in metadata_only["reason"]

    lean = [f"LeanPool/{name}/Changed.lean" for name in largest]
    mixed = _plan(monkeypatch, capsys, [*lean, *metadata], CHANGED_FILES_PATH=listing)
    assert mixed["mode"] == "sharded"
    assert sorted(
        project
        for shard in mixed["matrix"]["include"]
        for project in shard["projects"].split()
    ) == sorted(largest)


# The files of PR 1741, whose Lean job took 40 minutes to check nothing.
REVIEW_TOOLING_CHANGE = [
    ".github/CODE_QUALITY.md",
    ".github/review-rubrics/significance.md",
    "AGENTS.md",
    "CLAUDE.md",
    "CONTRIBUTING.md",
    "python/lean_pool/queue_guard.py",
    "python/lean_pool/review.py",
    "python/tests/test_queue_guard.py",
    "python/tests/test_review.py",
]


@pytest.mark.parametrize(
    ("environment", "mode"),
    [
        ({"EVENT_NAME": "pull_request"}, "skip"),
        ({"EVENT_NAME": "pull_request", "COLD": "true"}, "skip"),
        ({"EVENT_NAME": "merge_group"}, "skip"),
        ({"EVENT_NAME": "merge_group", "COLD": "true"}, "sharded"),
        ({"EVENT_NAME": "push"}, "single"),
        ({}, "single"),
        ({"EVENT_NAME": "pull_request", "MINIMAL_BUILD": "true"}, "single"),
        ({"EVENT_NAME": "pull_request", "FORCE_FULL": "true"}, "sharded"),
        ({"EVENT_NAME": "pull_request", "DIFF_AVAILABLE": "false"}, "sharded"),
    ],
)
def test_change_without_lean_inputs_skips_only_when_no_build_is_needed(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    environment: dict[str, str],
    mode: str,
) -> None:
    """Main, a cold queue group and Exposition Verify still need the build."""
    environment["CHANGED_FILES_PATH"] = str(tmp_path / "changed.txt")
    plan = _plan(monkeypatch, capsys, REVIEW_TOOLING_CHANGE, **environment)
    assert plan["mode"] == mode


@pytest.mark.parametrize(
    ("environment", "mode"),
    [
        ({"EVENT_NAME": "merge_group", "COLD": "true"}, "sharded"),
        ({"EVENT_NAME": "merge_group"}, "skip"),
        ({"EVENT_NAME": "pull_request", "MINIMAL_BUILD": "true"}, "single"),
    ],
)
def test_required_build_guard_precedes_readme_shortcut(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    environment: dict[str, str],
    mode: str,
) -> None:
    """A README-only change still produces an artifact when another job needs it."""
    plan = _plan(
        monkeypatch,
        capsys,
        ["README.md"],
        CHANGED_FILES_PATH=str(tmp_path / "changed.txt"),
        **environment,
    )
    assert plan["mode"] == mode


def test_dynamic_python_dependency_is_a_build_input(tmp_path: Path) -> None:
    """A relative dynamic import cannot make a changed helper skippable."""
    package = tmp_path / "python/lean_pool"
    package.mkdir(parents=True)
    workflow = tmp_path / PLANNER["LEAN_WORKFLOW"]
    workflow.parent.mkdir(parents=True)
    workflow.write_text("run: python -m lean_pool.entry\n")
    (package / "entry.py").write_text(
        "from importlib import import_module\nimport_module('.helper', __package__)\n"
    )
    (package / "helper.py").touch()
    reached = PLANNER["lean_job_python"](tmp_path)
    helper = "python/lean_pool/helper.py"
    assert PLANNER["is_lean_input"](helper, reached)
    for path in PLANNER["REVIEW_ONLY_PYTHON"]:
        assert PLANNER["is_lean_input"](path, reached)


def test_one_lean_input_among_skippable_files_builds(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    """Unknown, deleted and quoted paths count as inputs along with known ones."""
    listing = str(tmp_path / "changed.txt")
    for path in (
        "LeanPool/CramerWold.lean",
        "LeanPool/projects/new-project.yaml",
        "LICENSE",
        "docbuild/lakefile.toml",
        ".github/actions/install-lean/action.yml",
        "python/tests/conftest.py",
        "python/lean_pool/schemas/formalization-v0.4.schema.json",
        "scripts/ci/deleted-helper.py",
        "a-new-directory/notes.md",
        '"caf\\303\\251.md"',
    ):
        plan = _plan(
            monkeypatch,
            capsys,
            [*REVIEW_TOOLING_CHANGE, path],
            CHANGED_FILES_PATH=listing,
            EVENT_NAME="pull_request",
        )
        assert plan["mode"] != "skip", path


def test_receipt_and_build_inputs_are_never_skippable() -> None:
    """The skip rule agrees with every other list of Lean inputs."""
    python = PLANNER["lean_job_python"]()
    for path in PLANNER["GLOBAL_BUILD_INPUTS"] | set(GLOBAL_INPUTS):
        assert PLANNER["is_lean_input"](path, python), path


def test_every_module_the_lean_workflow_runs_is_an_input() -> None:
    """Commands in the workflow, and what they import, are found in its text."""
    python = PLANNER["lean_job_python"]()
    workflow = (ROOT / PLANNER["LEAN_WORKFLOW"]).read_text()
    commands = set(re.findall(r"-m lean_pool\.(\w+)", workflow))
    assert {"validation_cache", "challenges", "ci_cache"} <= commands
    for name in commands:
        assert f"python/lean_pool/{name}.py" in python
    # Reached only through imports, at the top of a file and inside a function.
    assert "python/lean_pool/registry.py" in python
    assert "python/lean_pool/quality.py" in python
    assert "python/lean_pool/exposition/source_text.py" in python


def test_imports_are_followed_in_every_spelling(tmp_path: Path) -> None:
    """Relative, nested, plain and subprocess uses of a module all count."""
    package = tmp_path / "python/lean_pool"
    (package / "nested").mkdir(parents=True)
    workflow = tmp_path / PLANNER["LEAN_WORKFLOW"]
    workflow.parent.mkdir(parents=True)
    workflow.write_text("run: python -m lean_pool.entry\n")
    (package / "entry.py").write_text(
        "import lean_pool.plain\n"
        "from lean_pool import listed as renamed\n"
        "def later():\n"
        "    from .nested import deep\n"
        "    run(['python', '-m', 'lean_pool.command'])\n"
    )
    (package / "nested/deep.py").write_text("from ..parent import value\n")
    (package / "unrelated.py").write_text("import lean_pool.entry\n")
    reached = PLANNER["lean_job_python"](tmp_path)
    for name in ("entry", "plain", "listed", "nested/deep", "command", "parent"):
        assert f"python/lean_pool/{name}.py" in reached, name
    assert "python/lean_pool/nested/__init__.py" in reached
    assert "python/lean_pool/unrelated.py" not in reached


def test_checked_in_costs_are_well_formed() -> None:
    """The committed measurement parses and holds non-negative seconds."""
    document = json.loads((ROOT / "scripts/ci/build-costs.json").read_text())
    seconds = document["seconds"]
    assert seconds and list(seconds) == sorted(seconds)
    assert all(isinstance(value, int) and value >= 0 for value in seconds.values())
    assert PLANNER["load_measured_costs"]() == {
        name: float(value) for name, value in seconds.items()
    }


HOUR = 3600.0


@pytest.fixture
def giant_pool(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """A pool with one project too large for a job, and the times CI recorded.

    `Giant` has forty certificates of half an hour on one base, and an index that
    imports them all. The parser is replaced, because Python CI has no Lean.
    """
    pool = tmp_path / "pool/LeanPool"
    certificates = [f"Cert{index:02d}" for index in range(40)]
    files = {f"Giant/{name}": ["LeanPool.Giant.Base"] for name in certificates}
    files |= {"Giant/Base": ["Mathlib.Order.Basic"]}
    files["Giant/Imports"] = [f"LeanPool.Giant.{name}" for name in certificates]
    files |= {f"Small{index}/Main": [] for index in range(6)}
    files["Reader/Main"] = ["LeanPool.Giant.Base"]
    seconds = dict.fromkeys(files, 60.0)
    seconds |= {f"Giant/{name}": HOUR / 2 for name in certificates}
    for name, imports in files.items():
        path = pool / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("".join(f"import {module}\n" for module in imports))
    times = {f"LeanPool.{n.replace('/', '.')}": value for n, value in seconds.items()}
    recorded = tmp_path / "build-times.json"
    recorded.write_text(json.dumps({"version": 1, "seconds": times}))
    monkeypatch.setitem(
        PLANNER["PoolSources"].imports.func.__globals__,
        "imported_modules",
        lambda paths: [
            [line.removeprefix("import ") for line in path.read_text().splitlines()]
            for path in paths
        ],
    )
    monkeypatch.setenv("BUILD_TIMES", str(recorded))
    monkeypatch.setenv("SHARD_MODULES", str(tmp_path / "shards"))
    return tmp_path / "pool"


def _shard_modules(pool: Path) -> dict[str, list[str]]:
    """The module list that each shard gets."""
    return {
        path.stem: path.read_text().split()
        for path in sorted((pool.parent / "shards").glob("*.txt"))
    }


def test_a_cold_build_divides_a_project_too_large_for_one_job(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Its parts go to different shards; the index is left to the last job."""
    plan = _plan(monkeypatch, capsys, root=giant_pool, COLD="true")
    include = plan["matrix"]["include"]
    parts = [entry["parts"] for entry in include if entry["parts"]]
    assert sorted(parts) == ["Giant (part 1 of 2)", "Giant (part 2 of 2)"]
    assert "Giant in 2 parts" in plan["reason"]
    assert "modules" not in plan
    projects = [name for entry in include for name in entry["projects"].split()]
    assert sorted(projects) == ["Reader", *(f"Small{index}" for index in range(6))]
    lists = _shard_modules(giant_pool)
    assert list(lists) == [entry["shard"] for entry in include]
    built = {module for modules in lists.values() for module in modules}
    everything = {
        ".".join(path.relative_to(giant_pool).with_suffix("").parts)
        for path in giant_pool.rglob("*.lean")
    }
    assert everything - built == {"LeanPool.Giant.Imports"}
    assert plan["tail_seconds"] == 60
    assert max(plan["shard_seconds"]) <= PLANNER["SHARD_SECONDS"]


@pytest.mark.parametrize("obstacle", ["parser", "caller", "times"])
def test_projects_stay_whole_when_they_cannot_be_divided(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    obstacle: str,
) -> None:
    """Without imports, module lists or times, a shard still builds each project."""

    def failed_parse(paths: list[Path]) -> None:
        raise ValueError("no parser")

    if obstacle == "parser":
        monkeypatch.setitem(
            PLANNER["PoolSources"].imports.func.__globals__,
            "imported_modules",
            failed_parse,
        )
    elif obstacle == "caller":
        monkeypatch.delenv("SHARD_MODULES")
    else:
        monkeypatch.delenv("BUILD_TIMES")
    plan = _plan(monkeypatch, capsys, root=giant_pool, COLD="true")
    include = plan["matrix"]["include"]
    assert not any(entry["parts"] for entry in include)
    projects = [name for entry in include for name in entry["projects"].split()]
    assert sorted(projects) == sorted(PLANNER["unit_sources"]())


@pytest.mark.parametrize(
    ("changed", "mode"),
    [
        # Everything in the project imports it: 20 hours of compilation.
        ("LeanPool/Giant/Base.lean", "sharded"),
        # Only the index imports it.
        ("LeanPool/Giant/Cert00.lean", "single"),
        ("LeanPool/Giant/Imports.lean", "single"),
    ],
)
def test_a_pull_request_is_sharded_by_what_it_makes_lake_compile(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    changed: str,
    mode: str,
) -> None:
    """A single project is divided too, but only when the change is that large."""
    environment = {
        "EVENT_NAME": "pull_request",
        "CHANGED_FILES_PATH": str(giant_pool.parent / "changed.txt"),
    }
    plan = _plan(monkeypatch, capsys, [changed], root=giant_pool, **environment)
    assert plan["mode"] == mode
    if mode == "sharded":
        parts = {entry["parts"] for entry in plan["matrix"]["include"]}
        assert {"Giant (part 1 of 2)", "Giant (part 2 of 2)"} <= parts
        # `Reader` imports the project, so its shard compiles it again.
        assert any("Reader" in e["projects"] for e in plan["matrix"]["include"])
    # The queue and main take over the pull request's outputs.
    environment["EVENT_NAME"] = "merge_group"
    plan = _plan(monkeypatch, capsys, [changed], root=giant_pool, **environment)
    assert plan["mode"] == "single"


def test_a_new_project_without_times_is_sharded_when_it_may_be_too_slow(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The import of ErdosNesetril took 355 of a job's 360 minutes."""
    recorded = Path(os.environ["BUILD_TIMES"])
    document = json.loads(recorded.read_text())
    # `Small0` sets the pool's rate: a byte takes one second.
    document["seconds"] = {"LeanPool.Small0.Main": 10.0}
    recorded.write_text(json.dumps(document))
    monkeypatch.setitem(
        PLANNER["PoolCosts"].__init__.__globals__, "load_measured_costs", dict
    )
    (giant_pool / "LeanPool/Small0/Main.lean").write_text("-" * 10)
    new = giant_pool / "LeanPool/New"
    new.mkdir()
    changed = []
    environment = {
        "EVENT_NAME": "pull_request",
        "CHANGED_FILES_PATH": str(giant_pool.parent / "changed.txt"),
    }
    for hours, mode in ((2, "projects"), (4, "sharded")):
        for index in range(4):
            path = new / f"Part{index}.lean"
            path.write_text("-" * round(hours * HOUR / 4))
            changed.append(path.relative_to(giant_pool).as_posix())
        plan = _plan(monkeypatch, capsys, changed, root=giant_pool, **environment)
        assert plan["mode"] == mode, hours


def test_an_edited_workflow_tries_a_divided_project(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Its queue group will not run the shard jobs, so its own run has to."""
    environment = {
        "EVENT_NAME": "pull_request",
        "CHANGED_FILES_PATH": str(giant_pool.parent / "changed.txt"),
    }
    changed = [PLANNER["LEAN_WORKFLOW"]]
    plan = _plan(monkeypatch, capsys, changed, root=giant_pool, **environment)
    assert plan["mode"] == "sharded"
    include = plan["matrix"]["include"]
    assert sorted(e["parts"] for e in include) == [
        "Giant (part 1 of 2)",
        "Giant (part 2 of 2)",
    ]
    assert sum(len(entry["projects"].split()) for entry in include) == 2


def test_the_trial_passes_over_a_project_that_stays_whole_beside_others(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """CategoryTheoryToolkit: divided alone, but not next to the two whole ones."""
    recorded = Path(os.environ["BUILD_TIMES"])
    document = json.loads(recorded.read_text())
    # The two whole projects take 120 seconds, three quarters of this one. Beside
    # them, dividing it saves less than its index costs in the job after them.
    leaves = [f"Leaf{index:02d}" for index in range(29)]
    seconds = dict.fromkeys(leaves, 5.0) | {"Index": 15.0}
    for name, duration in seconds.items():
        path = giant_pool / f"LeanPool/Decoy/{name}.lean"
        path.parent.mkdir(exist_ok=True)
        imports = leaves if name == "Index" else ()
        path.write_text("".join(f"import LeanPool.Decoy.{leaf}\n" for leaf in imports))
        document["seconds"][f"LeanPool.Decoy.{name}"] = duration
    recorded.write_text(json.dumps(document))
    monkeypatch.chdir(giant_pool)
    alone, _ = PLANNER["job_items"](
        PLANNER["unit_sources"](), {"Decoy"}, document["seconds"], {"Decoy": 120.0}
    )
    assert len(alone) == 2
    plan = _plan(
        monkeypatch,
        capsys,
        [PLANNER["LEAN_WORKFLOW"]],
        root=giant_pool,
        EVENT_NAME="pull_request",
        CHANGED_FILES_PATH=str(giant_pool.parent / "changed.txt"),
    )
    parts = [entry["parts"] for entry in plan["matrix"]["include"]]
    assert sorted(parts) == ["Giant (part 1 of 2)", "Giant (part 2 of 2)"]


def test_recorded_times_replace_the_checked_in_cost(
    giant_pool: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An optimized project is planned with its new time at once."""
    recorded = Path(os.environ["BUILD_TIMES"])
    document = json.loads(recorded.read_text())
    monkeypatch.chdir(giant_pool)
    before = PLANNER["predicted_costs"](PLANNER["unit_sources"]())
    assert before["Giant"] == pytest.approx(20 * HOUR + 120)
    for index in range(40):
        document["seconds"][f"LeanPool.Giant.Cert{index:02d}"] = 60.0
    recorded.write_text(json.dumps(document))
    after = PLANNER["predicted_costs"](PLANNER["unit_sources"]())
    assert after["Giant"] == pytest.approx(42 * 60)


def test_projects_that_share_much_work_are_planned_together(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """TernaryGoldbachCompletion: 6 hours of its own, 12 in what it imports."""
    follower = giant_pool / "LeanPool/Small0/Main.lean"
    follower.write_text(
        "".join(f"import LeanPool.Giant.Cert{index:02d}\n" for index in range(3))
    )
    plan = _plan(monkeypatch, capsys, root=giant_pool, COLD="true")
    include = plan["matrix"]["include"]
    parts = [entry["parts"] for entry in include if entry["parts"]]
    assert sorted(parts) == [f"Giant, Small0 (part {part} of 2)" for part in (1, 2)]
    # Its imports are in the same part, so one shard builds and validates it.
    [holder] = [entry for entry in include if "Small0" in entry["projects"].split()]
    built = _shard_modules(giant_pool)[holder["shard"]]
    assert {f"LeanPool.Giant.Cert{index:02d}" for index in range(3)} <= set(built)
    assert max(plan["shard_seconds"]) <= PLANNER["SHARD_SECONDS"]


def test_a_project_without_file_times_is_divided_by_equal_shares(
    giant_pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """One large file of data must not pass for most of the project's work."""
    monkeypatch.delenv("BUILD_TIMES")
    monkeypatch.setitem(
        PLANNER["PoolCosts"].__init__.__globals__,
        "load_measured_costs",
        lambda: {"Giant": 20 * HOUR},
    )
    base = giant_pool / "LeanPool/Giant/Base.lean"
    base.write_text("import Mathlib.Order.Basic\n" * 5000)
    plan = _plan(monkeypatch, capsys, root=giant_pool, COLD="true")
    parts = [entry["parts"] for entry in plan["matrix"]["include"] if entry["parts"]]
    # The base has an equal share too, so its other importer joins the project.
    assert sorted(parts) == [f"Giant, Reader (part {part} of 2)" for part in (1, 2)]
    first, second = (
        sum(name.startswith("LeanPool.Giant.") for name in modules)
        for modules in _shard_modules(giant_pool).values()
        if any(name.startswith("LeanPool.Giant.") for name in modules)
    )
    assert first == second == 21
