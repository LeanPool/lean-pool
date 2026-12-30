"""Cost-balanced CI build sharding (`scripts/ci/plan-build-shards.py`)."""

from __future__ import annotations

import json
import math
import re
import runpy
import shutil
import subprocess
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
