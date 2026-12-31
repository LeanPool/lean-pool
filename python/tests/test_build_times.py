"""Tests for the build times that travel with the compiled modules."""

import json
import subprocess
from pathlib import Path

import pytest

from lean_pool import build_time_limits as limits
from lean_pool import build_times, rebase_fastpath

LOG = """\
2026-12-29T18:43:01.1Z ✔ [2/9] Built LeanPool.A.Main (12s)
✔ [3/9] Built LeanPool.A (850ms)
✔ [4/9] Built LeanPool.A.Main:c.o (3s)
✔ [5/9] Built Mathlib.Order (7s)
✖ [6/9] Building LeanPool.A.Broken (9s)
"""


@pytest.fixture
def pool(tmp_path: Path) -> Path:
    """A repository with three modules and the outputs of two of them."""
    for name in ("A", "A/Main", "A/Late"):
        source = tmp_path / f"LeanPool/{name}.lean"
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("module\n")
    for name in ("A", "A/Main"):
        output = tmp_path / f".lake/build/lib/lean/LeanPool/{name}.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(b"compiled")
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "add", "LeanPool"], cwd=tmp_path, check=True)
    return tmp_path


def test_recorded_times_are_collected_for_the_planner(pool: Path) -> None:
    """Each compiled module of the pool gets its time, and only those."""
    assert build_times.record(pool, LOG) == 2
    output = pool / "times/build-times.json"
    assert build_times.collect(pool, output) == (2, 3)
    assert build_times.load(output) == {"LeanPool.A.Main": 12.0, "LeanPool.A": 0.8}


def test_a_rebuild_replaces_the_time(pool: Path) -> None:
    """A project that became faster is planned with its new time."""
    build_times.record(pool, LOG)
    assert build_times.record(pool, "Built LeanPool.A.Main (4s)\n") == 1
    output = pool / "build-times.json"
    build_times.collect(pool, output)
    assert build_times.load(output)["LeanPool.A.Main"] == 4.0


def test_the_gate_never_accepts_a_time_recorded_for_planning(pool: Path) -> None:
    """Only the gate's receipt, which names the outputs, proves a build time."""
    path = "LeanPool/A/Main.lean"
    build_times.record(pool, LOG)
    assert limits.recorded_seconds(pool, path) is None
    limits.record_seconds(pool, path, 12.0, added=True)
    build_times.record(pool, LOG)
    assert limits.recorded_seconds(pool, path, added=True) == 12.0


def test_times_travel_with_a_pull_requests_outputs(pool: Path) -> None:
    """The queue and main receive the times without a hand-over of their own."""
    build_times.record(pool, LOG)
    packed = {path.name for path in rebase_fastpath.project_build_files(pool, {"A"})}
    assert {"A.timing.json", "Main.timing.json"} <= packed


def test_a_stopped_shard_ships_the_times_of_finished_modules(pool: Path) -> None:
    """A shard out of time hands on complete modules, their times included."""
    build_times.record(pool, LOG)
    finished = ".lake/build/lib/lean/LeanPool/A/Main"
    trace = {"schemaVersion": "2025-09-10", "depHash": "1", "log": [], "outputs": {}}
    (pool / f"{finished}.trace").write_text(json.dumps(trace))
    names = [f"{finished}.trace", f"{finished}.timing.json"]
    unfinished = ".lake/build/lib/lean/LeanPool/A.timing.json"
    assert limits.complete_outputs([*names, unfinished], pool) == names


@pytest.mark.parametrize(
    "content",
    [
        None,
        "",
        "[]",
        '{"version": 2, "seconds": {"LeanPool.A": 1}}',
        '{"version": 1, "seconds": []}',
        '{"version": 1}',
    ],
)
def test_unusable_times_are_ignored(tmp_path: Path, content: str | None) -> None:
    """A missing or damaged file degrades the balance, never the build."""
    path = tmp_path / "build-times.json"
    if content is not None:
        path.write_text(content)
    assert build_times.load(path) == {}


def test_unusable_entries_are_dropped(tmp_path: Path) -> None:
    """One bad entry does not cost the other times."""
    path = tmp_path / "build-times.json"
    seconds = {"LeanPool.A": 1.5, "B": -1, "C": True, "D": "2", "E": float("nan")}
    path.write_text(json.dumps({"version": 1, "seconds": seconds}))
    assert build_times.load(path) == {"LeanPool.A": 1.5}


def test_unreadable_receipt_counts_as_no_time(pool: Path) -> None:
    """A truncated receipt is skipped when the times are collected."""
    build_times.record(pool, LOG)
    receipt = pool / ".lake/build/lib/lean/LeanPool/A/Main.timing.json"
    receipt.write_text("{")
    assert build_times.collect(pool, pool / "times.json") == (1, 3)


def test_command_line_records_and_collects(
    pool: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """The two commands that the workflow runs."""
    monkeypatch.chdir(pool)
    Path("lean-build.log").write_text(LOG)
    assert build_times.main(["record", "--log", "lean-build.log"]) == 0
    assert build_times.main(["collect", "--output", "out/build-times.json"]) == 0
    assert "times of 2 of 3 modules" in capsys.readouterr().out
