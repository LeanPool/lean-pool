"""Filling the shard cost table for projects imported since the last cold run.

`scripts/ci/measure-build-costs.py --fill-missing` measures a project from
the runs of the pull requests that changed it. These tests cover what it
reads from those runs and what it may write to `build-costs.json`.
"""

from __future__ import annotations

import json
import runpy
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
PLANNER = runpy.run_path(str(ROOT / "scripts/ci/plan-build-shards.py"))
MEASURER = runpy.run_path(str(ROOT / "scripts/ci/measure-build-costs.py"))
PROJECT = {
    "LeanPool.Sample": 100,
    "LeanPool.Sample.Core": 600,
    "LeanPool.Sample.Main": 300,
}


def built(module: str, duration: str) -> str:
    """Return one Lake `Built` line as it appears in a job log."""
    return f"2026-12-01T00:00:00Z ✔ [1/9] Built {module} ({duration})"


def run_git(repository: Path, *arguments: str) -> None:
    """Run git in a test repository with a fixed identity."""
    identity = ["-c", "user.name=Test", "-c", "user.email=test@example.org"]
    subprocess.run(["git", "-C", str(repository), *identity, *arguments], check=True)


def commit_files(repository: Path, names: list[str], subject: str) -> None:
    """Commit new or changed files under `subject`."""
    for name in names:
        path = repository / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(path.read_text() + "x\n" if path.exists() else "x\n")
        run_git(repository, "add", name)
    run_git(repository, "commit", "--quiet", "--message", subject)


def commit_file(repository: Path, name: str, subject: str) -> None:
    """Commit one new or changed file under `subject`."""
    commit_files(repository, [name], subject)


def test_module_seconds_keeps_the_longest_build_of_each_module() -> None:
    """A module built by two jobs of one run counts once, at its longer time."""
    log = [
        built("LeanPool.Sample.Core", "12s"),
        built("LeanPool.Sample.Core", "90.5s"),
        built("LeanPool.Sample", "250ms"),
        built("LeanPool.Sample:c.o", "9s"),
        built("LeanPoolLinters", "3s"),
        "⣿ [2/9] Running LeanPool.Sample.Main (5s)",
    ]
    assert MEASURER["module_seconds"](log) == {
        "LeanPool.Sample.Core": 90.5,
        "LeanPool.Sample": 0.25,
    }


def test_units_and_their_modules_match_the_planner(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The measurer lists exactly the planner's units and source files."""
    for name in (
        "LeanPool/Directory/Imports.lean",
        "LeanPool/Directory/Deep/Leaf.lean",
        "LeanPool/Directory.lean",
        "LeanPool/SingleFile.lean",
        "LeanPool/NoUmbrella/Only.lean",
        "LeanPool/projects/card.yaml",
        "LeanPool/projects/Stray.lean",
        "LeanPool/README.md",
    ):
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("x" * len(name))
    monkeypatch.chdir(tmp_path)
    planned = {
        unit: {
            ".".join(path.with_suffix("").parts): path.stat().st_size
            for path in sources
        }
        for unit, sources in PLANNER["unit_sources"]().items()
    }
    assert MEASURER["unit_modules"](tmp_path) == planned
    assert planned["Directory"] == {
        "LeanPool.Directory": len("LeanPool/Directory.lean"),
        "LeanPool.Directory.Imports": len("LeanPool/Directory/Imports.lean"),
        "LeanPool.Directory.Deep.Leaf": len("LeanPool/Directory/Deep/Leaf.lean"),
    }
    assert set(planned["SingleFile"]) == {"LeanPool.SingleFile"}
    assert set(planned) == {"Directory", "SingleFile", "NoUmbrella"}


def test_unit_history_names_every_pull_request_that_changed_the_unit(
    tmp_path: Path,
) -> None:
    """Imports, extensions, edits and renames count; a pool-wide merge does not."""
    run_git(tmp_path, "init", "--quiet")
    commit_file(tmp_path, "LeanPool/Other/A.lean", "Add Other (#3)")
    commit_file(tmp_path, "LeanPool/Sample/Core.lean", "Add Sample (#12)")
    commit_file(tmp_path, "LeanPool/Sample/Core.lean", "Speed up Sample (#15)")
    commit_file(tmp_path, "LeanPool/Sample/More.lean", "Extend Sample (#20)")
    commit_file(tmp_path, "LeanPool/Single.lean", "Add Single (#7)")
    commit_file(tmp_path, "LeanPool/Direct/A.lean", "Pushed without a pull request")
    limit = MEASURER["REPOSITORY_WIDE_UNITS"]
    everywhere = [f"LeanPool/Unit{index}/Challenge.lean" for index in range(limit)]
    commit_files(
        tmp_path,
        [
            *everywhere,
            "LeanPool/Sample/Challenge.lean",
            "LeanPool/Sample/Core.lean",
            "LeanPool/Sample/formalization.yaml",
            "LeanPool/projects/x.yaml",
        ],
        "Require a challenge in every project (#30)",
    )
    history = MEASURER["unit_history"]
    assert history(tmp_path, "Sample") == ([12, 15, 20], {"LeanPool.Sample.Challenge"})
    assert history(tmp_path, "Single") == ([7], set())
    assert history(tmp_path, "Direct") == ([], {"LeanPool.Direct.A"})
    assert history(tmp_path, "Absent") == ([], set())
    assert history(tmp_path, "Unit0") == ([], {"LeanPool.Unit0.Challenge"})
    commit_files(
        tmp_path,
        [f"LeanPool/Pair{index}/A.lean" for index in range(limit)],
        "Import related projects (#40)",
    )
    assert history(tmp_path, "Pair0") == ([40], set())
    run_git(tmp_path, "mv", "LeanPool/Sample/More.lean", "LeanPool/Sample/Renamed.lean")
    run_git(tmp_path, "commit", "--quiet", "--message", "Rename a Sample file (#50)")
    assert history(tmp_path, "Sample")[0] == [12, 15, 20, 50]
    commit_file(tmp_path, "LeanPool/Sample.lean", "Add the Sample umbrella (#60)")
    commit_file(tmp_path, "LeanPool/Sample.lean", "Tidy the Sample umbrella (#61)")
    commit_file(tmp_path, "LeanPool/SampleExtended.lean", "Add another unit (#62)")
    assert history(tmp_path, "Sample")[0] == [12, 15, 20, 50, 60, 61]


def test_covered_seconds_takes_the_most_recent_build_and_stops_when_complete() -> None:
    """Runs arrive newest first: an older, slower build of a module is not its cost."""
    read: list[int] = []

    def runs():
        logs = [
            [
                built("LeanPool.Sample.Core", "40s"),
                built("LeanPool.Sample.Core", "45s"),
            ],
            [
                "\n".join([built("LeanPool.Sample.Core", "100s"), "error: failed"]),
                "\n".join(
                    [
                        built("LeanPool.Sample.Main", "30s"),
                        built("LeanPool.Sample", "1s"),
                    ]
                ),
            ],
            [built("LeanPool.Sample.Main", "999s")],
        ]
        for index, texts in enumerate(logs):
            read.append(index)
            yield texts

    assert MEASURER["covered_seconds"](PROJECT, runs()) == (76.0, 1.0)
    assert read == [0, 1]


def test_covered_seconds_ignores_other_projects_and_weighs_coverage_by_size() -> None:
    """Another project's modules add nothing; a small unseen file costs little."""
    runs = [
        [
            "\n".join(
                [
                    built("LeanPool.Sample.Core", "10s"),
                    built("LeanPool.SampleExtended.Core", "500s"),
                    built("LeanPool.Sample.Removed", "70s"),
                ]
            )
        ]
    ]
    seconds, coverage = MEASURER["covered_seconds"](PROJECT, runs)
    assert seconds == 10.0
    assert coverage == pytest.approx(600 / 1000)
    assert MEASURER["covered_seconds"]({}, runs) == (0.0, 0.0)
    assert MEASURER["covered_seconds"]({"LeanPool.Sample.Core": 0}, runs) == (10.0, 0.0)


def test_sources_that_no_run_shows_are_not_waited_for_but_lower_the_coverage() -> None:
    """A file a repository-wide merge added may be most of an untimed project."""
    modules = {"LeanPool.Sample.Core": 10, "LeanPool.Sample.Challenge": 990}
    unseen = frozenset({"LeanPool.Sample.Challenge"})
    read: list[int] = []

    def runs(logs: list[list[str]]):
        for index, texts in enumerate(logs):
            read.append(index)
            yield texts

    core = [built("LeanPool.Sample.Core", "10s")]
    older = [built("LeanPool.Sample.Core", "70s")]
    measure = MEASURER["covered_seconds"]
    assert measure(modules, runs([core, older]), unseen) == (10.0, 0.01)
    assert read == [0]
    read.clear()
    assert measure(modules, runs([core, older])) == (10.0, 0.01)
    assert read == [0, 1]
    challenge = [built("LeanPool.Sample.Challenge", "5s")]
    assert measure(modules, runs([challenge, core]), unseen) == (15.0, 1.0)
    assert MEASURER["filled"]({}, {"Sample": (10.0, 0.01)}) == {}


def test_filled_adds_only_covered_units_and_changes_no_entry(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """An existing cost stays; thin or failed measurements are left out."""
    table = {"Measured": 500, "Zeta": 9}
    measurements = {
        "Measured": (1.0, 1.0),
        "Complete": (1234.6, 1.0),
        "AtThreshold": (10.4, MEASURER["MINIMUM_COVERAGE"]),
        "Thin": (99.0, MEASURER["MINIMUM_COVERAGE"] - 0.01),
        "Failed": "lookup failed: HTTP 502",
    }
    result = MEASURER["filled"](table, measurements)
    assert result == {"AtThreshold": 10, "Complete": 1235, "Measured": 500, "Zeta": 9}
    assert list(result) == sorted(result)
    assert table == {"Measured": 500, "Zeta": 9}
    errors = capsys.readouterr().err
    assert "left out Thin: runs cover 79% of its sources" in errors
    assert "left out Failed: lookup failed: HTTP 502" in errors


def write_pool(root: Path, table: dict[str, int]) -> Path:
    """Create a committed two-project pool and its cost table."""
    run_git(root, "init", "--quiet")
    commit_file(root, "LeanPool/Old/A.lean", "Add Old (#1)")
    commit_file(root, "LeanPool/New/A.lean", "Add New (#2)")
    path = root / "build-costs.json"
    document = {"description": "old text", "source": "run", "seconds": table}
    path.write_text(json.dumps(document, indent=1) + "\n")
    return path


def test_fill_missing_rewrites_the_table_with_the_new_unit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Only the unit without a cost is looked up, and the source is kept."""
    path = write_pool(tmp_path, {"Old": 77})
    asked: list[str] = []

    def measure(root: Path, unit: str, modules: dict[str, int], repository: str):
        asked.append(unit)
        assert modules == {"LeanPool.New.A": 2} and repository == "Owner/name"
        return (41.6, 1.0)

    fill = MEASURER["fill_missing"]
    monkeypatch.setitem(fill.__globals__, "measure_unit", measure)
    fill(tmp_path, path, "Owner/name", 2)
    assert asked == ["New"]
    document = json.loads(path.read_text())
    assert document["seconds"] == {"New": 42, "Old": 77}
    assert document["source"] == "run"
    assert document["description"] == MEASURER["DESCRIPTION"]
    assert path.read_text() == json.dumps(document, indent=1) + "\n"
    assert not path.with_name("build-costs.json.new").exists()


def test_fill_missing_leaves_the_file_alone_when_nothing_is_added(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A failed lookup must not rewrite or reformat the committed table."""
    path = write_pool(tmp_path, {"Old": 77})
    before = path.read_text()
    fill = MEASURER["fill_missing"]
    monkeypatch.setitem(fill.__globals__, "measure_unit", lambda *_: "lookup failed")
    fill(tmp_path, path, "Owner/name", 1)
    assert path.read_text() == before


def test_fill_missing_refuses_a_shallow_checkout(tmp_path: Path) -> None:
    """In a shallow clone the oldest commit would claim every project."""
    origin = tmp_path / "origin"
    origin.mkdir()
    path = write_pool(origin, {"Old": 77})
    run_git(origin, "add", path.name)
    run_git(origin, "commit", "--quiet", "--message", "Add the table")
    shallow = tmp_path / "shallow"
    subprocess.run(
        ["git", "clone", "--quiet", "--depth=1", origin.as_uri(), str(shallow)],
        check=True,
    )
    with pytest.raises(SystemExit, match="full history"):
        MEASURER["fill_missing"](shallow, shallow / path.name, "Owner/name", 1)


def test_measure_unit_reports_a_failed_lookup_instead_of_raising(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """One project's GitHub failure must not stop the others."""
    measure = MEASURER["measure_unit"]

    def failing(arguments: list[str]) -> str:
        raise subprocess.CalledProcessError(1, ["gh", *arguments])

    monkeypatch.setitem(measure.__globals__, "unit_history", lambda *_: ([5], set()))
    monkeypatch.setitem(measure.__globals__, "gh", failing)
    result = measure(tmp_path, "Sample", PROJECT, "Owner/name")
    assert isinstance(result, str) and result.startswith("lookup failed")
    monkeypatch.setitem(measure.__globals__, "unit_history", lambda *_: ([], set()))
    assert "no pull request" in measure(tmp_path, "Sample", PROJECT, "Owner/name")


def test_measure_unit_reads_the_newest_pull_request_first(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A later pull request's build of a module replaces the import's."""
    measure = MEASURER["measure_unit"]
    logs = {
        12: [[built("LeanPool.Sample.Core", "50s"), built("LeanPool.Sample", "2s")]],
        20: [[built("LeanPool.Sample.Main", "7s")], [built("LeanPool.Sample", "9s")]],
    }
    asked: list[int] = []

    def pull_request_logs(number: int, repository: str):
        asked.append(number)
        yield from logs[number]

    history = ([12, 20], {"LeanPool.Sample.Challenge"})
    monkeypatch.setitem(measure.__globals__, "unit_history", lambda *_: history)
    monkeypatch.setitem(measure.__globals__, "pull_request_logs", pull_request_logs)
    modules = {**PROJECT, "LeanPool.Sample.Challenge": 4000}
    assert measure(tmp_path, "Sample", modules, "Owner/name") == (66.0, 0.2)
    assert asked == [20, 12]


PULL = {
    "number": 5,
    "created_at": "2026-12-01T00:00:00Z",
    "merged_at": "2026-12-02T00:00:00Z",
    "updated_at": "2026-12-09T00:00:00Z",
    "head": {"ref": "author/sample", "repo": {"full_name": "author/lean-pool"}},
}


def listed_run(identifier: int, number: int, **changes: object) -> dict:
    """Return one run as `pull_request_logs` asks GitHub for it."""
    run = {
        "id": identifier,
        "run_number": number,
        "repository": "author/lean-pool",
        "pulls": [],
    }
    return {**run, **changes}


def test_a_rerun_of_an_old_revision_does_not_pass_for_the_newest_run() -> None:
    """Runs go by run number: a retry restarts an old run with old sources."""
    runs = [listed_run(30, 7), listed_run(10, 5), listed_run(20, 6)]
    assert MEASURER["own_runs"](PULL, runs) == [30, 20, 10]


def test_runs_of_another_fork_or_pull_request_are_not_read() -> None:
    """A branch of the same name elsewhere can build the same project."""
    runs = [
        listed_run(1, 1),
        listed_run(2, 2, repository="other/lean-pool"),
        listed_run(3, 3, repository=None),
        listed_run(4, 4, pulls=[5]),
        listed_run(5, 5, pulls=[6]),
        listed_run(6, 6, pulls=[6, 5]),
    ]
    assert MEASURER["own_runs"](PULL, runs) == [6, 4, 1]
    # A deleted fork leaves nothing to match its runs by.
    gone = {**PULL, "head": {"ref": "author/sample", "repo": None}}
    assert MEASURER["own_runs"](gone, runs) == []


def fake_github(runs: list[dict], failing_job: str | None = None):
    """Return a stand-in for `gh` and the list of its calls."""
    calls: list[list[str]] = []

    def fake(arguments: list[str]) -> str:
        calls.append(arguments)
        target = arguments[1] if arguments[1].startswith("repos/") else arguments[2]
        if target.endswith("/pulls/5"):
            return json.dumps(PULL)
        if target.endswith("/runs"):
            return json.dumps(runs)
        if "/runs/" in target:
            run = target.split("/runs/")[1].split("/")[0]
            return f"{run}1\n{run}2\n"
        if failing_job is not None and f"/jobs/{failing_job}/" in target:
            raise subprocess.CalledProcessError(
                1, ["gh", *arguments], stderr="HTTP 502"
            )
        return f"log of {target}"

    return fake, calls


def test_pull_request_logs_reads_its_own_runs_in_the_open_window(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Runs come from the head branch while the pull request was open."""
    runs = [listed_run(11, 1), listed_run(13, 3), listed_run(12, 2)]
    fake, calls = fake_github(runs)
    logs = MEASURER["pull_request_logs"]
    monkeypatch.setitem(logs.__globals__, "gh", fake)
    texts = list(logs(5, "Owner/name", maximum_runs=2))
    assert texts == [
        [
            f"log of repos/Owner/name/actions/jobs/{run}1/logs",
            f"log of repos/Owner/name/actions/jobs/{run}2/logs",
        ]
        for run in (13, 12)
    ]
    listing = next(
        call for call in calls if call[-1].startswith("--jq=[.workflow_runs")
    )
    assert "--raw-field=branch=author/sample" in listing
    assert "--raw-field=created=2026-12-01T00:00:00Z..2026-12-02T00:00:00Z" in listing
    assert "--raw-field=event=pull_request" in listing
    for field in (
        "run_number",
        ".head_repository.full_name",
        ".pull_requests[].number",
    ):
        assert field in listing[-1]
    assert not any("/runs/11/" in " ".join(call) for call in calls)
    jobs = next(call for call in calls if "/runs/13/jobs" in " ".join(call))
    assert 'startswith("Build")' in jobs[-1] and '!= "skipped"' in jobs[-1]


def test_a_log_that_cannot_be_read_fails_the_lookup_instead_of_dating_it_back(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """Without the newest log, an older run's timing would be saved as current."""
    fake, _ = fake_github([listed_run(13, 3), listed_run(12, 2)], failing_job="131")
    measure = MEASURER["measure_unit"]
    logs = MEASURER["pull_request_logs"]
    monkeypatch.setitem(logs.__globals__, "gh", fake)
    monkeypatch.setitem(measure.__globals__, "unit_history", lambda *_: ([5], set()))
    result = measure(tmp_path, "Sample", PROJECT, "Owner/name")
    assert isinstance(result, str) and result.startswith("lookup failed")
    assert MEASURER["filled"]({"Old": 1}, {"Sample": result}) == {"Old": 1}
    assert "left out Sample: lookup failed" in capsys.readouterr().err


def test_gh_reports_a_missing_resource_without_waiting(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """An expired log is not retried; a server error still is."""
    gh = MEASURER["gh"]
    attempts: list[str] = []
    waits: list[float] = []

    def failing(command: list[str], **_: object) -> str:
        attempts.append(command[-1])
        status = "404" if command[-1] == "missing" else "502"
        raise subprocess.CalledProcessError(1, command, stderr=f"gh: HTTP {status}\n")

    monkeypatch.setattr(subprocess, "check_output", failing)
    monkeypatch.setattr(gh.__globals__["time"], "sleep", waits.append)
    with pytest.raises(subprocess.CalledProcessError):
        gh(["api", "missing"])
    assert attempts == ["missing"] and waits == []
    with pytest.raises(subprocess.CalledProcessError):
        gh(["api", "flaky"])
    assert attempts == ["missing", "flaky", "flaky", "flaky"] and waits == [10, 20]
    assert capsys.readouterr().err == "gh: HTTP 404\ngh: HTTP 502\n"


def test_gh_asks_nothing_more_once_the_rate_limit_is_reached(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Other users of the token wait for the limit; later lookups must not add to it."""
    gh = MEASURER["gh"]
    asked: list[str] = []

    def limited(command: list[str], **_: object) -> str:
        asked.append(command[-1])
        raise subprocess.CalledProcessError(
            1, command, stderr="gh: API rate limit exceeded for user ID 1\n"
        )

    monkeypatch.setattr(subprocess, "check_output", limited)
    monkeypatch.setattr(
        gh.__globals__["time"], "sleep", lambda _: pytest.fail("waited")
    )
    reached = gh.__globals__["RATE_LIMITED"]
    try:
        for name in ("first", "second", "third"):
            with pytest.raises(subprocess.CalledProcessError):
                gh(["api", name])
        assert asked == ["first"] and reached.is_set()
    finally:
        reached.clear()
