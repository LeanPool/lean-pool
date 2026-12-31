"""A build shard stops at a time budget instead of losing its work at the job limit.

A job ends after six hours and keeps nothing it has not uploaded. These tests
cover the three parts that keep a cold whole-pool build inside that limit:
the planner sizes shards by predicted cost, ``build_time_limits watch`` stops
a build at a deadline with its own status, and the shard job then uploads
what it compiled while ``finalize`` remains the only place that may pass the
build as a whole.
"""

from __future__ import annotations

import math
import os
import runpy
import subprocess
import sys
import time
from pathlib import Path
from unittest import mock

import pytest
import yaml

from lean_pool import build_time_limits as limits

ROOT = Path(__file__).resolve().parents[2]
PLANNER = runpy.run_path(str(ROOT / "scripts/ci/plan-build-shards.py"))
WORKFLOW = yaml.safe_load((ROOT / ".github/workflows/lean_action_ci.yml").read_text())
JOB_LIMIT_MINUTES = 360
MODULE = "LeanPool.Sample.Slow"
SOURCE = "LeanPool/Sample/Slow.lean"


def step(job: str, name: str) -> dict:
    """Return the named step of a workflow job."""
    (found,) = [s for s in WORKFLOW["jobs"][job]["steps"] if s.get("name") == name]
    return found


def step_index(job: str, name: str) -> int:
    """Return the position of the named step in a workflow job."""
    names = [s.get("name") for s in WORKFLOW["jobs"][job]["steps"]]
    return names.index(name)


def fake_lean(directory: Path, seconds: int) -> list[str]:
    """Return a build command whose only process is a `lean` that sleeps.

    Not a symlink to `sleep`: a multicall coreutils binary invoked as `lean`
    exits at once instead of sleeping.
    """
    lean = directory / "lean"
    lean.symlink_to(sys.executable)
    script = directory / "work.py"
    script.write_text(f"import time\ntime.sleep({seconds})\n")
    return ["/bin/sh", "-c", f"'{lean}' '{script}'"]


def git(root: Path, *arguments: str) -> str:
    """Run git in a test repository with a fixed identity."""
    identity = ["-c", "user.name=Test", "-c", "user.email=test@example.org"]
    return subprocess.run(
        ["git", "-C", str(root), *identity, *arguments],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()


def repository(tmp_path: Path) -> tuple[Path, str]:
    """Create a repository whose head adds two pool files; return it and the base."""
    root = tmp_path / "repository"
    root.mkdir()
    git(root, "init", "--quiet")
    (root / "README.md").write_text("base\n")
    git(root, "add", ".")
    git(root, "commit", "--quiet", "--message", "base")
    base = git(root, "rev-parse", "HEAD")
    for name in (SOURCE, "LeanPool/Sample/Later.lean"):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("-- added\n")
    git(root, "add", ".")
    git(root, "commit", "--quiet", "--message", "add files")
    return root, base


def compiled(root: Path, module: str) -> None:
    """Write the output a finished compiler leaves for `module`."""
    output = root / ".lake/build/lib/lean" / Path(*module.split("."))
    output.parent.mkdir(parents=True, exist_ok=True)
    output.with_suffix(".olean").write_text("compiled\n")


def test_watch_stops_a_running_build_at_its_deadline(tmp_path: Path, capfd) -> None:
    """The build ends with its own status, and no process of it is left."""
    started = time.monotonic()
    status = limits.watch(
        fake_lean(tmp_path, 120),
        limit=3600,
        poll=0.2,
        grace=0.5,
        deadline=time.time() + 1,
    )
    assert status == limits.DEADLINE_STATUS == 75
    assert 1 <= time.monotonic() - started < 30
    assert "reached its time budget" in capfd.readouterr().out
    survivors = subprocess.run(
        ["pgrep", "--full", str(tmp_path / "work.py")], capture_output=True, text=True
    )
    assert survivors.stdout == ""


def test_a_build_that_ends_before_its_deadline_keeps_its_status(
    tmp_path: Path,
) -> None:
    """A deadline that is not reached changes nothing and leaves no file."""
    later = time.time() + 3600
    marker = tmp_path / "stopped"
    failing = [sys.executable, "-c", "raise SystemExit(3)"]
    assert limits.watch(failing, limit=60, deadline=later, deadline_file=marker) == 3
    passing = [sys.executable, "-c", "pass"]
    assert limits.watch(passing, limit=60, deadline=later, deadline_file=marker) == 0
    assert not marker.exists()


def test_only_the_watchdog_can_say_that_the_deadline_stopped_the_build(
    tmp_path: Path,
) -> None:
    """A build that exits 75 by itself failed; the file tells the two apart."""
    marker = tmp_path / "stopped"
    own = [sys.executable, "-c", f"raise SystemExit({limits.DEADLINE_STATUS})"]
    later = time.time() + 3600
    assert limits.watch(own, limit=60, deadline=later, deadline_file=marker) == 75
    assert not marker.exists()
    status = limits.watch(
        fake_lean(tmp_path, 120),
        limit=3600,
        poll=0.2,
        grace=0.5,
        deadline=time.time() + 1,
        deadline_file=marker,
    )
    assert status == 75 and marker.exists()


def test_failed_targets_are_read_from_lakes_own_lines() -> None:
    """Lake marks a failed target and goes on; the mark is all a stopped build has."""
    log = "\n".join(
        [
            "✔ [1/5] Built LeanPool.Sample.Fine (1.0s)",
            "✖ [2/5] Building LeanPool.Sample.Broken (25s)",
            "error: LeanPool/Sample/Broken.lean:59:22: boom",
            "2026-12-29T06:18:45.3Z ✖ [5007/5155] Building LeanPool.Other.Bad (2s)",
            "info: a message that mentions ✖ [1/2] Building Nothing",
            "⚠ [3/5] Replayed LeanPool.Sample.Warned",
        ]
    )
    assert limits.failed_targets(log) == [
        "LeanPool.Sample.Broken",
        "LeanPool.Other.Bad",
    ]
    assert limits.failed_targets("✔ [1/1] Built LeanPool.Sample.Fine (1.0s)\n") == []


TRACE = '{"synthetic": false, "outputs": {"o": ["a.olean"]}, "log": [], "depHash": "1"}'
RELIEVED = "LeanPool/Sample/Fast.lean"


def stopped_at_deadline(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, check) -> int:
    """Run a build to its deadline with `check` standing in for the memory watch."""
    monkeypatch.setattr(limits.MemoryWatch, "check", check)
    return limits.watch(
        fake_lean(tmp_path, 120),
        limit=3600,
        poll=0.2,
        grace=0.5,
        memory=limits.MemoryLimits(root=tmp_path),
        deadline=time.time() + 1,
    )


def write_trace(root: Path, content: str, age: float = 0) -> None:
    """Write Lake's trace for the relieved file, optionally dated in the past."""
    path = root / ".lake/build/lib/lean" / Path(RELIEVED).with_suffix(".trace")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content)
    if age:
        past = time.time() - age
        os.utime(path, (past, past))


def test_a_file_over_its_own_memory_limit_fails_past_the_deadline(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capfd
) -> None:
    """A later job might compile the file in less memory: the breach still fails."""

    def check(self: limits.MemoryWatch, owned: dict) -> None:
        self.over_budget = True

    assert stopped_at_deadline(tmp_path, monkeypatch, check) == limits.MEMORY_STATUS
    assert "reached its time budget" in capfd.readouterr().out


@pytest.mark.parametrize(
    "trace",
    [
        None,
        '{"synthetic": false,\n "outputs":',
        '{"outputs": null, "log": [], "depHash": "1"}',
        "stale",
    ],
)
def test_a_compiler_stopped_for_memory_fails_past_the_deadline(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capfd, trace: str | None
) -> None:
    """Without Lake's record that the file was built in this job, it was stopped."""
    if trace == "stale":
        write_trace(tmp_path, TRACE, age=3600)

    def check(self: limits.MemoryWatch, owned: dict) -> None:
        if not self.relief:
            self.relief.append((RELIEVED, "The machine ran out of memory."))
            if trace not in (None, "stale"):
                write_trace(tmp_path, trace)

    assert stopped_at_deadline(tmp_path, monkeypatch, check) == limits.MEMORY_STATUS
    output = capfd.readouterr().out
    assert f"::error file={RELIEVED}::The machine ran out of memory." in output


def test_a_compiler_that_finished_before_its_stop_fails_nothing_at_the_deadline(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capfd
) -> None:
    """The request raced a compiler that had exited: Lake recorded the file as built."""

    def check(self: limits.MemoryWatch, owned: dict) -> None:
        if not self.relief:
            self.relief.append((RELIEVED, "The machine ran out of memory."))
            write_trace(tmp_path, TRACE)

    assert stopped_at_deadline(tmp_path, monkeypatch, check) == limits.DEADLINE_STATUS
    output = capfd.readouterr().out
    assert "reached its time budget" in output
    assert "::error" not in output


def test_one_unbuilt_file_among_relief_requests_still_fails(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capfd
) -> None:
    """Each request is judged by its own file."""

    def check(self: limits.MemoryWatch, owned: dict) -> None:
        if not self.relief:
            self.relief.append((RELIEVED, "First shortage."))
            self.relief.append(("LeanPool/Sample/Slow.lean", "Second shortage."))
            write_trace(tmp_path, TRACE)

    assert stopped_at_deadline(tmp_path, monkeypatch, check) == limits.MEMORY_STATUS
    output = capfd.readouterr().out
    assert "::error file=LeanPool/Sample/Slow.lean::Second shortage." in output
    assert "First shortage." not in output


def test_the_deadline_status_is_no_other_outcome_of_watch() -> None:
    """The workflow tells an unfinished build from a failed one by this number."""
    assert limits.DEADLINE_STATUS not in {0, 1, 124, 125, limits.MEMORY_STATUS}


def test_an_unfinished_shard_judges_what_it_compiled(tmp_path: Path, capsys) -> None:
    """Files not yet compiled are left to a later job; a slow one still fails."""
    root, base = repository(tmp_path)
    compiled(root, MODULE)
    log = tmp_path / "build.log"
    log.write_text(f"✔ [1/2] Built {MODULE} (300s)\n")
    modules = [MODULE, "LeanPool.Sample.Later"]
    assert limits.check(log, base, root, 600, modules=modules) == 1
    capsys.readouterr()
    assert limits.check(log, base, root, 600, modules=modules, unfinished=True) == 0
    output = capsys.readouterr().out
    assert "1 added or modified files were not compiled" in output
    assert "No successful build timing" not in output
    assert limits.recorded_seconds(root, SOURCE, added=True) == 300.0
    log.write_text(f"✔ [1/2] Built {MODULE} (865s)\n")
    assert limits.check(log, base, root, 600, modules=modules, unfinished=True) == 1
    assert "took 865 s to build" in capsys.readouterr().out


def test_only_a_scoped_check_may_be_unfinished(tmp_path: Path) -> None:
    """The check of the whole pool is the last one: it can leave nothing for later."""
    root, base = repository(tmp_path)
    log = tmp_path / "build.log"
    log.write_text("")
    common = ["check", "--log", str(log), "--base", base, "--root", str(root)]
    with pytest.raises(SystemExit):
        limits.main([*common, "--unfinished"])
    assert limits.main([*common, "--modules", MODULE, "--unfinished"]) == 0
    assert limits.main([*common, "--modules", MODULE]) == 1


def test_only_finished_modules_are_shipped_from_an_unfinished_build(
    tmp_path: Path,
) -> None:
    """A module without a complete new trace is what a stopped build left behind."""
    library, intermediate = limits.MODULE_OUTPUT_ROOTS
    done = [
        f"{library}/Sample/Done.olean",
        f"{library}/Sample/Done.olean.private",
        f"{library}/Sample/Done.olean.hash",
        f"{library}/Sample/Done.timing.json",
        f"{library}/Sample/Done.trace",
        f"{intermediate}/Sample/Done.c",
        f"{intermediate}/Sample/Done.setup.json",
        f"{library}/Sample.olean",
        f"{library}/Sample.trace",
    ]
    stopped = [
        f"{library}/Sample/Stopped.olean",
        f"{library}/Sample/Stopped.ilean",
        f"{intermediate}/Sample/Stopped.c",
        f"{intermediate}/Sample/Stopped.setup.json",
        f"{library}/Other/Done.olean",
        f"{library}/Sample/CutOff.olean",
        f"{library}/Sample/CutOff.trace",
        f"{intermediate}/Sample/CutOff.c",
        f"{library}/Sample/Emptied.olean",
        f"{library}/Sample/Emptied.trace",
        f"{library}/Sample/Vanished.olean",
        f"{library}/Sample/Vanished.trace",
    ]
    elsewhere = [
        ".lake/build/lib/liblean_x2dpool_LeanPoolLinters.so",
        ".lake/build/lib/lean/LeanPoolLinters.olean",
        ".lake/build/lib/lean/LeanPool.olean",
    ]
    traces = {
        f"{library}/Sample/Done.trace": TRACE,
        f"{library}/Sample.trace": TRACE,
        # Lake writes the trace in place: a stop during the write cuts it off.
        f"{library}/Sample/CutOff.trace": '{"synthetic": false,\n "outputs":',
        f"{library}/Sample/Emptied.trace": "",
    }
    for name, content in traces.items():
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
    names = [*stopped, *done, *elsewhere]
    assert limits.complete_outputs(names, tmp_path) == [*done, *elsewhere]
    assert limits.complete_outputs([], tmp_path) == []


def test_the_command_line_reads_traces_in_the_checkout(tmp_path: Path) -> None:
    """The workflow pipes `find`'s list through it from the repository root."""
    library = limits.MODULE_OUTPUT_ROOTS[0]
    (tmp_path / library / "Sample").mkdir(parents=True)
    (tmp_path / library / "Sample/Done.trace").write_text(TRACE)
    (tmp_path / library / "Sample/CutOff.trace").write_text('{"outputs":')
    names = [
        f"{library}/Sample/Done.olean",
        f"{library}/Sample/Done.trace",
        f"{library}/Sample/CutOff.olean",
        f"{library}/Sample/CutOff.trace",
    ]
    result = subprocess.run(
        [sys.executable, "-m", "lean_pool.build_time_limits", "complete-outputs"],
        input="\n".join(names) + "\n",
        cwd=tmp_path,
        env={**os.environ, "PYTHONPATH": str(ROOT / "python")},
        capture_output=True,
        text=True,
        check=True,
    )
    assert result.stdout.splitlines() == names[:2]
    assert "left out 2 files" in result.stderr


def test_packaging_filters_only_an_unfinished_build() -> None:
    """A build that finished ships exactly what it always did."""
    package = step("shard", "Package new build outputs")
    assert package["env"]["UNFINISHED"] == "${{ steps.shard-build.outputs.unfinished }}"
    script = package["run"]
    condition = script.index('if [ "$UNFINISHED" = true ]; then')
    assert script.index("find .lake/build -type f -newer") < condition
    assert condition < script.index("build_time_limits complete-outputs")
    assert script.index("build_time_limits complete-outputs") < script.index("tar -czf")


def test_only_the_shard_job_has_a_deadline() -> None:
    """Every other job builds to the end, and its check leaves nothing out."""
    for name, job in WORKFLOW["jobs"].items():
        scripts = "\n".join(s.get("run", "") for s in job["steps"])
        if name == "shard":
            assert scripts.count('--deadline "$deadline"') == 1
            assert scripts.count('--deadline-file "$stopped"') == 1
            assert scripts.count("${unfinished:+--unfinished}") == 1
            # Status 75 alone is not the deadline, and a build that had
            # already failed is not unfinished.
            accepted = scripts.index(
                'if [ "$status" -eq 75 ] && [ -e "$stopped" ]; then'
            )
            failed = scripts.index(
                "build_time_limits failed-targets --log shard-build.log"
            )
            assert accepted < failed < scripts.index('echo "unfinished=true"')
        else:
            assert "--deadline" not in scripts, name
            assert "--unfinished" not in scripts, name
            assert "failed-targets" not in scripts, name
    finalize = "\n".join(
        s.get("run", "") for s in WORKFLOW["jobs"]["finalize"]["steps"]
    )
    assert "lake build LeanPool 2>&1 | tee lean-build.log" in finalize
    assert '--log lean-build.log --base "$time_base"\n' in finalize
    assert "--modules" not in finalize


def test_the_gate_still_needs_every_shard_and_the_assembly() -> None:
    """An unfinished shard succeeds; the run passes only if `finalize` does."""
    script = step("gate", "Check outcome")["run"]
    assert '[ "$SHARD_RESULT" = "success" ]' in script
    assert '[ "$FINALIZE_RESULT" = "success" ]' in script
    assert WORKFLOW["jobs"]["finalize"]["needs"] == ["plan", "shard"]


def test_the_shard_budget_leaves_time_to_upload() -> None:
    """Deadlines are counted from the job's start and end before the job does."""
    job = WORKFLOW["jobs"]["shard"]
    build = int(job["env"]["SHARD_BUILD_MINUTES"])
    validation = int(job["env"]["SHARD_VALIDATION_MINUTES"])
    assert build + 30 <= validation <= JOB_LIMIT_MINUTES - 15
    assert "timeout-minutes" not in job
    first = job["steps"][0]
    assert first["run"] == 'echo "SHARD_STARTED=$(date +%s)" >> "$GITHUB_ENV"'
    script = step("shard", "Build this shard's projects")["run"]
    assert "deadline=$((SHARD_STARTED + SHARD_BUILD_MINUTES * 60))" in script


def test_an_unfinished_shard_still_uploads_and_skips_validation() -> None:
    """What was compiled must reach `finalize`; validation there covers the rest."""
    build = step_index("shard", "Build this shard's projects")
    for name in (
        "Slim Lake setup files",
        "Package new build outputs",
        "Upload build outputs",
    ):
        assert step_index("shard", name) > build
        assert "if" not in step("shard", name), name
        assert "continue-on-error" not in step("shard", name), name
    validation = step("shard", "Lint and audit this shard's projects")
    # A shard that has only parts of projects has nothing to validate either.
    assert validation["if"] == (
        "steps.shard-build.outputs.unfinished != 'true' && matrix.projects != ''"
    )
    assert validation["continue-on-error"] is True
    assert "SHARD_STARTED + SHARD_VALIDATION_MINUTES * 60" in validation["run"]
    bounded = 'timeout --kill-after=60 "$remaining" uv run python -m lean_pool.'
    assert bounded + "shard_validation --repo .. --units $PROJECTS" in validation["run"]
    assert step_index("shard", "Upload build outputs") < step_index(
        "shard", "Lint and audit this shard's projects"
    )


def run_build_step(
    tmp_path: Path, lake: str, seconds_left: int
) -> tuple[int, str, str]:
    """Run the shard's build step with a stand-in for Lake.

    Returns:
        The step's exit status, its `GITHUB_OUTPUT`, and the build log.
    """
    work = tmp_path / "checkout"
    (work / "LeanPool/Sample").mkdir(parents=True)
    (work / SOURCE).write_text("-- source\n")
    git(work, "init", "--quiet")
    git(work, "add", ".")
    git(work, "commit", "--quiet", "--message", "sources")
    (work / "python").symlink_to(ROOT / "python")
    home = tmp_path / "home"
    (home / ".elan/bin").mkdir(parents=True)
    stub = home / ".elan/bin/lake"
    stub.write_text("#!/bin/bash\n" + lake)
    stub.chmod(0o755)
    output = tmp_path / "output"
    output.touch()
    (tmp_path / "shard-modules").mkdir()
    (tmp_path / "shard-modules/07.txt").write_text(f"{MODULE}\n")
    budget = int(WORKFLOW["jobs"]["shard"]["env"]["SHARD_BUILD_MINUTES"])
    environment = {
        **os.environ,
        "HOME": str(home),
        "RUNNER_TEMP": str(tmp_path),
        "GITHUB_OUTPUT": str(output),
        "SHARD": "07",
        "PROJECTS": "Sample",
        "PARTS": "",
        "BUILD_TIME_BASE": "",
        "SHARD_BUILD_MINUTES": str(budget),
        "SHARD_STARTED": str(int(time.time()) - budget * 60 + seconds_left),
    }
    script = step("shard", "Build this shard's projects")["run"]
    result = subprocess.run(
        ["bash", "-e", "-o", "pipefail", "-c", script],
        cwd=work,
        env=environment,
        capture_output=True,
        text=True,
        timeout=120,
    )
    return result.returncode, output.read_text(), (work / "shard-build.log").read_text()


SLOW_LAKE = f"""
[ "$2" = "LeanPoolLinters:shared" ] && exit 0
echo "✔ [1/2] Built {MODULE} (1.0s)"
sleep 300
"""


def test_the_build_step_reports_a_build_stopped_at_the_deadline(tmp_path: Path) -> None:
    """The step succeeds, says so in its output, and keeps the log."""
    status, output, log = run_build_step(tmp_path, SLOW_LAKE, seconds_left=3)
    assert status == 0
    assert output == "unfinished=true\n"
    assert f"Built {MODULE} (1.0s)" in log
    assert "reached its time budget" in log


def test_the_build_step_passes_a_build_that_finishes(tmp_path: Path) -> None:
    """Inside the budget nothing is reported and nothing is stopped."""
    lake = f'echo "✔ [1/1] Built {MODULE} (1.0s)"\n'
    status, output, log = run_build_step(tmp_path, lake, seconds_left=3600)
    assert (status, output) == (0, "")
    assert "reached its time budget" not in log


def test_the_build_step_builds_the_modules_in_its_list(tmp_path: Path) -> None:
    """The list decides, not the projects: a part is not a whole project."""
    lake = 'echo "arguments: $*"\n'
    status, _, log = run_build_step(tmp_path, lake, seconds_left=3600)
    assert status == 0
    assert log.splitlines()[-1] == f"arguments: build {MODULE}"


def test_the_build_step_fails_a_build_that_fails(tmp_path: Path) -> None:
    """Only the deadline's own status is forgiven."""
    lake = 'echo "error: build failed"\n[ "$2" = "LeanPoolLinters:shared" ] || exit 1\n'
    status, output, _ = run_build_step(tmp_path, lake, seconds_left=3600)
    assert (status, output) == (1, "")


def test_a_target_that_failed_before_the_deadline_fails_the_shard(
    tmp_path: Path,
) -> None:
    """One target fails while another is still compiling when time runs out."""
    lake = SLOW_LAKE.replace(
        "sleep 300",
        'echo "✖ [2/3] Building LeanPool.Sample.Broken (2s)"\n'
        'echo "error: LeanPool/Sample/Broken.lean:1:0: a transient failure"\n'
        "sleep 300",
    )
    status, output, log = run_build_step(tmp_path, lake, seconds_left=3)
    assert status == 1
    assert output == ""
    assert "reached its time budget" in log
    assert "✖ [2/3] Building LeanPool.Sample.Broken" in log


def test_a_build_that_exits_with_the_deadline_status_itself_fails(
    tmp_path: Path,
) -> None:
    """Status 75 from the build is a failure; only the watchdog's file excuses it."""
    lake = '[ "$2" = "LeanPoolLinters:shared" ] || exit 75\n'
    status, output, _ = run_build_step(tmp_path, lake, seconds_left=3600)
    assert (status, output) == (75, "")


def test_an_unfinished_build_with_a_warning_still_fails(tmp_path: Path) -> None:
    """Running out of time does not excuse what was compiled."""
    lake = SLOW_LAKE.replace(
        "sleep 300", f'echo "warning: {SOURCE}:1:0: unused"\nsleep 300'
    )
    status, output, log = run_build_step(tmp_path, lake, seconds_left=3)
    assert status == 1
    assert output == "unfinished=true\n"
    assert "warning:" in log


def sources_of(tmp_path: Path, files: dict[str, int]) -> dict[str, list[Path]]:
    """Create units with the given numbers of one-byte source files."""
    sources = {}
    for unit, count in files.items():
        directory = tmp_path / unit
        directory.mkdir()
        sources[unit] = [directory / f"{index}.lean" for index in range(count)]
        for path in sources[unit]:
            path.write_text("x")
    return sources


def planned(sources: dict[str, list[Path]], measured: dict[str, float]) -> int:
    """Plan shards for all of `sources` under the given measurements."""
    names = PLANNER["PoolCosts"].__init__.__globals__
    with mock.patch.dict(names, load_measured_costs=lambda: dict(measured)):
        costs = PLANNER["PoolCosts"](sources)
    return PLANNER["planned_shards"](
        sum(len(paths) for paths in sources.values()),
        [costs.of(paths) for paths in sources.values()],
        costs.in_seconds,
    )


def test_cheap_files_are_sharded_by_their_number(tmp_path: Path) -> None:
    """Predicted cost never lowers the number of shards the files ask for."""
    per_shard, most = PLANNER["FILES_PER_SHARD"], PLANNER["MAX_SHARDS"]
    small = sources_of(tmp_path, {"A": 3, "B": 2})
    assert planned(small, {"A": 5.0, "B": 5.0}) == 2
    large = sources_of(
        tmp_path / "A", {f"U{index}": per_shard for index in range(most + 6)}
    )
    assert planned(large, dict.fromkeys(large, 1.0)) == most


def test_expensive_projects_get_more_shards(tmp_path: Path) -> None:
    """One shard per `SHARD_SECONDS` of predicted cost, up to `SHARD_LIMIT`."""
    share, limit = PLANNER["SHARD_SECONDS"], PLANNER["SHARD_LIMIT"]
    sources = sources_of(tmp_path, {f"U{index}": 1 for index in range(60)})
    costs = dict.fromkeys(sources, share / 2)
    assert planned(sources, costs) == 30
    costs["U0"] += 1
    assert planned(sources, costs) == 31
    assert planned(sources, dict.fromkeys(sources, share * 5)) == limit
    assert PLANNER["MAX_SHARDS"] < limit < len(sources)


def test_unmeasured_projects_count_at_the_measured_rate(tmp_path: Path) -> None:
    """An estimate from source size is in seconds once one unit calibrates it."""
    share = PLANNER["SHARD_SECONDS"]
    sizes = {"Measured": 8, "New0": 1, "New1": 2, "New2": 3, "New3": 4}
    sources = sources_of(tmp_path, sizes)
    # Eight bytes took two thirds of a share, so the other ten bytes take
    # five sixths: a share and a half in all, and no project fills a shard.
    measured = {"Measured": share * 2 / 3}
    assert planned(sources, measured) == 2
    assert planned(sources, {"Measured": share * 4 / 3 + 1}) == 1 + 2
    assert planned(sources, {**measured, "Deleted": 9e9}) == 2


def test_an_oversized_project_counts_as_one_shard(tmp_path: Path) -> None:
    """It fills one shard whatever it costs; only the rest is divided."""
    share = PLANNER["SHARD_SECONDS"]
    sources = sources_of(tmp_path, {f"U{index}": 1 for index in range(31)})
    costs = dict.fromkeys(sources, share / 2)
    costs["U0"] = share * 8
    # Fifteen shares of ordinary work and one project of eight shares.
    assert planned(sources, costs) == 1 + 15
    costs["U1"] = share + 1
    assert planned(sources, costs) == 2 + 15


@pytest.mark.parametrize(
    "measured",
    [
        {},
        {"Deleted": 5e9, "Renamed": 7e9},
        {"A": float("nan")},
        {"A": 5e9, "B": -1.0},
        {"Empty": 5e9},
    ],
)
def test_costs_that_are_not_seconds_do_not_size_the_plan(
    tmp_path: Path, measured: dict[str, float]
) -> None:
    """Without calibration the estimates are source bytes: only files count."""
    sizes = {"A": 1, "B": 1, "C": 1, "D": 1, "Empty": 1}
    sources = sources_of(tmp_path, sizes)
    sources["Empty"][0].write_text("")
    for name in ("A", "B", "C", "D"):
        sources[name][0].write_text("x" * 10_000_000)
    assert planned(sources, measured) == 2


def test_a_costly_project_is_alone_and_the_rest_fit_a_job(tmp_path: Path) -> None:
    """With enough shards only a single project can exceed a shard's share."""
    share = PLANNER["SHARD_SECONDS"]
    names = [f"Giant{index}" for index in range(3)] + [
        f"U{index}" for index in range(200)
    ]
    sources = sources_of(tmp_path, dict.fromkeys(names, 1))
    costs = {
        name: share * 1.6 if name.startswith("Giant") else 3600.0 for name in names
    }
    count = planned(sources, costs)
    assert count == 3 + math.ceil(200 * 3600 / share)
    for load, members in PLANNER["assign_shards"](costs, count):
        if any(name.startswith("Giant") for name in members):
            assert len(members) == 1
        else:
            assert load <= share
