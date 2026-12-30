"""Verify minimal files in shards without losing one or reusing a stale result."""

from __future__ import annotations

import gzip
import io
import json
import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest
import yaml
from click.testing import CliRunner

from lean_pool.exposition import (
    generate,
    minimal_compile,
    minimal_files,
    minimal_results,
)
from lean_pool.exposition import minimal_shards as shards
from lean_pool.exposition.minimal_compile import compile_file, describe, judge
from lean_pool.exposition.minimal_files import AssemblyFailure, Target
from lean_pool.exposition.minimal_shards import CoverageError, Plan, PlannedFile
from lean_pool.exposition.verify import cli

REPOSITORY = Path(__file__).resolve().parents[2]
BUILDER = (
    "scripts/exposition/build-minimal.mjs",
    "python/lean_pool/exposition/static/assets/minimal.js",
)
# Stands in for Lean: the declaration's name says what its file does.
COMPILER = """#!{python}
import pathlib, sys, time
path = pathlib.Path(sys.argv[1])
text = path.read_text()
with open({calls!r}, "a") as calls:
    calls.write(path.name + "\\n")
if "slow" in text:
    time.sleep(60)
if "broken" in text:
    print(f"{{path}}:9:0: error: broken")
    raise SystemExit(1)
if "sorry" in text:
    print(f"{{path}}:9:8: warning: declaration uses `sorry`")
"""


@pytest.fixture
def workspace(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """Create a repository and its site, and work in it as the workflow does."""
    for name in BUILDER:
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(REPOSITORY / name, tmp_path / name)
    for name in minimal_results.ENVIRONMENT_INPUTS:
        shutil.copy(REPOSITORY / name, tmp_path / name)
    (tmp_path / "LeanPool/projects").mkdir(parents=True)
    _add_project(tmp_path, "Alpha", ["Alpha.first", "Alpha.broken", "Alpha.absent"])
    _add_project(tmp_path, "Beta", ["Beta.second"])
    lean = tmp_path / "lean"
    lean.write_text(
        COMPILER.format(python=sys.executable, calls=str(tmp_path / "calls"))
    )
    lean.chmod(0o755)
    (tmp_path / "python").mkdir(exist_ok=True)
    monkeypatch.chdir(tmp_path / "python")
    return tmp_path


def _add_project(
    root: Path, project: str, names: list[str], module: str = "Mathlib"
) -> None:
    """Register a project and publish the site data of all but absent targets."""
    built = [name for name in names if not name.endswith("absent")]
    source, commands = f"import {module}\n\n", []
    for index, name in enumerate(built):
        start = len(source)
        statement = f"theorem {name} : True"
        source += f"{statement} := trivial\n"
        proof = start + len(statement)
        edits = [[proof, len(source) - 1, " := sorry"]]
        commands.append(
            {"t": "d", "s": start, "e": len(source) - 1, "d": [index], "ed": edits}
        )
        source += "\n"
    (root / f"LeanPool/{project}.lean").write_text(source)
    data = {
        "project": project,
        "commit": "a" * 40,
        "modules": [f"LeanPool.{project}"],
        "moduleData": [{"imports": [module], "uses": [], "commands": commands}],
        "decls": [
            {"name": name, "kind": "theorem", "module": 0, "deps": []} for name in built
        ],
    }
    generate._write_json(root / f"site/data/projects/{project}.json.gz", data)
    slug = project.lower()
    card = {"slug": slug, "entry_module": f"LeanPool.{project}"}
    card["main_declarations"] = names
    (root / f"LeanPool/projects/{slug}.yaml").write_text(json.dumps(card))


def _invoke(*arguments: str) -> tuple[int, str]:
    """Run one step of the workflow from ``python/``."""
    result = CliRunner().invoke(cli, arguments)
    if result.exception and not isinstance(result.exception, SystemExit):
        raise result.exception
    return result.exit_code, result.output


def _prepare(*options: str) -> Plan:
    """Assemble the site's files and read the plan back."""
    code, output = _invoke(
        *("prepare", "--site", "../site", "--repo-root", "..", "--out", "../work"),
        *("--results", "../results/passes.json", *options),
    )
    assert code == 0, output
    return Plan.from_json(Path("../work/plan.json").read_text())


def _compile(plan: Plan) -> None:
    """Run every shard as its own job would."""
    shutil.rmtree("../reports", ignore_errors=True)
    for shard in plan.shards:
        code, output = _invoke(
            *("compile", "--plan", "../work/plan.json", "--shard", shard),
            *("--out", f"../reports/{shard}.json", "--lean", "../lean"),
        )
        assert code == 0, output


def _merge(baseline: int = 1) -> tuple[int, str]:
    """Join the reports as the required check does."""
    return _invoke(
        *("merge", "--plan", "../work/plan.json", "--reports", "../reports"),
        *("--repo-root", "..", "--out", "../work", "--baseline", str(baseline)),
        *("--results", "../results/passes.json"),
    )


def _compiled(root: Path) -> list[str]:
    """Name the files that reached the compiler since the last call."""
    calls = root / "calls"
    names = calls.read_text().splitlines() if calls.exists() else []
    calls.unlink(missing_ok=True)
    return sorted(name for name in names if name != "_preflight.lean")


needs_node = pytest.mark.skipif(
    shutil.which("node") is None, reason="the minimal-file builder needs Node"
)


@needs_node
def test_shards_together_report_what_one_job_did(workspace: Path) -> None:
    """The joined report has the totals, order and messages of a single run."""
    plan = _prepare()
    assert [file.stage for file in plan.files] == ["", "", "resolve", ""]
    _compile(plan)
    assert len(_compiled(workspace)) == 3
    code, output = _merge()
    assert code == 0, output
    assert json.loads(Path("../work/report.json").read_text()) == {
        "total": 4,
        "passed": 2,
        "failures": [
            {
                "project": "Alpha",
                "name": "Alpha.absent",
                "stage": "resolve",
                "detail": "declaration not found in Alpha: Alpha.absent",
            },
            {
                "project": "Alpha",
                "name": "Alpha.broken",
                "stage": "compile",
                "detail": "../work/001-Alpha-Alpha_broken.lean:9:0: error: broken",
            },
        ],
    }


@needs_node
def test_baseline_decides_a_run_with_failures(workspace: Path) -> None:
    """A run fails below the baseline, and without one unless every file passes."""
    _compile(_prepare())
    assert _merge(baseline=2)[0] == 0
    code, output = _merge(baseline=3)
    assert code == 1
    assert "REGRESSION: 2 passing is below the 3 baseline" in output
    assert _merge(baseline=0)[0] == 1


@needs_node
def test_identical_files_are_not_compiled_again(workspace: Path) -> None:
    """A run on another commit reuses every result and still reports them all."""
    _compile(_prepare())
    assert _merge()[0] == 0
    first = json.loads(Path("../work/report.json").read_text())
    _compiled(workspace)
    # The merge queue tests another commit, and a new project moves every index.
    for path in (workspace / "site/data/projects").iterdir():
        data = json.loads(gzip.decompress(path.read_bytes()))
        generate._write_json(path, data | {"commit": "b" * 40})
    _add_project(workspace, "Aardvark", ["Aardvark.new"])
    plan = _prepare()
    assert [file.name for file in plan.files if file.shard] == ["Aardvark.new"]
    _compile(plan)
    assert _compiled(workspace) == ["000-Aardvark-Aardvark_new.lean"]
    assert _merge()[0] == 0
    second = json.loads(Path("../work/report.json").read_text())
    assert (second["total"], second["passed"]) == (5, 3)
    assert [failure["name"] for failure in second["failures"]] == [
        failure["name"] for failure in first["failures"]
    ]
    assert second["failures"][1]["detail"].startswith("../work/002-Alpha-Alpha_broken")


@needs_node
def test_a_fully_known_plan_starts_no_shard(workspace: Path) -> None:
    """Nothing to compile leaves a matrix that Actions accepts and no reports."""
    _compile(_prepare())
    _merge()
    outputs = workspace / "outputs"
    plan = _prepare("--step-outputs", str(outputs))
    assert plan.shards == []
    values = dict(line.split("=", 1) for line in outputs.read_text().splitlines())
    assert values["shards"] == "0"
    assert json.loads(values["matrix"])["include"], "an empty matrix is an error"
    # Only what the shards read is left to upload.
    assert [path.name for path in Path("../work").glob("*.lean")] == []
    shutil.rmtree("../reports")
    assert _merge()[0] == 0


@needs_node
def test_a_fresh_run_compiles_what_it_could_reuse(workspace: Path) -> None:
    """The weekly run reproduces every result instead of trusting saved ones."""
    _compile(_prepare())
    _merge()
    assert len([file for file in _prepare("--fresh").files if file.shard]) == 3


@needs_node
@pytest.mark.parametrize(
    "changed", ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]
)
def test_a_changed_environment_reuses_nothing(workspace: Path, changed: str) -> None:
    """A result holds only for the toolchain and dependencies it came from."""
    _compile(_prepare())
    _merge()
    path = workspace / changed
    path.write_text(path.read_text() + "\n")
    assert len([file for file in _prepare().files if file.shard]) == 3


@needs_node
def test_a_changed_declaration_is_compiled_again(workspace: Path) -> None:
    """Editing one project leaves the results of the others in use."""
    _compile(_prepare())
    _merge()
    source = workspace / "LeanPool/Beta.lean"
    source.write_text(source.read_text().replace("True", "1=1 "))
    plan = _prepare()
    assert [file.name for file in plan.files if file.shard] == ["Beta.second"]


@needs_node
def test_a_changed_compile_rule_reuses_nothing(
    workspace: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The code that compiles and judges a file is part of its result's key."""
    _compile(_prepare())
    _merge()
    edited = workspace / "minimal_compile.py"
    source = Path(minimal_compile.__file__).read_text()
    edited.write_text(source.replace("DETAIL_LINES = 6", "DETAIL_LINES = 7"))
    monkeypatch.setattr(minimal_compile, "__file__", str(edited))
    assert len([file for file in _prepare().files if file.shard]) == 3


@needs_node
def test_results_that_depend_on_pool_code_are_never_saved(workspace: Path) -> None:
    """The pool's own modules can change without changing the file's text."""
    _add_project(workspace, "Gamma", ["Gamma.linted"], "LeanPoolLinters.Challenge")
    for _ in range(2):
        plan = _prepare()
        assert "Gamma.linted" in [file.name for file in plan.files if file.shard]
        _compile(plan)
        assert _merge()[0] == 0
    saved = json.loads(Path("../results/passes.json").read_text())["receipts"]
    assert sorted(result["name"] for result in saved.values()) == [
        "Alpha.broken",
        "Alpha.first",
        "Beta.second",
    ]


@needs_node
def test_a_timeout_is_reported_but_never_saved(
    workspace: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A slow runner may not decide what later runs believe about a file."""
    monkeypatch.setattr(minimal_compile, "COMPILE_TIMEOUT_SECONDS", 3)
    _add_project(workspace, "Gamma", ["Gamma.slow"])
    _compile(_prepare())
    assert _merge()[0] == 0
    report = json.loads(Path("../work/report.json").read_text())
    assert report["failures"][-1] == {
        "project": "Gamma",
        "name": "Gamma.slow",
        "stage": "timeout",
        "detail": "",
    }
    assert [file.name for file in _prepare().files if file.shard] == ["Gamma.slow"]


@needs_node
def test_a_batch_builds_what_single_runs_build(workspace: Path) -> None:
    """Sharing one parse of the project changes neither files nor failures."""
    names = ["Alpha.first", "Alpha.absent", "Alpha.broken"]
    together = [
        (Target("Alpha", name), workspace / f"batch/{name}.lean") for name in names
    ]
    failures = minimal_files.assemble(workspace, workspace / "site", together, 2)
    assert failures == {
        together[1][1]: AssemblyFailure(
            "resolve", "declaration not found in Alpha: Alpha.absent"
        )
    }
    for target, path in (together[0], together[2]):
        alone = [(target, workspace / f"alone/{target.name}.lean")]
        assert minimal_files.assemble(workspace, workspace / "site", alone, 1) == {}
        assert path.read_bytes() == alone[0][1].read_bytes()


@needs_node
def test_a_file_too_large_to_compile_fails_without_a_shard(
    workspace: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """It counts as a failure at once, and no shard spends its memory on it."""
    largest = max(Path(file.path).stat().st_size for file in _prepare().files[:2])
    monkeypatch.setattr(minimal_files, "MAXIMUM_FILE_BYTES", largest)
    assert "build" not in [file.stage for file in _prepare().files]
    monkeypatch.setattr(minimal_files, "MAXIMUM_FILE_BYTES", largest - 1)
    failed = [file for file in _prepare().files if file.stage == "build"]
    assert failed
    for file in failed:
        assert not file.shard
        assert file.message == "0 MB is too large to compile"
        assert not Path(file.path).exists()
    # Beta has one target, which is built alone.
    monkeypatch.setattr(minimal_files, "MAXIMUM_FILE_BYTES", 1)
    stages = [file.stage for file in _prepare().files]
    assert stages == ["build", "build", "resolve", "build"]


def test_the_project_with_the_most_data_is_assembled_first(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Repetitive data compresses to less than a shorter file of other data."""
    contents = {"Short": os.urandom(5_000).hex(), "Long": "a" * 1_000_000}
    for project, content in contents.items():
        path = minimal_files.project_data(tmp_path, project)
        generate._write_json(path, {"content": content})
    started = []
    monkeypatch.setattr(
        minimal_files,
        "_assemble_project",
        lambda root, site, project, files: started.append(project) or {},
    )
    files = [(Target(project, "one"), tmp_path / project) for project in contents]
    minimal_files.assemble(tmp_path, tmp_path, files, 1)
    assert started == ["Long", "Short"]


@needs_node
def test_targets_without_site_data_are_named(workspace: Path) -> None:
    """A project without data is left out of the plan by name, as before."""
    (workspace / "site/data/projects/Beta.json.gz").unlink()
    plan = _prepare()
    assert plan.projects_without_data == ["Beta"]
    _compile(plan)
    assert _merge()[0] == 0


def _plan() -> Plan:
    """Plan three files in two shards beside one that is settled already."""
    files = [
        PlannedFile("A", "one", "1.lean", key="k1", shard="01"),
        PlannedFile("A", "two", "2.lean", key="k2", shard="02"),
        PlannedFile("B", "three", "3.lean", key="k3", shard="01"),
        PlannedFile("B", "four", "4.lean", stage="pass", key="k4"),
    ]
    return Plan(files, [])


REGISTERED = [
    Target("A", "one"),
    Target("A", "two"),
    Target("B", "three"),
    Target("B", "four"),
]


def _reports(plan: Plan) -> list[dict]:
    """Report a pass for every file of every shard."""
    return [
        {
            "shard": shard,
            "plan": plan.digest(),
            "results": [
                {
                    "project": file.project,
                    "name": file.name,
                    "path": file.path,
                    "stage": "pass",
                    "message": "",
                    "reusable": True,
                    "seconds": 2.0,
                }
                for file in plan.files
                if file.shard == shard
            ],
        }
        for shard in plan.shards
    ]


def test_complete_reports_settle_the_plan() -> None:
    """Exactly the planned files, once each, make a report of all targets."""
    plan = _plan()
    shards.join_reports(plan, _reports(plan), REGISTERED)
    assert shards.run_report(plan) == {"total": 4, "passed": 4, "failures": []}
    assert set(shards.reusable_results(plan)) == {"k1", "k2", "k3", "k4"}


@pytest.mark.parametrize(
    ("damage", "error"),
    [
        (lambda reports: reports.pop(), "shard 02 reported 0 times"),
        (lambda reports: reports.append(reports[0]), "shard 01 reported 2 times"),
        (lambda reports: reports[1].update(shard="03"), "shard 03 is not in the plan"),
        (lambda reports: reports[0].update(plan="old"), "reports on another plan"),
        (lambda reports: reports[0]["results"].pop(), "did not report B/three"),
        (
            lambda reports: reports[0]["results"].append(reports[0]["results"][0]),
            "reported A/one, which it was not given",
        ),
        (
            lambda reports: reports[0]["results"].append(reports[1]["results"][0]),
            "shard 01 reported A/two, which it was not given",
        ),
        (
            lambda reports: reports[0]["results"][0].update(name="unknown"),
            "did not report A/one",
        ),
    ],
)
def test_reports_must_cover_exactly_the_plan(damage, error: str) -> None:
    """A missing, repeated or unplanned shard or file fails the check."""
    plan = _plan()
    reports = _reports(plan)
    damage(reports)
    with pytest.raises(CoverageError, match=error):
        shards.join_reports(plan, reports, REGISTERED)


@pytest.mark.parametrize(
    ("registered", "error"),
    [
        ([*REGISTERED, Target("C", "five")], "C/five is not planned"),
        ([*REGISTERED, Target("A", "one")], "A/one is not planned"),
        (REGISTERED[:-1], "B/four is planned but not registered"),
    ],
)
def test_the_plan_must_cover_exactly_the_registry(registered, error: str) -> None:
    """The final job lists the targets itself and does not trust the planner."""
    plan = _plan()
    with pytest.raises(CoverageError, match=error):
        shards.join_reports(plan, _reports(plan), registered)


def test_a_file_without_shard_or_outcome_is_an_error() -> None:
    """A planner that forgets a file cannot make it look verified."""
    plan = _plan()
    plan.files[3].stage = ""
    with pytest.raises(CoverageError, match="no outcome for B/four"):
        shards.join_reports(plan, _reports(plan), REGISTERED)


def test_shards_share_the_work_evenly_within_their_limit() -> None:
    """The costliest files go first, and little work starts few runners."""
    files = [PlannedFile("A", str(index), f"{index}.lean") for index in range(400)]
    costs = [(file, 100.0 + index) for index, file in enumerate(files)]
    shards.assign_shards(costs)
    loads: dict[str, float] = {}
    for file, cost in costs:
        loads[file.shard] = loads.get(file.shard, 0) + cost
    assert len(loads) == shards.MAX_SHARDS
    assert max(loads.values()) - min(loads.values()) < 500
    shards.assign_shards(costs[:3])
    assert {file.shard for file in files[:3]} == {"01"}
    # Saved times are rounded, so even all of them together can be zero.
    shards.assign_shards([(files[0], 0.0)])
    assert files[0].shard == "01"
    shards.assign_shards([])


def test_an_earlier_time_predicts_better_than_the_size() -> None:
    """A changed file is expected to take about as long as its last version."""
    file = PlannedFile("A", "one", "1.lean")
    known = shards.estimated_seconds(file, 10**6, {("A", "one"): 42.0})
    assert known == 42.0
    small = shards.estimated_seconds(file, 1000, {})
    assert small < shards.estimated_seconds(file, 10**6, {})


@pytest.mark.parametrize(
    ("returncode", "output", "stage", "reusable"),
    [
        (0, "", "pass", True),
        (0, "x.lean:9:8: warning: declaration uses `sorry`", "pass", True),
        (0, "x.lean:9:8: warning: unused variable", "compile", True),
        (1, "x.lean:9:8: error: unsolved goals", "compile", True),
        (1, "", "compile", False),
        (-9, "", "compile", False),
        (-9, "x.lean:9:8: warning: unused variable", "compile", False),
        (134, "x.lean:9:8: error: unsolved goals", "compile", False),
        (1, "x.lean:1:0: error: unknown module prefix 'Mathlib'", "compile", False),
        (
            1,
            "x.lean:1:0: error: object file 'A.olean' of module A does not exist",
            "compile",
            False,
        ),
        (1, "x.lean:2:0: error: a\nINTERNAL PANIC: out of memory", "compile", False),
    ],
)
def test_only_the_file_itself_can_settle_its_outcome(
    returncode: int, output: str, stage: str, reusable: bool
) -> None:
    """A killed compiler or a missing import says nothing about the file."""
    compilation = judge(Path("x.lean"), returncode, output)
    assert (compilation.stage, compilation.reusable) == (stage, reusable)


def test_a_message_is_cut_as_if_it_had_named_the_new_path() -> None:
    """A saved message reads as the compiler's would for the file's new path."""
    output = "\n".join(f"old.lean:{line}:0: error: {'x' * 90}" for line in range(9))
    message = judge(Path("old.lean"), 1, output).message
    for path in ("old.lean", "../exposition-verify/0123-A-much_longer_name.lean"):
        moved = output.replace("old.lean", path)
        expected = "\n".join(moved.splitlines()[:6])[:500]
        assert describe(message, path) == expected


def test_a_missing_compiler_is_an_error_not_an_outcome(tmp_path: Path) -> None:
    """A shard without Lean fails instead of reporting that its files do."""
    with pytest.raises(OSError):
        compile_file(str(tmp_path / "absent"), tmp_path / "x.lean")


def _queue(monkeypatch, runs: list[dict], archive: bytes = b"") -> list[str]:
    """Serve one queued pull request's runs and artifact; record the requests."""
    requests = []

    def respond(endpoint: str) -> dict:
        requests.append(endpoint)
        if "/workflows/" in endpoint:
            return {"workflow_runs": runs}
        name = minimal_results.ARTIFACT
        return {"artifacts": [{"id": 5, "name": name, "expired": False}]}

    def download(command, *, stdout, **_):
        requests.append(command[-1])
        stdout.write(archive)

    monkeypatch.setattr(minimal_results, "github_json", respond)
    monkeypatch.setattr(minimal_results.subprocess, "run", download)
    monkeypatch.setattr(
        minimal_results, "candidate_runs", lambda *_: [{"head": "f" * 40, "run": 1}]
    )
    return requests


def _archive(results: dict) -> bytes:
    """Pack results as the upload action does."""
    payload = io.BytesIO()
    with zipfile.ZipFile(payload, "w") as archive:
        document = json.dumps({"version": 1, "receipts": results})
        archive.writestr("passes.json", document)
    return payload.getvalue()


FOUND = {"pull": {"stage": "compile"}}


def test_the_queue_reads_its_pull_requests_results(tmp_path, monkeypatch) -> None:
    """A pull request's own cache is out of reach, so its artifact is read."""
    destination = tmp_path / "results/passes.json"
    minimal_results.save_results(destination, {"main": {"stage": "pass"}})
    requests = _queue(
        monkeypatch,
        [{"id": 7, "conclusion": "failure"}, {"id": 9, "conclusion": "success"}],
        _archive(FOUND),
    )
    minimal_results.restore_queued(tmp_path, "owner/pool", "b", "h", destination)
    assert minimal_results.load_results(destination) == {
        "main": {"stage": "pass"},
        "pull": {"stage": "compile"},
    }
    assert f"head_sha={'f' * 40}" in requests[0]
    assert "/runs/9/artifacts" in requests[1]


@pytest.mark.parametrize(
    ("runs", "archive"),
    [
        ([], _archive(FOUND)),
        (
            [{"id": 7, "conclusion": "success"}, {"id": 9, "conclusion": "failure"}],
            _archive(FOUND),
        ),
        ([{"id": 9, "conclusion": None}], _archive(FOUND)),
        ([{"id": 9, "conclusion": "success"}], b"not a ZIP archive"),
    ],
)
def test_unusable_queued_results_only_cost_time(
    tmp_path, monkeypatch, runs, archive: bytes
) -> None:
    """A failed, unfinished or damaged source leaves the files to be compiled."""
    destination = tmp_path / "results/passes.json"
    _queue(monkeypatch, runs, archive)
    minimal_results.restore_queued(tmp_path, "owner/pool", "b", "h", destination)
    assert minimal_results.load_results(destination) == {}


WORKFLOW = yaml.safe_load(
    (REPOSITORY / ".github/workflows/exposition-verify.yml").read_text()
)


def _steps(job: str) -> dict[str, dict]:
    """Index a job's steps by name."""
    return {step["name"]: step for step in WORKFLOW["jobs"][job]["steps"]}


def test_the_required_check_waits_for_every_job_and_always_runs() -> None:
    """Branch protection knows the final job's name; a skipped job would pass."""
    jobs = WORKFLOW["jobs"]
    verify = jobs["verify"]
    assert verify["name"] == "Verify minimal Lean files"
    assert [
        name for name, job in jobs.items() if job.get("name") == verify["name"]
    ] == ["verify"]
    assert set(verify["needs"]) == set(jobs) - {"verify"}
    assert verify["if"].startswith("always() && ")
    assert "continue-on-error" not in verify
    assert not any("continue-on-error" in step for step in verify["steps"])


def test_the_compile_job_runs_exactly_when_there_are_shards() -> None:
    """Every shard of the plan gets a job, and a failed one stays failed."""
    job = WORKFLOW["jobs"]["compile"]
    assert job["needs"] == "prepare"
    assert "needs.prepare.outputs.shards != '0'" in job["if"]
    # Without a status function, the skipped `build-ready` would skip this too.
    assert "!cancelled()" in job["if"]
    assert "!cancelled()" in WORKFLOW["jobs"]["prepare"]["if"]
    assert job["strategy"]["matrix"] == "${{ fromJSON(needs.prepare.outputs.matrix) }}"
    assert job["strategy"]["fail-fast"] is False
    assert "continue-on-error" not in job
    assert not any("continue-on-error" in step for step in job["steps"])


def test_a_newer_push_stops_every_job_but_the_short_final_one() -> None:
    """A job that runs `always()` ignores a cancellation until it is finished.

    An outdated run of this check once kept the current head's run waiting for
    hours. Only the job that must never be skipped may outlive a cancellation.
    """
    assert WORKFLOW["concurrency"]["cancel-in-progress"] is True
    jobs = WORKFLOW["jobs"]
    unstoppable = [
        name for name, job in jobs.items() if "always()" in job.get("if", "")
    ]
    assert unstoppable == ["verify"]
    assert jobs["verify"]["timeout-minutes"] <= 20
    commands = "\n".join(step.get("run", "") for step in jobs["verify"]["steps"])
    for heavy in ("lake", "extract-all", "verify prepare", "verify compile"):
        assert heavy not in commands


@pytest.mark.parametrize(
    ("prepare", "count", "compiled", "accepted"),
    [
        ("success", "9", "success", True),
        ("success", "10", "success", True),
        ("success", "0", "skipped", True),
        ("success", "9", "failure", False),
        ("success", "9", "cancelled", False),
        ("success", "9", "skipped", False),
        ("success", "9", "", False),
        ("success", "", "skipped", False),
        ("success", "", "success", False),
        ("failure", "", "skipped", False),
        ("cancelled", "", "skipped", False),
        ("skipped", "", "skipped", False),
        ("failure", "0", "skipped", False),
        ("cancelled", "9", "success", False),
        ("cancelled", "", "cancelled", False),
    ],
)
def test_the_required_check_fails_with_any_earlier_job(
    prepare: str, count: str, compiled: str, accepted: bool
) -> None:
    """A cancelled or failed job fails the check, which a skip would pass."""
    guard = WORKFLOW["jobs"]["verify"]["steps"][0]
    assert guard["env"]["PREPARE_RESULT"] == "${{ needs.prepare.result }}"
    assert guard["env"]["COMPILE_RESULT"] == "${{ needs.compile.result }}"
    assert guard["env"]["SHARDS"] == "${{ needs.prepare.outputs.shards }}"
    process = subprocess.run(
        ["bash", "-e", "-c", guard["run"]],
        env={
            **os.environ,
            "SCOPE_RESULT": "success",
            "APPLICABLE": "true",
            "BUILD_READY_RESULT": "skipped",
            "EVENT": "merge_group",
            "PREPARE_RESULT": prepare,
            "SHARDS": count,
            "COMPILE_RESULT": compiled,
        },
        capture_output=True,
        check=False,
    )
    assert (process.returncode == 0) == accepted


def test_reports_are_read_only_from_the_plan_that_ordered_them() -> None:
    """A second attempt that plans again must not find the first one's reports."""
    attempt = "${{ needs.prepare.outputs.attempt }}"
    prepare = _steps("prepare")["Upload the plan and the files to compile"]
    assert prepare["with"]["name"] == "exposition-verify-plan-${{ github.run_attempt }}"
    for job, step in (
        ("compile", "Download the plan and the files to compile"),
        ("verify", "Download the plan"),
    ):
        settings = _steps(job)[step]["with"]
        assert settings["name"] == f"exposition-verify-plan-{attempt}"
    report = f"exposition-verify-shard-{attempt}-"
    uploaded = _steps("compile")["Upload the shard's report"]["with"]
    assert uploaded["name"] == report + "${{ matrix.shard }}"
    assert uploaded["if-no-files-found"] == "error"
    downloaded = _steps("verify")["Download the shards' reports"]["with"]
    assert downloaded["pattern"] == report + "*"


def test_scheduled_runs_reproduce_every_result() -> None:
    """Reuse never outlives the weekly run, whose results main then saves."""
    fresh = _steps("prepare")["Assemble minimal files"]["env"]["FRESH"]
    assert "github.event_name == 'schedule'" in fresh
    assert "github.event_name == 'workflow_dispatch'" in fresh
    save = _steps("verify")["Save reusable results"]
    assert "github.event_name != 'merge_group'" in save["if"]
    restore = _steps("prepare")["Restore saved results"]
    assert restore["with"]["path"] == save["with"]["path"]
    assert save["with"]["key"].startswith(restore["with"]["restore-keys"].strip())
    uploaded = _steps("verify")["Upload reusable results"]["with"]
    assert uploaded["name"] == minimal_results.ARTIFACT
    assert uploaded["path"].endswith("/" + minimal_results.MEMBER)


def test_shards_do_not_restore_the_pool() -> None:
    """The 32 GB pool build is needed to extract the site, not to compile files."""
    for step in WORKFLOW["jobs"]["compile"]["steps"]:
        assert ".lake/build" not in str(step.get("with", {}).get("path", ""))
