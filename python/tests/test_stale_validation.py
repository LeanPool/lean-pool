"""Shard the validation whenever the saved results are from other checkers.

A merge that changes a lint or quality checker voids every saved result. A run
that then plans one job validates the whole pool in it for hours: on 2026-12-29
the merge groups behind such a merge did that twice. These tests cover how the
planner recognizes the state from the saved results, and how a queue group finds
the results of the pull request that changed the checker.
"""

from __future__ import annotations

import json
import re
import runpy
from pathlib import Path

import pytest
import yaml

from lean_pool import ci_validation_artifacts, queue_build
from lean_pool.validation_cache import (
    GLOBAL_INPUTS,
    LINT_INPUTS,
    QUALITY_INPUTS,
    ValidationCache,
    checker_digest,
    pool_units,
    read_receipts,
    unvalidated_units,
    write_receipts,
)

ROOT = Path(__file__).resolve().parents[2]
PLANNER = runpy.run_path(str(ROOT / "scripts/ci/plan-build-shards.py"))
WORKFLOW = yaml.safe_load((ROOT / ".github/workflows/lean_action_ci.yml").read_text())
JOBS = WORKFLOW["jobs"]
RECEIPTS = ".lake/validation-cache/v1/passes.json"
VALIDATION_COMMAND = re.compile(
    r"-m lean_pool\.(?:validation_cache (?:lint|quality)|shard_validation|challenges)\b"
)

KILL_AFTER = "--kill-after=60"


def passes(root: Path, units: list[str], **checkers: str) -> dict:
    """Receipts of these units, from the current checkers unless one is given."""
    return {
        f"{kind}:LeanPool.{unit}": {
            "checker": checkers.get(kind, checker_digest(root, kind)),
            "passed": True,
        }
        for unit in units
        for kind in ("lint", "axioms")
    }


@pytest.fixture
def pool(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """Eight one-file projects with every checker input present."""
    for name in GLOBAL_INPUTS:
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("current\n")
    (tmp_path / "LeanPool").mkdir(exist_ok=True)
    for index in range(8):
        (tmp_path / f"LeanPool/P{index}.lean").write_text("-- project\n")
    monkeypatch.chdir(tmp_path)
    return tmp_path


def plan(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    changed: list[str],
    **environment: str,
) -> dict:
    """Plan a warm merge group of the pool in the working directory."""
    listing = Path("changed-files.txt")
    listing.write_text("\n".join(changed) + "\n")
    for name in ("COLD", "FORCE_FULL", "DIFF_AVAILABLE", "MINIMAL_BUILD"):
        monkeypatch.delenv(name, raising=False)
    defaults = {
        "EVENT_NAME": "merge_group",
        "CHANGED_FILES_PATH": str(listing),
        "SAVED_RECEIPTS": RECEIPTS,
    }
    for name, value in (defaults | environment).items():
        monkeypatch.setenv(name, value)
    PLANNER["main"]()
    return json.loads(capsys.readouterr().out)


def units(count: int) -> list[str]:
    """The first projects of the test pool."""
    return [f"P{index}" for index in range(count)]


def test_a_receipt_names_the_checkers_that_produced_it(pool: Path) -> None:
    """What the validation saves is what the planner later counts."""
    cache = ValidationCache(pool, pool / RECEIPTS.rpartition("/")[0], workers=1)
    for modules in pool_units(pool):
        cache.check("lint", modules, lambda: [])
        cache.check("axioms", modules, lambda: [])
    cache.save()
    saved = read_receipts(pool / RECEIPTS)
    assert unvalidated_units(pool, saved) == set()
    (pool / LINT_INPUTS[1]).write_text("edited\n")
    assert unvalidated_units(pool, saved) == set(units(8))


@pytest.mark.parametrize("kind", ["lint", "axioms"])
def test_a_result_of_another_checker_does_not_count(pool: Path, kind: str) -> None:
    """Both the lint and the audit must come from the current checkers."""
    saved = passes(pool, units(8)) | passes(pool, ["P3"], **{kind: "older"})
    assert unvalidated_units(pool, saved) == {"P3"}
    del saved[f"{kind}:LeanPool.P5"]
    assert unvalidated_units(pool, saved) == {"P3", "P5"}


@pytest.mark.parametrize(
    "missing, mode", [(2, "single"), (3, "sharded"), (8, "sharded")]
)
def test_the_saved_results_decide_whether_validation_is_sharded(
    pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    missing: int,
    mode: str,
) -> None:
    """A few new projects fit in one job; the pool does not."""
    write_receipts((pool / RECEIPTS).parent, passes(pool, units(8 - missing)))
    result = plan(monkeypatch, capsys, ["LeanPool/P0.lean"])
    assert result["mode"] == mode
    if mode == "sharded":
        assert f"{missing} of 8 projects have no saved" in result["reason"]
        members = [shard["projects"].split() for shard in result["matrix"]["include"]]
        assert sorted(name for names in members for name in names) == units(8)


@pytest.mark.parametrize("saved", [None, "broken"])
def test_unusable_saved_results_shard_the_validation(
    pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    saved: str | None,
) -> None:
    """The validating job would find nothing either, and validate every project."""
    if saved is not None:
        (pool / RECEIPTS).parent.mkdir(parents=True)
        (pool / RECEIPTS).write_text(saved)
    assert plan(monkeypatch, capsys, ["LeanPool/P0.lean"])["mode"] == "sharded"
    # The Lake cache workflow only compiles, and says nothing about results.
    unset = plan(monkeypatch, capsys, ["LeanPool/P0.lean"], SAVED_RECEIPTS="")
    assert unset["mode"] == "single"


@pytest.mark.parametrize("name", [LINT_INPUTS[1], QUALITY_INPUTS[1]])
def test_an_edited_checker_shards_until_its_results_are_saved(
    pool: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    name: str,
) -> None:
    """The edit itself, the groups behind it, and the end of the window."""
    directory = (pool / RECEIPTS).parent
    write_receipts(directory, passes(pool, units(8)))
    assert plan(monkeypatch, capsys, ["scripts/ci/other.py"])["mode"] == "single"
    (pool / name).write_text("edited\n")
    assert plan(monkeypatch, capsys, [name])["mode"] == "sharded"
    assert plan(monkeypatch, capsys, ["LeanPool/P0.lean"])["mode"] == "sharded"
    write_receipts(directory, passes(pool, units(8)))
    assert plan(monkeypatch, capsys, [name])["mode"] == "single"


def test_an_edited_workflow_tries_its_shard_jobs_on_the_pull_request(
    pool: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """Both paths run before the edit lands: sharded here, single in the queue."""
    write_receipts((pool / RECEIPTS).parent, passes(pool, units(8)))
    edited = [PLANNER["LEAN_WORKFLOW"]]
    result = plan(monkeypatch, capsys, edited, EVENT_NAME="pull_request")
    assert result["mode"] == "sharded"
    assert [len(s["projects"].split()) for s in result["matrix"]["include"]] == [1, 1]
    assert plan(monkeypatch, capsys, edited)["mode"] == "single"


def test_queued_checker_results_replace_only_outdated_ones(pool: Path) -> None:
    """A group reuses what the checker's own PR validated, never older results."""
    path = pool / RECEIPTS
    write_receipts(path.parent, passes(pool, ["P0"], lint="old", axioms="old"))
    ours = passes(pool, ["P1"])
    for receipt in ours.values():
        receipt["fingerprint"] = "main"
    write_receipts(path.parent, read_receipts(path) | ours)
    theirs = passes(pool, ["P0", "P1", "P2"])
    outdated = passes(pool, ["P3"], lint="old", axioms="old")
    queue_build.merge_queued_receipts(pool, theirs | outdated, [])
    merged = read_receipts(path)
    assert merged == passes(pool, ["P0", "P2"]) | ours
    assert unvalidated_units(pool, merged) == set(units(8)) - {"P0", "P1", "P2"}


def test_a_dispatched_main_run_supplies_results(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A run started by hand to repair main counts; a fork's branch does not."""
    run = {"conclusion": "success", "head_branch": "main"}
    runs = [
        run | {"id": 1, "event": "push"},
        run | {"id": 2, "event": "workflow_dispatch"},
        run | {"id": 3, "event": "pull_request"},
        run | {"id": 4, "event": "push", "head_branch": "other"},
    ]
    monkeypatch.setattr(
        ci_validation_artifacts, "github_json", lambda _: {"workflow_runs": runs}
    )
    assert ci_validation_artifacts.source_runs(
        "o/r", "pull_request", "head", False
    ) == [
        (2, False),
        (1, False),
    ]


def test_every_saved_result_is_filed_under_its_checkers() -> None:
    """A PR's older results cannot hide main's newer ones behind a shared key.

    GitHub tries every restore key on the PR's own caches before main's, so no
    restore key may leave the checkers out.
    """
    own = "${{ needs.plan.outputs.checker_revision }}-"
    found = 0
    for name, job in JOBS.items():
        for step in job["steps"]:
            settings = step.get("with", {})
            if not str(settings.get("key", "")).startswith("LeanValidation-"):
                continue
            found += 1
            revision = (
                "${{ steps.checkers.outputs.revision }}-" if name == "plan" else own
            )
            prefix, separator, rest = settings["key"].partition(revision)
            assert separator and rest == "${{ github.sha }}", step["name"]
            if "/restore@" in step["uses"]:
                assert settings["restore-keys"].splitlines() == [prefix + revision]
            assert name == "plan" or "plan" in job["needs"]
    assert found >= 9
    assert JOBS["plan"]["outputs"]["checker_revision"] == (
        "${{ steps.checkers.outputs.revision }}"
    )


def test_the_planner_sees_the_results_that_the_validating_job_will_find() -> None:
    """The same three sources, in the same order, before the plan is made."""
    steps = JOBS["plan"]["steps"]
    names = [step.get("name") for step in steps]
    sources = [
        "Identify the checkers",
        "Restore project validation",
        "Recover saved validation when caches were evicted",
        "Reuse successful queued PR validation",
        "Plan the build",
    ]
    positions = [names.index(name) for name in sources]
    assert positions == sorted(positions)
    assert f"SAVED_RECEIPTS={RECEIPTS}" in steps[positions[-1]]["run"]
    for job in ("build", "finalize"):
        (reuse,) = [s for s in JOBS[job]["steps"] if s.get("name") == sources[3]]
        assert reuse["env"]["BASE_SHA"] == "${{ needs.plan.outputs.receipts_base }}"


def test_the_workflow_sets_nothing_that_a_check_reads() -> None:
    """Why the workflow is not a checker input: it cannot change a verdict.

    If a step below needs a setting that matters, put it in a file that
    ``SHARED_INPUTS`` lists.
    """
    assert "env" not in WORKFLOW
    checked = 0
    for job in JOBS.values():
        # Time allowances: a check that runs out of time saves no pass.
        assert all(name.startswith("SHARD_") for name in job.get("env", {}))
        for step in job["steps"]:
            if not VALIDATION_COMMAND.search(step.get("run", "")):
                continue
            checked += 1
            assert set(step.get("env", {})) <= {"PROJECTS"}, step["name"]
            assert "export " not in step["run"], step["name"]
            for line in step["run"].splitlines():
                command = VALIDATION_COMMAND.search(line)
                if command:
                    assert "=" not in line[: command.start()].replace(KILL_AFTER, "")
    assert checked >= 6
