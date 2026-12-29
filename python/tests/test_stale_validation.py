"""Shard the validation while main has not validated the current checker inputs.

A merge that changes a lint or quality checker input makes every saved
validation result invalid, and only main's own run for that merge saves new
ones. A run in between whose own change touches no checker input used to plan
a single job and validate the whole pool in it, which cannot finish in a job's
six hours. These tests cover how the planner recognizes that window.
"""

from __future__ import annotations

import fnmatch
import json
import runpy
import subprocess
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]
PLANNER = runpy.run_path(str(ROOT / "scripts/ci/plan-build-shards.py"))
WORKFLOW = yaml.safe_load((ROOT / ".github/workflows/lean_action_ci.yml").read_text())
CHECKER_INPUT = ".github/workflows/lean_action_ci.yml"
STALE_REASON = "main has not validated the current checker inputs yet"


def git(repository: Path, *arguments: str) -> str:
    """Run git in a test repository with a fixed identity."""
    identity = ["-c", "user.name=Test", "-c", "user.email=test@example.org"]
    return subprocess.run(
        ["git", "-C", str(repository), *identity, *arguments],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()


def commit(repository: Path, name: str, content: str) -> str:
    """Commit one file and return the new commit."""
    path = repository / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content)
    git(repository, "add", name)
    git(repository, "commit", "--quiet", "--message", f"change {name}")
    return git(repository, "rev-parse", "HEAD")


def test_a_checker_input_is_what_the_test_takes_it_for() -> None:
    """The fixture below changes a file whose change voids every saved result."""
    assert CHECKER_INPUT in PLANNER["validation_inputs"]()


def test_validation_is_stale_until_main_has_validated_the_checker_inputs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """Only a checker input that differs from main's validated commit counts."""
    git(tmp_path, "init", "--quiet")
    validated = commit(tmp_path, CHECKER_INPUT, "jobs: old\n")
    commit(tmp_path, "LeanPool/Sample/A.lean", "-- a project\n")
    commit(tmp_path, "README.md", "text\n")
    monkeypatch.chdir(tmp_path)
    stale = PLANNER["validation_is_stale"]
    assert stale(validated) is False
    changed = commit(tmp_path, CHECKER_INPUT, "jobs: new\n")
    commit(tmp_path, "LeanPool/Sample/B.lean", "-- queued behind the change\n")
    assert stale(validated) is True
    assert stale(changed) is False
    # Reverting the input makes the old results valid again.
    commit(tmp_path, CHECKER_INPUT, "jobs: old\n")
    assert stale(validated) is False
    assert capsys.readouterr().err == ""


def test_an_unknown_validated_commit_plans_as_before(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """An API error or a commit that was never fetched must not shard every run."""
    git(tmp_path, "init", "--quiet")
    commit(tmp_path, CHECKER_INPUT, "jobs: old\n")
    monkeypatch.chdir(tmp_path)
    stale = PLANNER["validation_is_stale"]
    assert stale("") is False
    assert capsys.readouterr().err == ""
    assert stale("0123456789abcdef0123456789abcdef01234567") is False
    assert "cannot compare checker inputs" in capsys.readouterr().err


def plan(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
    changed: list[str],
    stale: bool | None,
) -> dict:
    """Plan a warm merge group that changed `changed`.

    `stale` stands in for the comparison with main's validated commit; `None`
    fails the test if the planner asks for it.
    """
    listing = tmp_path / "changed-files.txt"
    listing.write_text("\n".join(changed) + "\n")
    monkeypatch.chdir(ROOT)
    for name in ("COLD", "FORCE_FULL", "DIFF_AVAILABLE", "MINIMAL_BUILD"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("EVENT_NAME", "merge_group")
    monkeypatch.setenv("CHANGED_FILES_PATH", str(listing))
    monkeypatch.setenv("VALIDATED_COMMIT", "validated")
    asked: list[str] = []

    def is_stale(commit_name: str) -> bool:
        asked.append(commit_name)
        if stale is None:
            pytest.fail("the comparison was not needed")
        return stale

    main = PLANNER["main"]
    monkeypatch.setitem(main.__globals__, "validation_is_stale", is_stale)
    main()
    result = json.loads(capsys.readouterr().out)
    assert asked == ([] if stale is None else ["validated"])
    return result


def a_project_file() -> str:
    """Return one source file of a pool project, relative to the repository."""
    project = next(
        entry
        for entry in sorted((ROOT / "LeanPool").iterdir())
        if entry.is_dir() and entry.name != "projects"
    )
    source = sorted(project.rglob("*.lean"))[0]
    return source.relative_to(ROOT).as_posix()


def test_a_run_behind_a_checker_change_validates_in_shards(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path
) -> None:
    """One job cannot validate the whole pool; the shards can."""
    changed = [a_project_file()]
    behind = plan(monkeypatch, capsys, tmp_path, changed, stale=True)
    assert behind["mode"] == "sharded"
    assert behind["reason"].endswith(": " + STALE_REASON)
    members = [shard["projects"].split() for shard in behind["matrix"]["include"]]
    assert sorted(name for names in members for name in names) == sorted(
        PLANNER["unit_sources"]()
    )
    usual = plan(monkeypatch, capsys, tmp_path, changed, stale=False)
    assert usual["mode"] == "single"


def test_a_run_that_changes_a_checker_input_needs_no_comparison(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path
) -> None:
    """Its own change already plans the sharded validation, with its own reason."""
    result = plan(monkeypatch, capsys, tmp_path, [CHECKER_INPUT], stale=None)
    assert result["mode"] == "sharded"
    assert result["reason"].endswith(": lint or quality checker inputs changed")


def test_the_plan_step_names_the_commit_main_last_validated() -> None:
    """The newest successful push run on main, and nothing when it is unknown."""
    (step,) = [
        step
        for step in WORKFLOW["jobs"]["plan"]["steps"]
        if step.get("name") == "Plan the build"
    ]
    script = step["run"]
    assert step["env"]["GH_TOKEN"] == "${{ github.token }}"
    query = (
        "actions/workflows/lean_action_ci.yml/runs"
        "?event=push&branch=main&status=success&per_page=1"
    )
    lookup = script.index(query)
    assert ".workflow_runs[0].head_sha" in script
    # A failed lookup or a commit that is not in the checkout leaves it empty.
    assert "2>/dev/null || true)" in script[lookup:]
    assert 'git cat-file -e "$validated^{commit}"' in script
    planner = script.index("python3 scripts/ci/plan-build-shards.py")
    assert lookup < script.index('VALIDATED_COMMIT="$validated"') < planner
    # The plan job fetches the whole history, so the commit can be compared.
    checkout = WORKFLOW["jobs"]["plan"]["steps"][0]
    assert checkout["with"]["fetch-depth"] == 0


def test_main_validates_after_every_checker_change() -> None:
    """The comparison relies on it: a push that changes an input starts a run.

    Otherwise main's validated commit would never catch up and every run would
    shard its validation for good.
    """
    # PyYAML reads the key ``on`` as the boolean True.
    patterns = WORKFLOW[True]["push"]["paths"]
    for name in sorted(PLANNER["validation_inputs"]()):
        if not (ROOT / name).exists():
            continue
        assert any(fnmatch.fnmatch(name, pattern) for pattern in patterns), name
    assert "push" not in PLANNER["SKIPPABLE_EVENTS"]
