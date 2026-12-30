"""Queue reuse never replaces checks or overwrites unrelated project passes."""

import json
import subprocess

import pytest

from lean_pool import ci_validation_artifacts, queue_build


def test_only_owned_project_receipts_are_promoted(tmp_path):
    """One PR's old base cannot overwrite another queued project's newer pass."""
    path = tmp_path / ".lake/validation-cache/v1/passes.json"
    path.parent.mkdir(parents=True)
    path.write_text(
        json.dumps(
            {
                "version": 1,
                "receipts": {"lint:LeanPool.B": "new-B", "quality:LeanPool.A": "old-A"},
            }
        )
    )
    queue_build.merge_queued_receipts(
        tmp_path,
        {
            "lint:LeanPool.B": "stale-B",
            "quality:LeanPool.A": "new-A",
            "lint:LeanPool.ABC": "unrelated",
            "lint:LeanPool.A.Part": "new-part",
        },
        ["A"],
    )
    assert json.loads(path.read_text())["receipts"] == {
        "lint:LeanPool.B": "new-B",
        "quality:LeanPool.A": "new-A",
        "lint:LeanPool.A.Part": "new-part",
    }


@pytest.mark.parametrize(
    "same_inputs,green_run,expected",
    [(False, 9, []), (True, None, []), (True, 9, [9])],
)
def test_reuse_requires_current_inputs_and_a_green_pr_head(
    tmp_path, monkeypatch, same_inputs, green_run, expected
):
    """Changed pins or failed prior CI fall back to the complete ordinary build."""
    monkeypatch.setattr(
        queue_build.rebase_fastpath, "git", lambda *args: "Project (#123)\n"
    )
    pull = {
        "head": {"sha": "a" * 40},
        "base": {"repo": {"full_name": "owner/repo"}, "ref": "main", "sha": "b" * 40},
    }
    monkeypatch.setattr(queue_build.rebase_fastpath, "github_json", lambda _: pull)
    monkeypatch.setattr(queue_build.rebase_fastpath, "_exists_at", lambda *args: True)
    monkeypatch.setattr(
        queue_build.ci_pr_build, "inputs_match", lambda *args: same_inputs
    )
    calls = []

    def successful(repository, number, head):
        calls.append((repository, number, head))
        return green_run

    monkeypatch.setattr(
        queue_build.ci_validation_artifacts, "successful_pr_run", successful
    )
    assert [
        entry["run"]
        for entry in queue_build.candidate_runs(tmp_path, "owner/repo", "base", "head")
    ] == expected
    assert calls == [("owner/repo", 123, "a" * 40)]


def test_latest_queue_attempt_must_succeed(monkeypatch):
    """An older success cannot hide a newer failed check on the same queue head."""

    def github(endpoint):
        if "event=merge_group" in endpoint:
            return {
                "workflow_runs": [
                    {"id": 1, "head_sha": "head", "conclusion": "success"},
                    {"id": 2, "head_sha": "head", "conclusion": "failure"},
                ]
            }
        if "/commits/" in endpoint:
            return []
        raise AssertionError(endpoint)

    monkeypatch.setattr(ci_validation_artifacts, "github_json", github)
    assert ci_validation_artifacts.source_runs("owner/repo", "push", "head", True) == []


@pytest.fixture(name="merges")
def fixture_merges(tmp_path, monkeypatch):
    """Three merges on main: two of projects around one that touched only a README."""

    def git(*arguments):
        return subprocess.check_output(
            ["git", "-c", "user.name=t", "-c", "user.email=t", *arguments],
            cwd=tmp_path,
            text=True,
        ).strip()

    git("init", "--quiet")
    commits = []
    for path in ("start", "LeanPool/A/Main.lean", "README.md", "LeanPool/B/Main.lean"):
        file = tmp_path / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(path)
        git("add", ".")
        git("commit", "--quiet", "--message", path)
        commits.append(git("rev-parse", "HEAD"))
    monkeypatch.chdir(tmp_path)
    return commits


def test_main_finds_the_queue_run_of_every_merge_since_its_last_run(
    tmp_path, monkeypatch, merges
):
    """A replaced run's merges are not lost, and one without a green run is left out."""
    start, first, readme, last = merges
    asked = []

    def successful(repository, commit):
        asked.append(commit)
        return {last: 17}.get(commit)

    monkeypatch.setattr(ci_validation_artifacts, "successful_queue_run", successful)
    assert queue_build.merged_runs(tmp_path, "owner/repo", start, last) == [
        {"run": 17, "head": last, "base": f"{last}^1"}
    ]
    assert asked == [first, readme, last]


@pytest.mark.parametrize("broken,status", [([], 0), ([11], 0), ([11, 17], 1)])
def test_main_restores_what_it_can_in_merge_order(monkeypatch, merges, broken, status):
    """One unusable archive does not cost the others; with none, main falls back."""
    start, first, readme, last = merges
    runs = {first: 11, readme: 13, last: 17}
    monkeypatch.setattr(
        ci_validation_artifacts, "successful_queue_run", lambda _, head: runs.get(head)
    )
    restored = []

    def restore(root, repository, run, head, *, changed_sources, wanted_projects):
        # A later merge may have edited the project again.
        assert changed_sources
        assert wanted_projects is None
        if run in broken:
            raise ValueError("prior PR build artifact unavailable")
        restored.append((run, head))

    monkeypatch.setattr(queue_build.rebase_fastpath, "restore", restore)
    monkeypatch.setattr(
        "sys.argv", ["queue_build", "--event", "push", "--base", start, "--head", last]
    )
    assert queue_build.main() == status
    assert restored == [
        (run, head) for head, run in runs.items() if run not in [13, *broken]
    ]


def test_main_takes_over_the_results_of_every_merge(tmp_path, monkeypatch, merges):
    """Each project's come from the run that changed it, and none is left behind.

    The middle merge changed no project but a checker, so its run checked them all.
    """
    start, first, readme, last = merges
    runs = {first: 11, readme: 13, last: 17}

    def passed(name, checker="current"):
        return {"checker": checker, "from": name}

    passes, pairs = "passes.json", "challenges/passes.json"
    files = {
        11: {passes: {"lint:LeanPool.A": passed("A"), "lint:LeanPool.B": passed("-")}},
        13: {
            passes: {"lint:LeanPool.A": passed("-"), "lint:LeanPool.C": passed("C")},
            pairs: {"challenge:C": passed("C")},
        },
        17: {
            passes: {"lint:LeanPool.A": passed("-"), "lint:LeanPool.B": passed("B")},
            pairs: {"challenge:B": passed("B")},
        },
    }
    saved = tmp_path / ".lake/validation-cache/v1"
    saved.mkdir(parents=True)
    before = {"lint:LeanPool.A": passed("-"), "lint:LeanPool.C": passed("-", "older")}
    (saved / passes).write_text(json.dumps({"version": 1, "receipts": before}))
    monkeypatch.setattr(
        ci_validation_artifacts, "successful_queue_run", lambda _, head: runs[head]
    )
    monkeypatch.setattr(
        ci_validation_artifacts, "download_receipt_files", lambda _, run: files[run]
    )
    monkeypatch.setattr(queue_build, "checker_digest", lambda *_: "current")
    arguments = ["--event", "push", "--receipts", "--base", start, "--head", last]
    monkeypatch.setattr("sys.argv", ["queue_build", *arguments])
    assert queue_build.main() == 0
    receipts = [
        json.loads((saved / name).read_text())["receipts"] for name in (passes, pairs)
    ]
    assert receipts == [
        {f"lint:LeanPool.{name}": passed(name) for name in "ABC"},
        {f"challenge:{name}": passed(name) for name in "BC"},
    ]
