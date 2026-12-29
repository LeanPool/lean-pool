"""Check source-based build reuse and narrowly scoped cache replacement."""

from __future__ import annotations

import json
import subprocess
from datetime import UTC, datetime, timedelta
from pathlib import Path

import pytest
import yaml

from lean_pool.ci_cache import (
    CACHE_PREFIXES,
    REPLACEMENT_SETTLING,
    build_revision,
    compiled_dependency_modules,
    local_roots,
    obsolete_caches,
    obsolete_main_caches,
    prune_cache,
)

REPOSITORY = Path(__file__).resolve().parents[2]


def _commit(root: Path) -> None:
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "change",
        ],
        cwd=root,
        check=True,
    )


@pytest.fixture
def repository(tmp_path: Path) -> Path:
    """Commit Lean sources alongside unrelated Python and documentation files."""
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    for name in ("LeanPool.lean", "LeanPool/A.lean", "scripts/ProjectIndexes.lean"):
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("module\n")
    (tmp_path / "README.md").write_text("Documentation\n")
    _commit(tmp_path)
    return tmp_path


def test_unrelated_commit_reuses_build_identity(repository: Path) -> None:
    """A different commit with the same Lean sources needs no new build upload."""
    before = build_revision(repository)
    (repository / "README.md").write_text("New documentation\n")
    _commit(repository)
    assert build_revision(repository) == before
    assert build_revision(repository, "HEAD^") == before


@pytest.mark.parametrize(
    "name",
    [
        "scripts/exposition/Extract.lean",
        "scripts/ci/lint-project.lean",
        "scripts/profile.py",
        "LeanPool/projects.yml",
        "LeanPool/A/LICENSE",
    ],
)
def test_unrelated_file_reuses_compiled_build(repository: Path, name: str) -> None:
    """Scripts, project cards, and licenses do not change the pool's compilation."""
    before = build_revision(repository)
    path = repository / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("changed script\n")
    _commit(repository)
    assert build_revision(repository) == before


@pytest.mark.parametrize(
    "name", ["LeanPool.lean", "LeanPool/A.lean", "scripts/ProjectIndexes.lean"]
)
def test_source_change_gets_new_build_identity(repository: Path, name: str) -> None:
    """Pool sources and the index generator each invalidate compiled reuse."""
    before = build_revision(repository)
    (repository / name).write_text("module\n-- change\n")
    _commit(repository)
    assert build_revision(repository) != before
    assert build_revision(repository, "HEAD^") == before


def test_source_addition_and_deletion_change_identity(repository: Path) -> None:
    """Changes to the module inventory count, not just edits to existing files."""
    before = build_revision(repository)
    (repository / "LeanPool/B.lean").write_text("module\n")
    _commit(repository)
    assert build_revision(repository) != before
    (repository / "LeanPool/B.lean").unlink()
    _commit(repository)
    assert build_revision(repository) == before


def test_retention_preserves_other_cache_kinds_platforms_and_prs() -> None:
    """Pruning one build family cannot discard validation or dependency results."""
    keys = [
        ("LeanPoolBuild-v1-Linux-old", "refs/heads/main"),
        ("LeanPoolBuild-v1-Linux-current", "refs/heads/main"),
        ("LeanPoolBuild-v1-Windows-old", "refs/heads/main"),
        ("LeanPoolBuild-v1-Linux-old", "refs/pull/1/merge"),
        ("LeanValidation-v1-Linux-old", "refs/heads/main"),
        ("LeanDependencies-v1-Linux-old", "refs/heads/main"),
    ]
    caches = [
        {"id": index, "key": key, "ref": reference}
        for index, (key, reference) in enumerate(keys)
    ]
    assert obsolete_caches(caches, "LeanPoolBuild-v1-Linux-current") == [0]


def test_a_settled_image_retires_the_archives_of_the_old_format() -> None:
    """Both formats together would pass the cache limit and evict other caches."""
    keys = [
        ("LeanPoolBuild-v1-Linux-a", "2026-12-29T01:00:00Z"),
        ("LeanPoolBuild-v1-Linux-b", "2026-12-29T02:00:00Z"),
        ("LeanPoolBuild-v2-Linux-b", "2026-12-29T03:00:00Z"),
        ("LeanPoolBuild-v1-Windows-b", "2026-12-29T01:00:00Z"),
    ]
    caches = [
        {
            "id": index,
            "key": key,
            "ref": "refs/heads/main",
            "created_at": created,
            "size_in_bytes": 1024,
        }
        for index, (key, created) in enumerate(keys)
    ]
    assert obsolete_main_caches(caches) == [0, 1]
    assert obsolete_caches(caches, "LeanPoolBuild-v2-Linux-b") == [0, 1]
    # Until the image has settled, a job that found no image may be restoring
    # the newest archive.
    unsettled = datetime(2026, 12, 29, 2, 30, tzinfo=UTC)
    assert obsolete_main_caches(caches, unsettled) == [0]


def test_prune_reads_all_pages_and_only_deletes_obsolete_main_entries(
    monkeypatch,
) -> None:
    """A confirmed replacement frees space without deleting unrelated caches."""
    pages = [
        {
            "actions_caches": [
                {"id": 7, "key": "LeanPoolBuild-v1-Linux-old", "ref": "refs/heads/main"}
            ]
        },
        {
            "actions_caches": [
                {
                    "id": 9,
                    "key": "LeanPoolBuild-v1-Linux-new",
                    "ref": "refs/heads/main",
                },
                {
                    "id": 8,
                    "key": "LeanValidation-v1-Linux-new",
                    "ref": "refs/heads/main",
                },
            ]
        },
    ]

    calls = []
    monkeypatch.setattr(
        subprocess, "check_output", lambda *args, **kwargs: json.dumps(pages)
    )
    monkeypatch.setattr(
        subprocess, "run", lambda command, **kwargs: calls.append(command)
    )
    prune_cache("owner/repo", "LeanPoolBuild-v1-Linux-new")
    assert calls == [
        ["gh", "api", "--method", "DELETE", "repos/owner/repo/actions/caches/7"]
    ]


def test_pruning_deletes_the_image_that_a_removed_entry_named(monkeypatch) -> None:
    """The entry is a few bytes; the artifact it names is the 34 GB file."""
    builds = [
        {
            "id": index,
            "key": f"LeanPoolBuild-v2-Linux-pins-{revision}",
            "ref": "refs/heads/main",
        }
        for index, revision in ((1, "old"), (2, "new"))
    ]
    listings = {
        "repos/owner/repo/actions/caches?per_page=100": {"actions_caches": builds},
        "repos/owner/repo/actions/artifacts?per_page=100"
        "&name=LeanPoolBuild-v2-Linux-pins-old": {
            "artifacts": [{"id": 71}, {"id": 72}]
        },
    }
    monkeypatch.setattr(
        subprocess,
        "check_output",
        lambda command, **kwargs: json.dumps([listings[command[-1]]]),
    )
    deleted = []
    monkeypatch.setattr(
        subprocess, "run", lambda command, **kwargs: deleted.append(command[-1])
    )
    prune_cache("owner/repo", "LeanPoolBuild-v2-Linux-pins-new")
    assert deleted == [
        "repos/owner/repo/actions/caches/1",
        "repos/owner/repo/actions/artifacts/71",
        "repos/owner/repo/actions/artifacts/72",
    ]
    # A second entry with the same key still names the artifact.
    builds.append({**builds[0], "id": 3, "ref": "refs/heads/other"})
    deleted.clear()
    prune_cache("owner/repo", "LeanPoolBuild-v2-Linux-pins-new")
    assert deleted == ["repos/owner/repo/actions/caches/1"]


def test_failed_or_missing_replacement_preserves_previous_copy() -> None:
    """An upload failure, or a replacement visible only to a PR, cannot erase main."""
    caches = [
        {"id": 1, "key": "LeanPoolBuild-v1-Linux-old", "ref": "refs/heads/main"},
        {"id": 2, "key": "LeanPoolBuild-v1-Linux-new", "ref": "refs/pull/1/merge"},
    ]
    assert obsolete_caches(caches, "LeanPoolBuild-v1-Linux-new") == []


def test_older_run_cannot_delete_a_newer_run_cache() -> None:
    """Overlapping jobs may prune predecessors but never a newer replacement."""
    caches = [
        {
            "id": index,
            "key": f"LeanPoolBuild-v1-Linux-{index}",
            "ref": "refs/heads/main",
            "created_at": f"2026-10-06T07:0{index}:00Z",
        }
        for index in range(3)
    ]
    assert obsolete_caches(caches, "LeanPoolBuild-v1-Linux-1") == [0]


def test_unknown_cache_family_is_rejected_before_api_calls(monkeypatch) -> None:
    """An accidental broad cache key must not delete unrelated saved data."""
    monkeypatch.setattr(
        subprocess,
        "check_output",
        lambda *args, **kwargs: pytest.fail("unexpected API call"),
    )
    with pytest.raises(ValueError, match="unsupported cache key"):
        prune_cache("owner/repo", "unknown")


def test_scheduled_pruning_preserves_newest_main_cache_per_family_and_platform():
    """All supported families retain a replacement; PR and unknown caches survive."""
    keys = [
        (f"{prefix}Linux-{age}", "refs/heads/main", f"2026-10-10T0{age}:00:00Z")
        for prefix in CACHE_PREFIXES
        for age in range(2)
    ] + [
        ("LeanPoolBuild-v1-Windows-only", "refs/heads/main", "2026-10-10T00:00:00Z"),
        ("LeanPoolBuild-v1-Linux-pr", "refs/pull/1/merge", "2026-10-10T02:00:00Z"),
        ("unknown-cache", "refs/heads/main", "2026-10-10T00:00:00Z"),
    ]
    caches = [
        {
            "id": index,
            "key": key,
            "ref": reference,
            "created_at": created,
            "size_in_bytes": 1024,
        }
        for index, (key, reference, created) in enumerate(keys)
    ]
    assert obsolete_main_caches(caches) == list(range(0, len(CACHE_PREFIXES) * 2, 2))
    caches.reverse()
    assert obsolete_main_caches(caches) == list(range(0, len(CACHE_PREFIXES) * 2, 2))


def test_scheduled_pruning_ignores_incomplete_timestamps():
    """Unordered API data cannot choose an arbitrary replacement without timestamps."""
    caches = [
        {
            "id": index,
            "key": f"LeanPoolBuild-v1-Linux-{index}",
            "ref": "refs/heads/main",
        }
        for index in range(2)
    ]
    assert obsolete_main_caches(caches) == []


def test_scheduled_pruning_uses_a_single_snapshot(monkeypatch):
    """Maintenance deletes only older main entries found in its API snapshot."""
    pages = [
        {
            "actions_caches": [
                {
                    "id": index,
                    "key": f"LeanPoolBuild-v1-Linux-{index}",
                    "ref": "refs/heads/main",
                    "created_at": f"2026-10-10T0{index}:00:00Z",
                    "size_in_bytes": 1024,
                }
                for index in range(2)
            ]
        }
    ]
    calls = []
    monkeypatch.setattr(
        subprocess, "check_output", lambda *args, **kwargs: json.dumps(pages)
    )
    monkeypatch.setattr(
        subprocess, "run", lambda command, **kwargs: calls.append(command)
    )
    prune_cache("owner/repo")
    assert calls == [
        ["gh", "api", "--method", "DELETE", "repos/owner/repo/actions/caches/0"]
    ]


def test_scheduled_pruning_requires_complete_cache_metadata():
    """Empty uploads and missing metadata cannot replace or erase a saved build."""
    caches = [
        {
            "id": index,
            "key": f"LeanPoolBuild-v1-Linux-{index}",
            "ref": "refs/heads/main",
            "created_at": f"2026-10-10T0{index}:00:00Z",
            "size_in_bytes": 1024,
        }
        for index in range(5)
    ]
    caches[2]["size_in_bytes"] = 0
    del caches[3]["created_at"]
    del caches[4]["size_in_bytes"]
    assert obsolete_main_caches(caches) == [0]
    caches[1]["key"] = None
    assert obsolete_main_caches(caches) == []


@pytest.mark.parametrize("reverse", [False, True])
def test_retention_selects_a_record_when_versions_share_a_key(reverse):
    """A newer version replaces older versions regardless of API list order."""
    caches = [
        {
            "id": index,
            "key": f"LeanPoolBuild-v1-Linux-{key}",
            "version": version,
            "ref": "refs/heads/main",
            "created_at": f"2026-10-10T0{index}:00:00Z",
            "size_in_bytes": 1024,
        }
        for index, (key, version) in enumerate([("A", "v1"), ("B", "v1"), ("A", "v2")])
    ]
    if reverse:
        caches.reverse()
    assert obsolete_main_caches(caches) == [0, 1]
    assert obsolete_caches(caches, "LeanPoolBuild-v1-Linux-A") == [0, 1]
    assert obsolete_caches(caches, "LeanPoolBuild-v1-Linux-B") == [0]


NOW = datetime(2026, 12, 1, 3, 16, tzinfo=UTC)


def _main_builds(*minutes_old: float) -> list[dict]:
    """List main pool builds by age, in GitHub's timestamp format."""
    return [
        {
            "id": index,
            "key": f"LeanPoolBuild-v1-Linux-{index}",
            "ref": "refs/heads/main",
            "created_at": (NOW - timedelta(minutes=age))
            .isoformat(timespec="microseconds")
            .replace("+00:00", "Z"),
            "size_in_bytes": 11_646_610_481,
        }
        for index, age in enumerate(minutes_old)
    ]


def test_pruning_spares_the_copy_an_unsettled_replacement_supersedes():
    """A restore that began before the newest save still reads the previous copy."""
    caches = _main_builds(600, 90, 31, 29, 1)
    settled_before = NOW - REPLACEMENT_SETTLING
    assert obsolete_main_caches(caches, settled_before) == [0, 1]
    assert obsolete_main_caches(caches[3:], settled_before) == []
    assert obsolete_main_caches(caches) == [0, 1, 2, 3]


def test_unreadable_creation_time_is_neither_replacement_nor_removed():
    """Only records whose age is known are ordered, whatever their text sorts as."""
    caches = _main_builds(600, 500, 400, 45)
    replacement = caches[3]["created_at"]
    caches[1]["created_at"] = "2026-11-31T00:00:00Z"
    caches[2]["created_at"] = caches[2]["created_at"].removesuffix("Z")
    assert max(caches[1]["created_at"], caches[2]["created_at"]) < replacement
    settled_before = NOW - REPLACEMENT_SETTLING
    assert obsolete_main_caches(caches, settled_before) == [0]
    assert obsolete_main_caches(caches) == [0]
    caches[3]["created_at"] = "9999"
    assert obsolete_main_caches(caches, settled_before) == []
    assert obsolete_main_caches(caches) == []


def test_pruning_after_every_main_run_bounds_retained_builds(monkeypatch):
    """Nine builds between prunings passed the cache limit; one per run cannot."""
    saved: list[dict] = []
    deleted: list[int] = []
    monkeypatch.setattr(
        subprocess,
        "check_output",
        lambda *args, **kwargs: json.dumps([{"actions_caches": saved}]),
    )
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda command, **kwargs: deleted.append(int(command[-1].rsplit("/", 1)[1])),
    )
    most_retained = 0
    for index in range(24):
        now = NOW + timedelta(minutes=20 * index)
        saved.append(
            {
                "id": index,
                "key": f"LeanPoolBuild-v1-Linux-{index}",
                "ref": "refs/heads/main",
                "created_at": now.isoformat().replace("+00:00", "Z"),
                "size_in_bytes": 11_646_610_481,
            }
        )
        prune_cache("owner/repo", now=now + timedelta(minutes=1))
        saved[:] = [cache for cache in saved if cache["id"] not in deleted]
        most_retained = max(most_retained, len(saved))
    assert most_retained == 3
    assert [cache["id"] for cache in saved] == [21, 22, 23]


def test_record_listed_on_two_pages_is_deleted_once(monkeypatch):
    """A listing that shifts between pages repeats a record; a second delete fails."""
    first, second, replacement = _main_builds(600, 500, 45)
    pages = [
        {"actions_caches": [first, replacement]},
        {"actions_caches": [first, second]},
    ]
    assert obsolete_main_caches([first, replacement, first, second]) == [0, 1]
    calls = []
    monkeypatch.setattr(
        subprocess, "check_output", lambda *args, **kwargs: json.dumps(pages)
    )
    monkeypatch.setattr(
        subprocess, "run", lambda command, **kwargs: calls.append(command)
    )
    prune_cache("owner/repo", now=NOW)
    assert calls == [
        ["gh", "api", "--method", "DELETE", f"repos/owner/repo/actions/caches/{index}"]
        for index in (0, 1)
    ]


def test_local_roots_come_from_the_lakefile(tmp_path):
    """Libraries and executables of this package are not dependencies."""
    (tmp_path / "lakefile.toml").write_text(
        """
[[require]]
name = "TauCeti"

[[lean_lib]]
name = "LeanPool"
globs = ["LeanPool.*"]

[[lean_lib]]
name = "LeanPoolLinters"
roots = ["LeanPoolLinters", "Extra.Checks"]

[[lean_exe]]
name = "mk_all"
root = "ProjectIndexes"

[[lean_exe]]
name = "plain"
"""
    )
    assert local_roots(tmp_path) == {
        "LeanPool",
        "LeanPoolLinters",
        "Extra",
        "ProjectIndexes",
        "plain",
    }
    assert local_roots(REPOSITORY) == {"LeanPool", "LeanPoolLinters", "ProjectIndexes"}


def test_only_compiled_modules_of_other_packages_count():
    """A dependency module compiled here is one that the saved cache lacks."""
    log = """\
info: mathlib: checking out revision
\u2714 [38768/43644] Built TauCeti.Algebra.Polynomial.BigOperators (4.1s)
\u2139 [38769/43644] Built TauCeti.FieldTheory.IsSepClosed (1.0s)
\u26a0 [38770/43644] Built Counterexamples.SorgenfreyLine (3.8s)
\u2714 [38771/43644] Built TauCeti.Algebra.Polynomial.BigOperators:c.o (0.2s)
\u2714 [38772/43644] Built LeanPool.Erdos1127.Main (12s)
\u2714 [38773/43644] Built LeanPoolLinters (2s)
\u2714 [38774/43644] Built ProjectIndexes (2s)
\u2714 [38775/43644] Replayed TauCeti.Replayed.Only
\u2716 [38776/43644] Building TauCeti.Failed.Module
trace: Built TauCeti.Mentioned.In.Output
Build completed successfully (43644 jobs).
"""
    local = {"LeanPool", "LeanPoolLinters", "ProjectIndexes"}
    assert compiled_dependency_modules(log, local) == 3
    assert compiled_dependency_modules("", local) == 0
    pool_only = """\
\u2714 [1/6] Built LeanPool.A (1s)
\u2714 [2/6] Built LeanPoolLinters (1s)
\u2714 [3/6] Built ProjectIndexes (1s)
\u2714 [4/6] Built mk_all:exe (1s)
\u2714 [5/6] Built DependencyLibrary:static (1s)
\u2714 [6/6] Built DependencyLibrary:shared (1s)
"""
    assert compiled_dependency_modules(pool_only, local) == 0


@pytest.mark.parametrize("facet", ["irArts", "c.o", "bc.o"])
def test_compiled_module_facets_count_even_if_elaboration_was_reused(facet):
    """Count generated module artifacts even when Lake reused elaboration."""
    log = (
        "\u2714 [1/2] Replayed Dependency.Module\n"
        f"\u2714 [2/2] Built Dependency.Module:{facet} (1s)"
    )
    assert compiled_dependency_modules(log, {"LeanPool"}) == 1


def test_dependency_retirement_waits_for_a_complete_settled_replacement():
    """An absent, incomplete, or uploading generation leaves the cache available."""
    legacy, replacement = _main_builds(120, 15)
    legacy["key"] = "LeanDependencies-v1-Linux-examplepin"
    replacement["key"] = legacy["key"] + "-123-1-archive"
    settled = NOW - REPLACEMENT_SETTLING
    assert obsolete_main_caches([legacy], settled) == []
    assert obsolete_main_caches([legacy, replacement], settled) == []
    assert (
        obsolete_main_caches([legacy, {**replacement, "size_in_bytes": 0}], NOW) == []
    )
    assert obsolete_main_caches([legacy, replacement], NOW) == [legacy["id"]]


def test_main_refreshes_the_dependency_cache_under_a_new_key():
    """Verify the new pin-compatible archive and keep retirement asynchronous."""
    workflow = REPOSITORY / ".github/workflows/lean_action_ci.yml"
    jobs = yaml.safe_load(workflow.read_text())["jobs"]
    for job in ("build", "finalize"):
        steps = jobs[job]["steps"]
        names = [step.get("name") for step in steps]
        count = names.index("Count dependency modules this build compiled")
        assert names[count + 1 : count + 4] == [
            "Save Lean dependencies",
            "Verify Lean dependencies cache",
            "Remove Lean dependencies before saving the pool build",
        ]
        counting, save, verification = steps[count : count + 3]
        restore = steps[names.index("Restore Lean dependencies")]
        pin = restore["with"]["restore-keys"].strip()
        assert restore["with"]["key"] == pin + "-"
        assert set(counting["if"].split(" && ")) == {
            "always()",
            "github.ref == 'refs/heads/main'",
            "steps.compilation.outcome == 'success'",
            "steps.dependency-cache.outputs.cache-matched-key != ''",
        }
        assert counting["id"] == "dependency-builds"
        counter = next(
            line for line in counting["run"].splitlines() if "ci_cache" in line
        )
        assert counter.strip().startswith(
            "if PYTHONPATH=python python3 -m lean_pool.ci_cache dependency-builds"
            " --log lean-build.log"
        )
        assert "|" not in counter
        assert '"$GITHUB_OUTPUT"' in counting["run"]
        assert "::warning title=Dependency cache not checked::" in counting["run"]
        assert save["id"] == "save-dependencies"
        assert " ".join(save["if"].split()) == (
            "always() && github.ref == 'refs/heads/main' && "
            "(steps.dependency-builds.outputs.outdated == 'true' || "
            "(steps.mathlib-cache.outcome == 'success' && "
            "steps.dependency-cache.outputs.cache-matched-key == ''))"
        )
        assert save["uses"].startswith("actions/cache/save@")
        assert save["with"]["path"] == restore["with"]["path"]
        assert save["with"]["key"] == (
            pin + "-${{ github.run_id }}-${{ github.run_attempt }}-archive"
        )
        assert verification["if"] == (
            "always() && steps.save-dependencies.outcome == 'success'"
        )
        assert verification["uses"] == restore["uses"]
        assert verification["with"] == {
            **save["with"],
            "lookup-only": True,
            "fail-on-cache-miss": True,
        }
        assert verification["continue-on-error"] is True
        assert not any("gh cache delete" in step.get("run", "") for step in steps)
