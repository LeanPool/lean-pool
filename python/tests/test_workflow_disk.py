"""Coverage for the free-disk-before-pool-restore workflow check."""

from pathlib import Path

import yaml

from lean_pool.workflow_disk import (
    ACTION_PATH,
    cleanup_errors,
    cleanup_script,
    workflow_errors,
)

REPOSITORY = Path(__file__).resolve().parents[2]
SCRIPT = "sudo rm -rf /usr/share/dotnet /usr/local/lib/android\ndf -h /\n"
CHECKOUT = {"uses": "actions/checkout@sha"}
FREE = {"name": "Free runner disk space", "uses": "./.github/actions/free-disk-space"}
RESTORE = {
    "name": "Restore pool build",
    "uses": "actions/cache/restore@sha",
    "with": {"path": ".lake/build", "key": "LeanPoolBuild-v1-Linux-abc"},
}


def write_repository(root: Path, steps: list[dict], script: str = SCRIPT) -> Path:
    """Create a repository with the shared action and one single-job workflow."""
    action = root / ACTION_PATH
    action.parent.mkdir(parents=True)
    action.write_text(
        yaml.safe_dump(
            {"runs": {"using": "composite", "steps": [{"run": script}]}},
        )
    )
    workflows = root / ".github/workflows"
    workflows.mkdir(parents=True)
    (workflows / "build.yml").write_text(
        yaml.safe_dump({"jobs": {"build": {"steps": steps}}})
    )
    return root


def test_repository_workflows_free_disk_before_pool_restore():
    """Every real workflow passes, so the gate starts green."""
    assert workflow_errors(REPOSITORY) == []


def test_restore_without_cleanup_fails(tmp_path):
    """A job that restores the pool build without cleanup is reported."""
    errors = workflow_errors(write_repository(tmp_path, [CHECKOUT, RESTORE]))
    assert len(errors) == 1
    assert "without an earlier cleanup" in errors[0]


def test_cleanup_after_restore_fails(tmp_path):
    """Cleanup must come before the restore, not after it."""
    errors = workflow_errors(write_repository(tmp_path, [CHECKOUT, RESTORE, FREE]))
    assert len(errors) == 1


def test_shared_action_or_exact_inline_copy_passes(tmp_path):
    """Both the shared action and an identical inline script are accepted."""
    inline = {"name": "Free runner disk space", "run": SCRIPT}
    assert workflow_errors(write_repository(tmp_path / "a", [FREE, RESTORE])) == []
    assert workflow_errors(write_repository(tmp_path / "b", [inline, RESTORE])) == []


def test_drifted_inline_copy_fails(tmp_path):
    """An inline cleanup that no longer matches the shared action is reported."""
    drifted = {"run": "sudo rm -rf /usr/share/dotnet\ndf -h /\n"}
    errors = workflow_errors(write_repository(tmp_path, [drifted, RESTORE]))
    assert any("differs from" in error for error in errors)


def test_lookup_only_and_other_caches_are_exempt(tmp_path):
    """Lookups download nothing, and the dependency cache alone fits on disk."""
    lookup = {**RESTORE, "with": {**RESTORE["with"], "lookup-only": True}}
    dependencies = {
        "uses": "actions/cache/restore@sha",
        "with": {"path": ".lake/packages", "key": "LeanDependencies-v1-Linux-abc"},
    }
    root = write_repository(tmp_path, [CHECKOUT, lookup, dependencies])
    assert workflow_errors(root) == []


def test_conditional_cleanup_does_not_cover_unconditional_restore(tmp_path):
    """Cleanup skipped on some events leaves those restores unprotected."""
    conditional = {**FREE, "if": "github.event_name == 'push'"}
    errors = workflow_errors(write_repository(tmp_path, [conditional, RESTORE]))
    assert len(errors) == 1


def test_cleanup_with_the_restores_condition_passes(tmp_path):
    """A cleanup gated exactly like its restore always runs alongside it."""
    condition = "github.event_name == 'push'"
    steps = [{**FREE, "if": condition}, {**RESTORE, "if": condition}]
    assert workflow_errors(write_repository(tmp_path, steps)) == []


def test_pool_build_fallback_key_counts_as_a_restore(tmp_path):
    """A pool build restored through `restore-keys` still needs cleanup."""
    fallback = {
        **RESTORE,
        "with": {
            "path": ".lake/build",
            "key": "Other-v1-abc",
            "restore-keys": "LeanPoolBuild-v1-Linux-\n",
        },
    }
    errors = workflow_errors(write_repository(tmp_path, [CHECKOUT, fallback]))
    assert len(errors) == 1


def test_save_only_steps_are_exempt(tmp_path):
    """Saving uploads the build; it downloads nothing onto the runner."""
    save = {**RESTORE, "uses": "actions/cache/save@sha"}
    assert workflow_errors(write_repository(tmp_path, [CHECKOUT, save])) == []


def test_every_restore_is_checked_not_only_the_first(tmp_path):
    """A covered conditional restore does not excuse a later unconditional one."""
    condition = "github.event_name == 'push'"
    steps = [{**FREE, "if": condition}, {**RESTORE, "if": condition}, RESTORE]
    errors = workflow_errors(write_repository(tmp_path, steps))
    assert len(errors) == 1


def cleanup(*paths: str) -> str:
    """A cleanup script that deletes the given shell words."""
    return f"sudo rm -rf /usr/share/dotnet {' '.join(paths)}\ndf -h /\n"


def test_cleanup_may_delete_named_runtimes_in_the_tool_cache():
    """Named runtimes beside `uv` are not what later steps install."""
    script = cleanup("/opt/hostedtoolcache/CodeQL", "/opt/hostedtoolcache/Python")
    assert cleanup_errors(script) == []
    assert cleanup_errors(cleanup_script(REPOSITORY)) == []


def test_cleanup_that_deletes_the_tool_cache_or_uv_fails():
    """`setup-uv` installs under the tool cache: the root, a glob and `uv` stay."""
    for path in (
        "/opt/hostedtoolcache",
        "/opt/hostedtoolcache/",
        "/opt/hostedtoolcache/*",
        "/opt/hostedtoolcache/u*",
        "/opt/hostedtoolcache/uv",
        "/opt/hostedtoolcache/uv/0.13.13",
        "/opt",
    ):
        assert len(cleanup_errors(cleanup(path))) == 1, path


def test_quoted_and_continued_cleanup_paths_are_judged_like_bare_ones():
    """Quoting or a line continuation must not hide a protected path."""
    assert len(cleanup_errors(cleanup('"/opt/hostedtoolcache"'))) == 1
    assert len(cleanup_errors(cleanup("'/opt/hostedtoolcache/uv'"))) == 1
    continued = "sudo rm -rf /usr/share/dotnet \\\n  /opt/hostedtoolcache\ndf -h /\n"
    assert len(cleanup_errors(continued)) == 1


def test_workflow_lint_reports_a_cleanup_that_deletes_the_tool_cache(tmp_path):
    """The gate runs in Workflow Lint, not only in this test suite."""
    root = write_repository(tmp_path, [FREE, RESTORE], cleanup("/opt/hostedtoolcache"))
    errors = workflow_errors(root)
    assert len(errors) == 1
    assert "/opt/hostedtoolcache/uv" in errors[0]


PACK = {"run": "PYTHONPATH=python python3 -m lean_pool.ci_artifacts pack\n"}
REMOVE = {"if": "always()", "run": "rm -f lean-pool-build.tar.zst"}
SAVE = {**RESTORE, "name": "Save pool build", "uses": "actions/cache/save@sha"}


def test_save_beside_the_packed_archive_fails(tmp_path):
    """Two whole-pool archives beside the build filled the runner's disk."""
    errors = workflow_errors(write_repository(tmp_path, [FREE, PACK, SAVE]))
    assert len(errors) == 1
    assert "still on disk" in errors[0]


def test_save_after_removing_the_packed_archive_passes(tmp_path):
    """Removing the uploaded archive first leaves room for the cache archive."""
    steps = [FREE, PACK, REMOVE, SAVE]
    assert workflow_errors(write_repository(tmp_path, steps)) == []


def test_conditional_archive_removal_does_not_cover_the_save(tmp_path):
    """The save runs after failures too, so the removal must always run."""
    conditional = {"run": REMOVE["run"]}
    errors = workflow_errors(
        write_repository(tmp_path, [FREE, PACK, conditional, SAVE])
    )
    assert len(errors) == 1


def test_archive_packed_again_after_removal_fails(tmp_path):
    """Only a removal after the last pack clears the disk for the save."""
    steps = [FREE, PACK, REMOVE, PACK, SAVE]
    assert len(workflow_errors(write_repository(tmp_path, steps))) == 1


def test_cache_action_that_saves_at_job_end_needs_the_removal_too(tmp_path):
    """`actions/cache` saves after the last step, when the archive must be gone."""
    combined = {**RESTORE, "uses": "actions/cache@sha"}
    assert (
        len(workflow_errors(write_repository(tmp_path / "a", [FREE, combined, PACK])))
        == 1
    )
    steps = [FREE, combined, PACK, REMOVE]
    assert workflow_errors(write_repository(tmp_path / "b", steps)) == []
