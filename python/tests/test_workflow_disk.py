"""Coverage for the free-disk-before-pool-restore workflow check."""

from pathlib import Path

import yaml

from lean_pool.workflow_disk import (
    ACTION_PATH,
    CLEANUP_SCRIPT,
    CLEANUP_VARIABLE,
    COMPRESSION_SCRIPT,
    action_steps,
    archive_errors,
    cleanup_errors,
    cleanup_step,
    dependency_errors,
    order_errors,
    workflow_errors,
)

REPOSITORY = Path(__file__).resolve().parents[2]
CLEANUP = {
    "run": CLEANUP_SCRIPT,
    "env": {CLEANUP_VARIABLE: "/usr/share/dotnet\n/usr/local/lib/android"},
}
COMPRESSION = {
    "name": "Keep .lake on a compressed filesystem",
    "run": COMPRESSION_SCRIPT,
}
CHECKOUT = {"uses": "actions/checkout@sha"}
FREE = {"name": "Free runner disk space", "uses": "./.github/actions/free-disk-space"}
RESTORE = {
    "name": "Restore pool build",
    "uses": "actions/cache/restore@sha",
    "with": {"path": ".lake/build", "key": "LeanPoolBuild-v1-Linux-abc"},
}


def write_repository(
    root: Path,
    steps: list[dict],
    cleanup: dict = CLEANUP,
    compression: dict | None = COMPRESSION,
) -> Path:
    """Create a repository with the shared action and one single-job workflow."""
    action = root / ACTION_PATH
    action.parent.mkdir(parents=True)
    shared = [cleanup] if compression is None else [cleanup, compression]
    action.write_text(
        yaml.safe_dump(
            {"runs": {"using": "composite", "steps": shared}},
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
    """Both the shared action and identical inline scripts are accepted."""
    inline = {"name": "Free runner disk space", **CLEANUP}
    assert workflow_errors(write_repository(tmp_path / "a", [FREE, RESTORE])) == []
    steps = [inline, COMPRESSION, RESTORE]
    assert workflow_errors(write_repository(tmp_path / "b", steps)) == []


def test_inline_cleanup_without_the_compressed_filesystem_fails(tmp_path):
    """Copying only the cleanup would unpack the build onto the plain disk."""
    inline = {"name": "Free runner disk space", **CLEANUP}
    errors = workflow_errors(write_repository(tmp_path / "a", [inline, RESTORE]))
    assert len(errors) == 1
    assert "onto the plain disk" in errors[0]
    late = [inline, RESTORE, COMPRESSION]
    errors = workflow_errors(write_repository(tmp_path / "b", late))
    assert len(errors) == 1
    assert "onto the plain disk" in errors[0]


def test_drifted_inline_compressed_filesystem_fails(tmp_path):
    """An inline copy that compresses less, or elsewhere, is reported."""
    inline = {"name": "Free runner disk space", **CLEANUP}
    for drift in (
        COMPRESSION_SCRIPT.replace("compress-force=zstd:1,", ""),
        COMPRESSION_SCRIPT.replace('"$GITHUB_WORKSPACE/.lake"', '"$HOME/elsewhere"'),
    ):
        assert drift != COMPRESSION_SCRIPT
        root = tmp_path / str(len(drift))
        steps = [inline, {"run": drift}, RESTORE]
        errors = workflow_errors(write_repository(root, steps))
        assert len(errors) == 2
        assert "inline compressed filesystem differs" in errors[0]
        assert "onto the plain disk" in errors[1]


def test_conditional_compressed_filesystem_does_not_cover_the_restore(tmp_path):
    """A mount skipped on some events leaves those restores on the plain disk."""
    inline = {"name": "Free runner disk space", **CLEANUP}
    conditional = {**COMPRESSION, "if": "github.event_name == 'push'"}
    errors = workflow_errors(write_repository(tmp_path, [inline, conditional, RESTORE]))
    assert len(errors) == 1
    assert "onto the plain disk" in errors[0]


def test_action_must_mount_the_compressed_filesystem(tmp_path):
    """The shared action itself may not lose or weaken the mount."""
    missing = write_repository(tmp_path / "a", [FREE, RESTORE], compression=None)
    errors = workflow_errors(missing)
    assert len(errors) == 1
    assert "compressed filesystem with the fixed script" in errors[0]
    weak = {"run": COMPRESSION_SCRIPT.replace("compress-force=zstd:1,", "")}
    weakened = write_repository(tmp_path / "b", [FREE, RESTORE], compression=weak)
    assert len(workflow_errors(weakened)) == 1


def test_action_mount_must_always_run_and_fail_the_job(tmp_path):
    """A job that uses the action relies on the mount having happened."""
    for name, setting in (
        ("skipped", {"if": "false"}),
        ("conditional", {"if": "github.ref == 'refs/heads/main'"}),
        ("tolerated", {"continue-on-error": True}),
    ):
        weak = {**COMPRESSION, **setting}
        root = write_repository(tmp_path / name, [FREE, RESTORE], compression=weak)
        errors = workflow_errors(root)
        assert len(errors) == 1, name
        assert "without a condition and without `continue-on-error`" in errors[0]
    explicit = {**COMPRESSION, "continue-on-error": False}
    root = write_repository(
        tmp_path / "explicit", [FREE, RESTORE], compression=explicit
    )
    assert workflow_errors(root) == []


def test_tolerated_mount_failure_does_not_cover_the_restore(tmp_path):
    """A caller that carries on after a failed mount restores onto the plain disk."""
    inline = {"name": "Free runner disk space", **CLEANUP}
    for name, steps in (
        ("action", [{**FREE, "continue-on-error": True}, RESTORE]),
        ("inline", [inline, {**COMPRESSION, "continue-on-error": True}, RESTORE]),
    ):
        errors = workflow_errors(write_repository(tmp_path / name, steps))
        assert len(errors) == 1, name
        assert "onto the plain disk" in errors[0]


def test_lake_artifact_cache_shares_the_build_filesystem():
    """Lake links build outputs into its cache; across filesystems it copies them."""
    workflow = REPOSITORY / ".github/workflows/lake-cache.yml"
    jobs = yaml.safe_load(workflow.read_text())["jobs"]
    settings = [
        line.strip()
        for job in jobs.values()
        for step in job["steps"]
        for line in str(step.get("run", "")).splitlines()
        if "LAKE_CACHE_DIR=" in line
    ]
    # The job that finishes incomplete shards runs the same steps as the first.
    assert jobs["resume"]["steps"] == jobs["build"]["steps"]
    assert (
        settings == ['echo "LAKE_CACHE_DIR=$GITHUB_WORKSPACE/.lake/artifact-cache"'] * 2
    )
    steps = jobs["build"]["steps"]
    names = [step.get("name") for step in steps]
    assert steps[names.index("Free runner disk space")]["uses"] == FREE["uses"]
    assert names.index("Free runner disk space") < names.index(
        "Configure the cache services"
    )


def test_real_action_compresses_before_it_samples_the_disk():
    """The mount comes after the cleanup and uses the script the lint fixes."""
    steps = action_steps(REPOSITORY)
    scripts = [str(step.get("run", "")).strip() for step in steps]
    assert scripts[1] == COMPRESSION_SCRIPT
    assert "if" not in steps[1] and "continue-on-error" not in steps[1]
    assert "free-disk-samples.txt" in scripts[2]


def test_drifted_inline_copy_fails(tmp_path):
    """An inline cleanup that no longer matches the shared action is reported."""
    drifted = cleanup("/opt/hostedtoolcache/uv")
    errors = workflow_errors(write_repository(tmp_path, [drifted, FREE, RESTORE]))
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


def cleanup(*paths: str) -> dict:
    """A cleanup step that deletes the given literal paths."""
    return {**CLEANUP, "env": {CLEANUP_VARIABLE: "\n".join(paths)}}


def test_cleanup_may_delete_named_runtimes_in_the_tool_cache():
    """Named runtimes beside `uv` are not what later steps install."""
    step = cleanup("/opt/hostedtoolcache/CodeQL", "/opt/hostedtoolcache/Python")
    assert cleanup_errors(step) == []
    assert cleanup_errors(cleanup_step(REPOSITORY)) == []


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


def test_cleanup_target_list_rejects_shell_syntax_and_path_traversal():
    """Quoting, continuations and shell expansion cannot disguise a target."""
    for path in (
        '"/opt/hostedtoolcache"',
        "'/opt/hostedtoolcache/uv'",
        "/opt/hosted\\\ntoolcache",
        "/usr/share/dotnet \\\n  /opt/hostedtoolcache",
        "/opt/runtimes/../hostedtoolcache",
        "${{ env.RUNNER_TOOL_CACHE }}",
    ):
        assert cleanup_errors(cleanup(path)), path


def test_cleanup_script_rejects_shell_commands_outside_the_fixed_form():
    """A hash after an escaped space cannot hide a protected path."""
    unsafe_command = r"sudo rm -rf /usr/share/dotnet\ #x /opt/hostedtoolcache"
    run = f"{CLEANUP_SCRIPT}\n{unsafe_command}"
    errors = cleanup_errors({**CLEANUP, "run": run})
    assert len(errors) == 1
    assert "fixed LEAN_POOL_CLEANUP_PATHS script" in errors[0]


def test_workflow_lint_reports_a_cleanup_that_deletes_the_tool_cache(tmp_path):
    """The gate runs in Workflow Lint, not only in this test suite."""
    root = write_repository(tmp_path, [FREE, RESTORE], cleanup("/opt/hostedtoolcache"))
    errors = workflow_errors(root)
    assert len(errors) == 1
    assert "/opt/hostedtoolcache/uv" in errors[0]


PACK = {
    "id": "pack-build-archive",
    "run": "PYTHONPATH=python python3 -m lean_pool.ci_artifacts pack\n",
}
REMOVE = {
    "id": "remove-build-archive",
    "if": "always()",
    "run": "rm -f lean-pool-build.tar.zst",
}
SAVE = {**RESTORE, "name": "Save pool build", "uses": "actions/cache/save@sha"}
DROP = {"id": "remove-lean-dependencies", "run": "rm -rf .lake/packages ~/.elan"}
DROP_SUCCEEDED = "steps.remove-lean-dependencies.outcome == 'success'"
SAVE_AFTER_DROP = {**SAVE, "if": f"success() && {DROP_SUCCEEDED}"}
DEPENDENCIES = {
    "name": "Restore Lean dependencies",
    "uses": "actions/cache/restore@sha",
    "with": {"path": "~/.elan\n.lake/packages", "key": "LeanDependencies-v1-Linux-abc"},
}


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
    conditional = {**REMOVE, "if": "success()"}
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


def test_only_the_removal_command_itself_clears_the_archive(tmp_path):
    """A comment or another command that mentions the removal removes nothing."""
    for index, run in enumerate(
        (
            "# rm -f lean-pool-build.tar.zst",
            "echo rm -f lean-pool-build.tar.zst",
            "rm -f lean-pool-build.tar.zst.sha256",
            "rm -f lean-pool-build.tar.zst#old",
            "cat <<'EOF'\nrm -f lean-pool-build.tar.zst\nEOF",
            "set -euo pipefail\nrm -f lean-pool-build.tar.zst",
        )
    ):
        step = {**REMOVE, "run": run}
        root = write_repository(tmp_path / str(index), [FREE, PACK, step, SAVE])
        assert len(workflow_errors(root)) == 1, run


def test_continued_pack_command_still_counts_as_a_producer():
    """A continuation before pack cannot hide the producer from Workflow Lint."""
    producer = {"run": "python3 -m lean_pool.ci_artifacts \\\n  pack"}
    assert len(archive_errors("job build", [producer, SAVE])) == 1


def test_step_id_identifies_the_producer_even_when_the_command_changes():
    """The pack step ID keeps the check independent of command formatting."""
    producer = {**PACK, "run": "./build-documentation-archive"}
    assert len(archive_errors("job build", [producer, SAVE])) == 1


def test_archive_removal_must_use_the_pack_working_directory():
    """An inherited directory and its equivalent explicit path match."""
    wrong = {**REMOVE, "working-directory": "elsewhere"}
    assert len(archive_errors("job build", [PACK, wrong, SAVE], "pool")) == 1
    matching = {**REMOVE, "working-directory": "./pool"}
    assert archive_errors("job build", [PACK, matching, SAVE], "pool") == []


def test_both_pool_cache_saves_require_the_archive_removal_to_succeed():
    """The cache save may run after unrelated failures if archive removal passed."""
    workflow = REPOSITORY / ".github/workflows/lean_action_ci.yml"
    jobs = yaml.safe_load(workflow.read_text())["jobs"]
    for job in ("build", "finalize"):
        steps = jobs[job]["steps"]
        save = next(step for step in steps if step.get("id") == "save-build")
        conditions = save["if"].split(" && ")
        assert conditions[0] == "always()"
        assert "steps.remove-build-archive.outcome == 'success'" in conditions


def test_pool_build_restored_after_the_dependencies_fails(tmp_path):
    """The pool archive and its files then meet a disk 15 GiB fuller."""
    errors = workflow_errors(write_repository(tmp_path, [FREE, DEPENDENCIES, RESTORE]))
    assert len(errors) == 1
    assert "after the Lean dependencies" in errors[0]
    assert order_errors("job build", [RESTORE, DEPENDENCIES]) == []


def test_dependency_lookup_before_the_pool_build_is_allowed():
    """A lookup downloads nothing, and a job without dependencies has no order."""
    lookup = {**DEPENDENCIES, "with": {**DEPENDENCIES["with"], "lookup-only": True}}
    assert order_errors("job build", [lookup, RESTORE]) == []
    assert order_errors("job build", [RESTORE]) == []
    assert order_errors("job build", [DEPENDENCIES]) == []


def test_pool_build_saved_beside_the_dependencies_fails(tmp_path):
    """The cache archive is written beside the build; the dependencies go first."""
    steps = [FREE, RESTORE, DEPENDENCIES, SAVE]
    errors = workflow_errors(write_repository(tmp_path, steps))
    assert len(errors) == 1
    assert "while the Lean dependencies are on disk" in errors[0]
    assert dependency_errors("job build", [DEPENDENCIES, DROP, SAVE_AFTER_DROP]) == []
    stored = {**DEPENDENCIES, "uses": "actions/cache/save@sha"}
    assert len(dependency_errors("job build", [stored, SAVE])) == 1


def test_job_without_the_dependencies_may_save_at_once():
    """A job that never restored or saved them has nothing to delete."""
    assert dependency_errors("job build", [SAVE]) == []
    lookup = {**DEPENDENCIES, "uses": "actions/checkout@sha"}
    assert dependency_errors("job build", [lookup, SAVE]) == []


def test_dependency_removal_must_directly_precede_the_save():
    """A step between them could need the toolchain that was just deleted."""
    lint = {"name": "Lint", "run": "~/.elan/bin/lake exe runLinter LeanPool"}
    assert dependency_errors("job build", [DEPENDENCIES, DROP, lint, SAVE_AFTER_DROP])
    assert dependency_errors("job build", [DEPENDENCIES, SAVE_AFTER_DROP, DROP])


def test_only_the_removal_command_itself_deletes_the_dependencies():
    """Another script, a tolerated failure or another step ID deletes nothing."""
    for change in (
        {"run": "rm -rf .lake/packages"},
        {"run": "echo rm -rf .lake/packages ~/.elan"},
        {"run": "set -e\nrm -rf .lake/packages ~/.elan"},
        {"continue-on-error": True},
        {"id": "cleanup"},
    ):
        steps = [DEPENDENCIES, {**DROP, **change}, SAVE_AFTER_DROP]
        assert len(dependency_errors("job build", steps)) == 1


def test_dependency_removal_runs_whenever_the_save_does():
    """The save runs after unrelated failures on main; so must the removal."""
    condition = "always() && github.ref == 'refs/heads/main'"
    save = {**SAVE, "if": f"{condition} && {DROP_SUCCEEDED}"}
    assert len(dependency_errors("job build", [DEPENDENCIES, DROP, save])) == 1
    narrower = {**DROP, "if": "always() && github.event_name == 'push'"}
    assert len(dependency_errors("job build", [DEPENDENCIES, narrower, save])) == 1
    covering = {**DROP, "if": condition}
    assert dependency_errors("job build", [DEPENDENCIES, covering, save]) == []
    wider = {**DROP, "if": "always()"}
    assert dependency_errors("job build", [DEPENDENCIES, wider, save]) == []


def test_pool_build_save_requires_successful_removal():
    """An always-running save must still require a successful cleanup step."""
    drop = {**DROP, "if": "always()"}
    for condition in (
        "always()",
        "always() && steps.remove-lean-dependencies.outcome != 'failure'",
        f"always() && {DROP_SUCCEEDED} && github.ref == 'refs/heads/main' || failure()",
        f"always() && !(failure() && {DROP_SUCCEEDED} && true)",
    ):
        save = {**SAVE, "if": condition}
        errors = dependency_errors("job build", [DEPENDENCIES, drop, save])
        assert len(errors) == 1
        assert DROP_SUCCEEDED in errors[0]
    save = {**SAVE, "if": f"${{{{ always() && {DROP_SUCCEEDED} }}}}"}
    assert dependency_errors("job build", [DEPENDENCIES, drop, save]) == []


def test_shared_restore_action_needs_the_cleanup_like_a_direct_restore(tmp_path):
    """The action downloads the image, unless it only looks the build up."""
    shared = {"uses": "./.github/actions/restore-pool-build", "with": {"revision": "a"}}
    errors = workflow_errors(write_repository(tmp_path / "a", [CHECKOUT, shared]))
    assert len(errors) == 1
    assert workflow_errors(write_repository(tmp_path / "b", [FREE, shared])) == []
    lookup = {**shared, "with": {"revision": "a", "lookup-only": True}}
    assert workflow_errors(write_repository(tmp_path / "c", [lookup])) == []
    late = write_repository(tmp_path / "d", [FREE, DEPENDENCIES, shared])
    assert "after the Lean dependencies" in workflow_errors(late)[0]


def test_copied_image_download_needs_the_cleanup_but_its_lookup_does_not(tmp_path):
    """The cache entry only names the image; the command fetches 34 GB."""
    pointer = {**RESTORE, "with": {**RESTORE["with"], "path": "/tmp/pool-build-image"}}
    download = {"run": 'python3 "$RUNNER_TEMP/fetch.py" fetch "$artifact" image'}
    assert workflow_errors(write_repository(tmp_path / "a", [pointer])) == []
    steps = [FREE, pointer, download]
    assert workflow_errors(write_repository(tmp_path / "b", steps)) == []
    errors = workflow_errors(write_repository(tmp_path / "c", [pointer, download]))
    assert len(errors) == 1
    assert "without an earlier cleanup" in errors[0]


def test_shared_save_action_needs_the_dependencies_gone_like_a_direct_save():
    """The action cannot tell whether its job still holds the toolchain."""
    shared = {
        "name": "Save pool build",
        "uses": "./.github/actions/save-pool-build",
        "with": {"revision": "a"},
    }
    guarded = {**shared, "if": SAVE_AFTER_DROP["if"]}
    assert dependency_errors("job build", [DEPENDENCIES, DROP, guarded]) == []
    for steps in ([DEPENDENCIES, DROP, shared], [DEPENDENCIES, guarded]):
        assert len(dependency_errors("job build", steps)) == 1
    assert len(archive_errors("job build", [PACK, guarded])) == 1


def test_main_keeps_one_archive_of_the_pool_build():
    """Main's cache holds the build; a second archive beside it left 9 GiB free."""
    workflow = REPOSITORY / ".github/workflows/lean_action_ci.yml"
    jobs = yaml.safe_load(workflow.read_text())["jobs"]
    for job in ("build", "finalize"):
        steps = {step.get("name"): step for step in jobs[job]["steps"]}
        for producer in (
            "Package build for documentation",
            "Share build with documentation",
        ):
            assert "refs/heads/main" not in steps[producer]["if"]
        names = list(steps)
        removal = steps["Remove Lean dependencies before saving the pool build"]
        assert names.index("Save Lean dependencies") < names.index(removal["name"])
        assert names.index("Save pool build") == names.index(removal["name"]) + 1
        assert DROP_SUCCEEDED in steps["Save pool build"]["if"].split(" && ")
        # Nothing after the removal may need the toolchain.
        assert names[names.index("Save pool build") + 1 :] == [
            "Report runner disk headroom",
        ]


def test_documentation_wait_fits_in_a_shared_preparation_job():
    """A cold cache must leave the analysis budget available for checkpointing."""
    workflows = REPOSITORY / ".github/workflows"
    jobs = yaml.safe_load((workflows / "docs-publish.yml").read_text())["jobs"]
    prepare = jobs["prepare"]
    steps = {step.get("name"): step for step in prepare["steps"]}
    lookup = steps["Look up the exact pool build"]
    wait = steps["Wait for main to save this commit's pool build"]
    assert list(steps).index(lookup["name"]) < list(steps).index(wait["name"])
    assert lookup["with"]["lookup-only"] is True
    assert wait["if"] == f"steps.{lookup['id']}.outputs.cache-hit != 'true'"
    assert "lean_pool.ci_artifacts wait-run" in wait["run"]
    wait_seconds = int(wait["run"].split("--wait-seconds ")[1].split()[0])
    assert wait_seconds == 7200
    assert prepare["timeout-minutes"] * 60 > wait_seconds

    assert jobs["exposition"]["needs"] == "prepare"
    for job in jobs.values():
        if job.get("uses") == "./.github/workflows/docs-build.yml":
            assert "prepare" in job["needs"]

    stage = yaml.safe_load((workflows / "docs-build.yml").read_text())["jobs"]["build"]
    for consumer, revision in (
        (stage, "inputs.build_revision"),
        (jobs["exposition"], "needs.prepare.outputs.build_revision"),
    ):
        assert all("wait-run" not in step.get("run", "") for step in consumer["steps"])
        names = {step.get("name"): step for step in consumer["steps"]}
        assert "Reuse matching Lean CI build" not in names
        cache = names["Restore pool build"]
        assert cache["uses"] == lookup["uses"]
        assert cache["with"] == {"revision": f"${{{{ {revision} }}}}"}
        assert lookup["with"]["revision"] == "${{ steps.identity.outputs.revision }}"

    batch = next(step for step in stage["steps"] if step.get("id") == "analysis")
    batch_seconds = int(batch["run"].split("--seconds ")[1].split()[0])
    assert batch_seconds == 12600
    assert stage["timeout-minutes"] * 60 > batch_seconds
