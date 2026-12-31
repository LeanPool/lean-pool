"""Keep shared cache producers and consumers compatible across CI workflows."""

from __future__ import annotations

import os
import re
import runpy
import shlex
import subprocess
from pathlib import Path

import pytest
import yaml

from lean_pool.ci_cache import ARTIFACT_PREFIX, cache_family
from lean_pool.validation_cache import GLOBAL_INPUTS
from lean_pool.workflow_disk import COMPRESSION_SCRIPT

WORKFLOWS = Path(__file__).resolve().parents[2] / ".github/workflows"
ACTIONS = WORKFLOWS.parent / "actions"
RESTORE_POOL = "./.github/actions/restore-pool-build"
# The largest depth Git knows, which it reads as no limit.
ALL_HISTORY = 2147483647


DEPENDENCY_PIN = (
    "LeanDependencies-v1-${{ runner.os }}-"
    "${{ hashFiles('lean-toolchain', 'lake-manifest.json') }}"
)
DEPENDENCY_ARCHIVE_SUFFIX = "-${{ github.run_id }}-${{ github.run_attempt }}-archive"


def _step_lists(path: Path) -> list[list[dict]]:
    """The steps of every job of a workflow, or of a composite action."""
    document = yaml.safe_load(path.read_text())
    if "runs" in document:
        return [document["runs"].get("steps", [])]
    return [job.get("steps", []) for job in document.get("jobs", {}).values()]


def test_shared_cache_paths_and_keys_match() -> None:
    """Cache versions include paths, so consumers must match the producer's contract."""
    contracts = {}
    producers = {}
    for path in (*WORKFLOWS.glob("*.yml"), *ACTIONS.glob("*/action.yml")):
        for steps in _step_lists(path):
            for step in steps:
                if not step.get("uses", "").startswith("actions/cache/"):
                    continue
                settings = step.get("with", {})
                key = settings.get("key", "")
                if key.startswith("LeanDependencies-v1-"):
                    category = "dependencies"
                    # One archive per refresh under the pin. A restore names a
                    # key that never exists, so the newest archive under the
                    # pin matches by prefix, and then the pin itself, which is
                    # the key of archives saved before the refresh existed.
                    assert key.startswith(DEPENDENCY_PIN), path
                    identity = DEPENDENCY_PIN
                    suffix = key[len(DEPENDENCY_PIN) :]
                    looks_up = settings.get("lookup-only") is True
                    if (
                        step["uses"].startswith("actions/cache/restore@")
                        and not looks_up
                    ):
                        assert suffix == "-", path
                        assert settings["restore-keys"].strip() == DEPENDENCY_PIN, path
                    else:
                        assert suffix == DEPENDENCY_ARCHIVE_SUFFIX, path
                        assert "restore-keys" not in settings, path
                elif key.startswith("LeanPoolBuild-"):
                    category = (
                        "image" if key.startswith("LeanPoolBuild-v2-") else "archive"
                    )
                    identity = key.rsplit("-${{", 1)[0] + "-"
                    if "restore-keys" in settings:
                        assert settings["restore-keys"].strip() == identity
                else:
                    continue
                paths = tuple(settings["path"].strip().splitlines())
                contract = (identity, paths)
                assert contracts.setdefault(category, contract) == contract, path
                if step["uses"].startswith("actions/cache/save@"):
                    producers[category] = True
    assert set(contracts) == {"dependencies", "image", "archive"}
    # Archives of the format before the image are only read.
    assert set(producers) == {"dependencies", "image"}
    assert contracts["dependencies"][1] == ("~/.elan", ".lake/packages")
    assert contracts["image"][1] == ("${{ runner.temp }}/pool-build-image",)
    assert contracts["archive"][1] == (".lake/build",)
    pins = contracts["image"][0].removeprefix("LeanPoolBuild-v2-")
    assert contracts["archive"][0] == f"LeanPoolBuild-v1-{pins}"


def test_pool_build_image_is_mounted_like_the_filesystem_it_replaces() -> None:
    """The image takes the file and the options of the filesystem a job starts with."""
    mount = (ACTIONS / "restore-pool-build/mount.sh").read_text()
    for line in (
        'image="$RUNNER_TEMP/lean-pool-lake.btrfs"',
        'truncate -s 100G "$image"',
        'device=$(sudo losetup --find --show --direct-io=on "$image")',
        'sudo mount -o compress-force=zstd:1,noatime,discard=async "$device" "$lake"',
    ):
        assert line in COMPRESSION_SCRIPT and line in mount, line


def test_a_pool_build_is_found_only_while_its_image_exists() -> None:
    """A deleted image must read as no build, not as one that cannot be fetched."""
    action = yaml.safe_load((ACTIONS / "restore-pool-build/action.yml").read_text())
    pointer, image, download, archive = action["runs"]["steps"]
    found = "steps.image.outputs.artifact"
    assert "if" not in pointer
    assert image["if"] == "steps.pointer.outputs.cache-matched-key != ''"
    assert download["if"] == f"inputs.lookup-only != 'true' && {found} != ''"
    assert archive["if"] == f"{found} == ''"
    outputs = {name: output["value"] for name, output in action["outputs"].items()}
    # An archive of the same build must not stop main from saving its first image.
    assert outputs.pop("image-hit") == (
        f"${{{{ {found} != '' && steps.pointer.outputs.cache-hit == 'true' }}}}"
    )
    for name, value in outputs.items():
        assert value == (
            f"${{{{ {found} != '' && steps.pointer.outputs.{name} "
            f"|| steps.archive.outputs.{name} }}}}"
        )


def test_main_saves_every_pool_build_that_has_no_image() -> None:
    """Whatever else was restored, and only after the dependencies are gone."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    for name in ("build", "finalize"):
        steps = {step.get("name"): step for step in jobs[name]["steps"]}
        for step in (
            steps["Remove Lean dependencies before saving the pool build"],
            steps["Save pool build"],
        ):
            assert "steps.cache.outputs.image-hit != 'true'" in step["if"]
            assert "cache-hit" not in step["if"]


def test_saved_pool_build_image_can_be_fetched_and_pruned() -> None:
    """Ranges need an uncompressed file, and pruning finds it under the cache key."""
    steps = {
        step["name"]: step
        for step in _step_lists(ACTIONS / "save-pool-build/action.yml")[0]
    }
    upload = steps["Upload the pool build image"]["with"]
    assert upload["compression-level"] == 0
    assert upload["if-no-files-found"] == "error"
    pointer = steps["Save the name of the pool build image"]["with"]
    assert upload["name"] == pointer["key"]
    assert upload["name"].startswith(ARTIFACT_PREFIX)
    assert list(steps)[-1] == "Verify that the pool build was saved"


def test_jobs_that_download_the_pool_build_may_read_artifacts() -> None:
    """Without the permission GitHub refuses the download."""
    checked = 0
    for path in WORKFLOWS.glob("*.yml"):
        workflow = yaml.safe_load(path.read_text())
        for name, job in workflow.get("jobs", {}).items():
            if not any(
                step.get("uses") == "./.github/actions/restore-pool-build"
                or "restore-pool-build/fetch.py" in step.get("run", "")
                or "action=.github/actions/restore-pool-build" in step.get("run", "")
                for step in job.get("steps", [])
            ):
                continue
            permissions = job.get("permissions", workflow.get("permissions"))
            assert permissions.get("actions") in ("read", "write"), (path.name, name)
            checked += 1
    assert checked >= 9


def test_proof_profile_restores_the_pool_build_like_the_shared_action() -> None:
    """Those jobs check out revisions that may predate the action, so they copy it."""
    shared = {
        step.get("id"): step
        for step in _step_lists(ACTIONS / "restore-pool-build/action.yml")[0]
    }
    jobs = yaml.safe_load((WORKFLOWS / "proof-profile.yml").read_text())["jobs"]
    for name in ("measure", "absolute"):
        steps = {step.get("name"): step for step in jobs[name]["steps"]}
        archive = steps["Restore the pool build archive"]
        for copy, identifier in (
            (steps["Look up the pool build image"], "pointer"),
            (archive, "archive"),
        ):
            original = shared[identifier]
            assert copy["uses"] == original["uses"]
            for setting in ("path", "restore-keys"):
                assert copy["with"][setting] == original["with"][setting]
        download = steps["Download and mount the pool build image"]
        assert download["if"] == "steps.pool-pointer.outputs.cache-matched-key != ''"
        assert '"origin/main:$action/$script"' in download["run"]
        assert archive["if"] == "steps.pool-image.outputs.artifact == ''"
    # Both measure the same revision, so they restore the same build.
    assert (
        jobs["measure"]["steps"][3:6] == jobs["absolute"]["steps"][3:6]
        and jobs["measure"]["steps"][3]["name"] == "Look up the pool build image"
    )


@pytest.mark.parametrize("exists", [True, False])
def test_proof_profile_mounts_only_an_image_that_exists(
    tmp_path: Path, exists: bool
) -> None:
    """A deleted image leaves the disk alone, so the archive can be restored."""
    jobs = yaml.safe_load((WORKFLOWS / "proof-profile.yml").read_text())["jobs"]
    (step,) = [
        step
        for step in jobs["measure"]["steps"]
        if step.get("name") == "Download and mount the pool build image"
    ]
    action = tmp_path / ".github/actions/restore-pool-build"
    action.mkdir(parents=True)
    (action / "fetch.py").write_text(
        "import sys\n"
        "if sys.argv[1] == 'find':\n"
        f"    print('artifact={'7' if exists else ''}')\n"
        "else:\n"
        "    open('fetched', 'w').write(' '.join(sys.argv[2:]))\n"
    )
    (action / "mount.sh").write_text("touch mounted\n")
    output = tmp_path / "output"
    subprocess.run(
        ["bash", "-e", "-c", step["run"]],
        cwd=tmp_path,
        env={**os.environ, "RUNNER_TEMP": str(tmp_path), "GITHUB_OUTPUT": str(output)},
        check=True,
    )
    assert output.read_text() == f"artifact={'7' if exists else ''}\n"
    assert (tmp_path / "mounted").exists() == exists
    if exists:
        fetched = (tmp_path / "fetched").read_text()
        assert fetched == f"7 {tmp_path}/lean-pool-build.btrfs"


def test_documentation_publishing_is_dispatched_and_independent() -> None:
    """PRs retain preflight while generation runs only when it is dispatched."""
    preflight = yaml.safe_load((WORKFLOWS / "docs.yml").read_text())
    assert set(preflight.get("on", preflight.get(True))) == {
        "pull_request",
        "merge_group",
    }
    assert set(preflight["jobs"]) == {"scope", "preflight"}
    assert preflight["jobs"]["preflight"]["name"] == "Documentation preflight"
    publishing = yaml.safe_load((WORKFLOWS / "docs-publish.yml").read_text())
    # The automation VM's timer is the daily clock: GitHub started this
    # repository's own schedule up to 20 hours late, after the announcement job
    # had read the site. A schedule here would add a second, late run each day.
    assert set(publishing.get("on", publishing.get(True))) == {"workflow_dispatch"}
    assert publishing["concurrency"]["cancel-in-progress"] is False
    assert publishing["jobs"]["build"]["needs"] == ["prepare", "analysis_complete"]
    stages = yaml.safe_load((WORKFLOWS / "docs-build.yml").read_text())
    assert stages["env"]["DOCGEN_LOCAL_MODULE_ROOTS"] == "LeanPool"
    assert "TauCeti=" in stages["env"]["DOCGEN_DEPS_DOCS_URLS"]
    steps = stages["jobs"]["build"]["steps"]
    names = [step.get("name") for step in steps]
    assert names.index("Save completed analysis batches") > names.index(
        "Analyze a bounded batch"
    )
    assert names.index("Render and validate the complete local API") > names.index(
        "Save completed analysis batches"
    )
    checkpoint = next(step for step in steps if step.get("id") == "docs-cache")
    *_, fallback = checkpoint["with"]["restore-keys"].splitlines()
    assert "lakefile.toml'" not in fallback.replace("docbuild/lakefile.toml", "")
    assert "lean-toolchain" in fallback
    assert "lake-manifest.json" in fallback


def test_documentation_analysis_stages_form_one_chain() -> None:
    """Each stage resumes the one before it, and rendering waits for the last.

    A stage analyzes about 15,000 modules. The cold analysis of 2026-12-03
    needed all four stages there were for 55,778 modules, and a day later the
    pool had 63,668.
    """
    jobs = yaml.safe_load((WORKFLOWS / "docs-publish.yml").read_text())["jobs"]
    stages = sorted(
        (name for name in jobs if re.fullmatch(r"analysis_\d+", name)),
        key=lambda name: int(name.removeprefix("analysis_")),
    )
    assert stages == [f"analysis_{number}" for number in range(1, len(stages) + 1)]
    assert len(stages) >= 8
    revision = "${{ needs.prepare.outputs.build_revision }}"

    def complete(stage: str) -> str:
        return f"${{{{ needs.{stage}.outputs.complete }}}}"

    for number, name in enumerate(stages, start=1):
        job = jobs[name]
        expected = {"phase": "analysis", "stage": str(number)}
        expected["build_revision"] = revision
        needs = ["prepare"]
        if number > 1:
            previous = stages[number - 2]
            needs.append(previous)
            expected["previous_complete"] = complete(previous)
        assert job["uses"] == "./.github/workflows/docs-build.yml", name
        assert job["needs"] == needs, name
        assert job["with"] == expected, name
    gate = jobs["analysis_complete"]
    assert gate["needs"] == stages[-1]
    (check,) = gate["steps"]
    assert check["env"] == {"COMPLETE": complete(stages[-1])}
    # The guide tells a maintainer when a run has used every stage.
    count = {8: "eight"}[len(stages)]
    guide = (WORKFLOWS.parents[1] / "docbuild/README.md").read_text()
    assert f"{count.capitalize()} sequential analysis stages" in guide
    assert f"If all {count} allowances are used" in guide


def test_single_and_sharded_builds_use_validation_cache() -> None:
    """Both execution paths validate before saving receipts and keep the same gate."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    assert jobs["gate"]["name"] == "Build project"
    contracts = []
    for job in ("projects", "build", "finalize"):
        steps = jobs[job]["steps"]
        names = [step.get("name") for step in steps]
        assert names.index("Restore project validation") < names.index("Lint")
        assert names.index("Repository quality checks") < names.index(
            "Save project validation"
        )
        restore = steps[names.index("Restore project validation")]
        save = steps[names.index("Save project validation")]
        assert restore["with"]["key"] == save["with"]["key"]
        assert (
            restore["with"]["path"]
            == save["with"]["path"]
            == ".lake/validation-cache/v1"
        )
        assert "if" not in save  # normal success guard, including PR updates
        contracts.append(restore["with"])
        assert "validation_cache lint" in steps[names.index("Lint")]["run"]
        assert "lint-style LeanPool" in steps[names.index("Text style lint")]["run"]
    assert contracts[0] == contracts[1] == contracts[2]


def test_changed_projects_run_every_check_without_the_pool_build() -> None:
    """The fast path narrows each Lean check to its projects and drops none."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    steps = {step.get("name"): step for step in jobs["projects"]["steps"]}
    assert not any(step.get("uses") == RESTORE_POOL for step in steps.values())
    for name in ("Build the affected projects", "Lint", "Repository quality checks"):
        assert steps[name]["env"]["PROJECTS"] == "${{ needs.plan.outputs.projects }}"
        assert "continue-on-error" not in steps[name]
        assert "if" not in steps[name]
    quality = steps["Repository quality checks"]["run"]
    assert "validation_cache quality --repo .. --units $PROJECTS" in quality
    assert "lean_pool.challenges --repo .. --units $PROJECTS" in quality
    assert "--static-only" not in quality
    # What the merge queue reuses from a pull request's successful run.
    uploads = {
        step["with"]["name"]
        for step in steps.values()
        if step.get("uses", "").startswith("actions/upload-artifact@")
    }
    assert uploads == {"lean-validation-receipts", "rebase-project-build"}


@pytest.mark.parametrize(
    ("mode", "jobs"),
    [
        ("skip", []),
        ("projects", ["PROJECTS_RESULT"]),
        ("single", ["BUILD_RESULT"]),
        ("rebase", ["REBASE_RESULT"]),
        ("sharded", ["SHARD_RESULT", "FINALIZE_RESULT"]),
    ],
)
def test_gate_passes_only_when_the_planned_jobs_do(mode: str, jobs: list[str]) -> None:
    """The protected check fails unless every job of the chosen mode succeeded."""
    workflow = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())
    gate = workflow["jobs"]["gate"]
    (check,) = gate["steps"]
    results = {name for name in check["env"] if name.endswith("_RESULT")}
    assert {name.removesuffix("_RESULT").lower() for name in results} == set(
        gate["needs"]
    )

    def passes(**changed: str) -> bool:
        environment = dict.fromkeys(results, "skipped") | {"PLAN_RESULT": "success"}
        environment |= dict.fromkeys(jobs, "success") | {"MODE": mode} | changed
        process = subprocess.run(
            ["bash", "-c", check["run"]],
            env={**os.environ, **environment},
            capture_output=True,
        )
        return process.returncode == 0

    assert passes()
    assert not passes(MODE="unknown")
    for name in ["PLAN_RESULT", *jobs]:
        for result in ("failure", "cancelled", "skipped"):
            assert not passes(**{name: result}), (name, result)


def test_main_runs_whenever_something_its_lean_jobs_read_changes() -> None:
    """A merge that changes a checker, an action or a module must run CI on main.

    Otherwise main's saved passes go stale, and a fault in a step that only main
    takes, such as saving the pool build, stays hidden.
    """
    workflow = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())
    patterns = workflow.get("on", workflow.get(True))["push"]["paths"]

    def covered(name: str) -> bool:
        folder = name.rpartition("/")[0]
        return any(
            name == pattern
            or (pattern.endswith("/**") and name.startswith(pattern[:-2]))
            or (pattern == f"{folder}/*.py" and name.endswith(".py"))
            for pattern in patterns
        )

    root = WORKFLOWS.parents[1]
    planner = runpy.run_path(str(root / "scripts/ci/plan-build-shards.py"))
    modules = [
        name
        for name in planner["lean_job_python"]()
        if name.startswith("python/lean_pool/") and (root / name).is_file()
    ]
    actions = [str(path.relative_to(root)) for path in ACTIONS.rglob("*.*")]
    assert "python/lean_pool/slim_setup.py" in modules
    assert ".github/actions/restore-pool-build/fetch.py" in actions
    inputs = [*GLOBAL_INPUTS, *modules, *actions]
    assert [name for name in inputs if not covered(name)] == []


def test_shards_validate_their_projects_and_assembly_decides() -> None:
    """Shard validation only hands passes on; it can never fail or pass the run."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    steps = jobs["shard"]["steps"]
    names = [step.get("name") for step in steps]
    validate = steps[names.index("Lint and audit this shard's projects")]
    assert "lean_pool.shard_validation --repo .. --units $PROJECTS" in validate["run"]
    assert validate["continue-on-error"] is True
    assert names.index("Upload build outputs") < names.index(
        "Lint and audit this shard's projects"
    )
    upload = steps[names.index("Upload validation passes")]
    assert upload["with"]["name"] == "ci-validation-${{ matrix.shard }}"
    assert upload["continue-on-error"] is True
    assert not any(
        step.get("uses", "").startswith("actions/cache/save@") for step in steps
    )
    final = jobs["finalize"]["steps"]
    final_names = [step.get("name") for step in final]
    merge = final[final_names.index("Merge shard validation passes")]
    assert "validation_cache merge" in merge["run"]
    assert (
        final_names.index("Restore project validation")
        < final_names.index("Download shard validation passes")
        < final_names.index("Merge shard validation passes")
        < final_names.index("Lint")
        < final_names.index("Repository quality checks")
    )


def test_merge_queue_reports_all_required_gates_without_path_filtered_workflows() -> (
    None
):
    """A filtered-out workflow must never leave the protected queue waiting forever."""
    import json

    rules = json.loads((WORKFLOWS.parent / "merge-queue-ruleset.json").read_text())[
        "rules"
    ]
    required = {
        check["context"]
        for rule in rules
        if rule["type"] == "required_status_checks"
        for check in rule["parameters"]["required_status_checks"]
    }
    names = set()
    for filename in (
        "lean_action_ci.yml",
        "content-pr-guard.yml",
        "docs.yml",
        "python_ci.yml",
        "workflow_lint.yml",
        "exposition-verify.yml",
    ):
        workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
        events = workflow.get("on", workflow.get(True))
        assert "merge_group" in events
        if filename != "content-pr-guard.yml":
            assert "paths" not in events["pull_request"]
        names.update(job.get("name", key) for key, job in workflow["jobs"].items())
    assert required <= names
    queue = next(rule["parameters"] for rule in rules if rule["type"] == "merge_queue")
    assert queue["grouping_strategy"] == "ALLGREEN"
    assert queue["merge_method"] == "SQUASH"


def test_yaml_aware_recovery_has_a_declared_runtime_in_every_job() -> None:
    """Early planning and restore steps cannot depend on runner-global PyYAML."""
    modules = ("rebase_fastpath", "ci_pr_build", "queue_build")
    for filename in ("lean_action_ci.yml", "docs.yml", "exposition-verify.yml"):
        workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
        for job in workflow["jobs"].values():
            runtime_available = False
            for step in job["steps"]:
                if str(step.get("uses", "")).startswith("astral-sh/setup-uv@"):
                    runtime_available = True
                command = step.get("run", "")
                if any(f"-m lean_pool.{module}" in command for module in modules):
                    assert runtime_available, (filename, step)
                    assert "uv run --project python --locked python -m" in command
                    assert not any(
                        f"python3 -m lean_pool.{module}" in command
                        for module in modules
                    )


def test_uv_setup_names_its_files_once_the_pool_build_is_restored() -> None:
    """The action's default patterns walk the restored build for three minutes."""
    checked = 0
    for filename in ("lean_action_ci.yml", "docs-publish.yml", "exposition-verify.yml"):
        workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
        for job in workflow["jobs"].values():
            restored = False
            for step in job.get("steps", []):
                uses = str(step.get("uses", ""))
                settings = step.get("with", {})
                restored |= uses == RESTORE_POOL and not settings.get("lookup-only")
                if uses.startswith("astral-sh/setup-uv@") and restored:
                    checked += 1
                    assert settings["cache-dependency-glob"].split() == [
                        "python/pyproject.toml",
                        "python/uv.lock",
                    ], (filename, step)
    assert checked >= 4


def test_required_scoped_checks_fail_closed_when_classification_fails() -> None:
    """A broken classifier cannot turn a required validation into a passing skip."""
    for filename, names in (
        ("python_ci.yml", ("lint", "test")),
        ("exposition-verify.yml", ("verify",)),
        ("docs.yml", ("preflight",)),
        ("workflow_lint.yml", ("actionlint", "pinned-actions")),
    ):
        workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
        for name in names:
            job = workflow["jobs"][name]
            assert job["if"] == (
                "always() && (needs.scope.result != 'success' || "
                "needs.scope.outputs.applicable != 'false')"
            )
            guard = job["steps"][0]
            assert (
                guard["env"].items()
                >= {
                    "SCOPE_RESULT": "${{ needs.scope.result }}",
                    "APPLICABLE": "${{ needs.scope.outputs.applicable }}",
                }.items()
            )
            for result, applicable, accepted in (
                ("success", "true", True),
                ("failure", "true", False),
                ("failure", "", False),
                ("cancelled", "false", False),
                ("success", "", False),
            ):
                process = subprocess.run(
                    ["bash", "-e", "-c", guard["run"]],
                    env={
                        **os.environ,
                        "SCOPE_RESULT": result,
                        "APPLICABLE": applicable,
                        "BUILD_READY_RESULT": "success",
                        "EVENT": "pull_request",
                        "PREPARE_RESULT": "success",
                        "SHARDS": "2",
                        "COMPILE_RESULT": "success",
                    },
                    capture_output=True,
                )
                assert (process.returncode == 0) == accepted


def test_minimal_verifier_pr_has_an_explicit_project_build_producer(scope_repository):
    """Minimal verification overlays only the PR's projects and retains its gate."""
    lean = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    minimal = yaml.safe_load((WORKFLOWS / "exposition-verify.yml").read_text())["jobs"]
    assert "minimal_build" in lean["plan"]["outputs"]
    planning = next(step for step in lean["plan"]["steps"] if step.get("id") == "plan")
    classifier = minimal["scope"]["steps"][-1]["run"]
    # Producer scope must include precisely the consumer's heavy trigger paths.
    pattern = classifier.split("grep -Eq '")[1].split("'")[0]
    assert pattern in planning["run"]
    classification = (
        "minimal_build=false"
        + planning["run"]
        .split("minimal_build=false", 1)[1]
        .split("dependency_tests=true", 1)[0]
    )
    root, base = scope_repository
    changed = root / "changed-files.txt"
    output = root / "output.txt"
    for path, event, expected in (
        ("python/lean_pool/ci_artifacts.py", "pull_request", "true"),
        ("python/lean_pool/exposition/verify.py", "pull_request", "true"),
        ("scripts/exposition/extract-all.sh", "pull_request", "true"),
        (".github/workflows/exposition-verify.yml", "pull_request", "true"),
        ("LeanPool/projects/example.yaml", "pull_request", "false"),
        ("python/lean_pool/registry.py", "pull_request", "false"),
        ("python/lean_pool/exposition/verify.py", "merge_group", "false"),
    ):
        changed.write_text(path + "\n")
        output.write_text("")
        subprocess.run(
            ["bash", "-e", "-c", classification],
            cwd=root,
            env={
                **os.environ,
                "changed_files": str(changed),
                "GITHUB_OUTPUT": str(output),
                "EVENT_NAME": event,
                "RUNNER_TEMP": str(root),
                "BASE_SHA": base,
            },
            check=True,
        )
        assert output.read_text().strip() == f"minimal_build={expected}"
    for name in ("build", "finalize"):
        steps = {step.get("name"): step for step in lean[name]["steps"]}
        for producer in (
            "Package build for documentation",
            "Share build with documentation",
        ):
            assert "needs.plan.outputs.minimal_build == 'true'" in steps[producer]["if"]
            assert "github.event_name == 'pull_request'" in steps[producer]["if"]
        package = steps["Package build for documentation"]["run"]
        assert 'if [ "$BUILD_EVENT" = pull_request ]' in package
        assert 'pack --base "$BASE_SHA" --head "$HEAD_SHA"' in package
    steps = {step.get("name"): step for step in minimal["prepare"]["steps"]}
    reuse = steps["Reuse matching Lean CI build"]
    assert "github.event_name != 'pull_request'" not in reuse["if"]
    assert "--pull-request-artifact" in reuse["run"]
    assert "--wait-seconds 0" in reuse["run"]
    assert steps["Build pool"]["run"] == "~/.elan/bin/lake build LeanPool"
    steps = {step.get("name"): step for step in minimal["verify"]["steps"]}
    assert "--baseline 214" in steps["Verify minimal files"]["run"]


def test_shards_build_the_modules_that_the_plan_lists() -> None:
    """The plan alone knows a divided project's parts, and hands them over."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    plan = {step.get("name"): step for step in jobs["plan"]["steps"]}
    names = list(plan)
    assert "$RUNNER_TEMP/shard-modules" in plan["Plan the build"]["run"]
    handed = plan["Hand the shards their modules"]
    assert handed["if"] == "steps.plan.outputs.mode == 'sharded'"
    assert handed["with"]["if-no-files-found"] == "error"
    assert names.index("Plan the build") < names.index("Hand the shards their modules")
    # Dividing needs the imports: in every cold build, and in a dispatched run,
    # which builds the whole pool because it has no diff.
    parser = plan["Install the pinned Lean import parser"]
    assert "cache-matched-key == ''" in parser["if"]
    assert "github.event_name == 'workflow_dispatch'" in parser["if"]
    assert names.index("Check for a warm build cache") < names.index(
        "Install the pinned Lean import parser"
    )

    shard = {step.get("name"): step for step in jobs["shard"]["steps"]}
    taken = shard["Download this run's module lists"]
    assert taken["with"]["name"] == handed["with"]["name"]
    assert "continue-on-error" not in taken
    # The assembling job merges `ci-oleans-*` and `ci-validation-*` only.
    assert not handed["with"]["name"].startswith(("ci-oleans-", "ci-validation-"))
    validation = shard["Lint and audit this shard's projects"]
    assert "matrix.projects != ''" in validation["if"]
    assert validation["env"]["PROJECTS"] == "${{ matrix.projects }}"


def test_main_saves_the_build_times_that_the_plan_reads() -> None:
    """Every job that can build main's pool saves its times, and only for main."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    plan = {step.get("name"): step for step in jobs["plan"]["steps"]}
    restored = plan["Restore build times"]
    prefix = restored["with"]["restore-keys"].strip()
    assert restored["continue-on-error"] is True
    # Cache maintenance keeps only the newest of a family it knows.
    assert cache_family(prefix + "1-1") == prefix
    for job in ("build", "finalize"):
        steps = {step.get("name"): step for step in jobs[job]["steps"]}
        names = list(steps)
        for name in ("Collect build times", "Save build times"):
            assert "github.ref == 'refs/heads/main'" in steps[name]["if"]
            assert steps[name]["continue-on-error"] is True
        saved = steps["Save build times"]["with"]
        assert saved["path"] == restored["with"]["path"]
        assert saved["key"].startswith(prefix)
        # The run id makes each key new; a cache is never overwritten.
        assert "github.run_id" in saved["key"]
        assert names.index("Collect build times") < names.index("Save pool build")
    assert "Save build times" not in {s.get("name") for s in jobs["shard"]["steps"]}


def test_assembly_restores_projects_once_and_main_owns_full_cache():
    """Shards and assembly recover PR outputs before fresh shard files are applied."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    shard = [step.get("name") for step in jobs["shard"]["steps"]]
    # A shard compiles only what a later push edited, so it needs the PR's
    # earlier outputs (and their recorded build times) before it builds.
    assert shard.index(
        "Reuse compiled files from this PR's successful runs"
    ) < shard.index("Build this shard's projects")
    # The queue drops a group after 360 minutes, less than a cold pool needs, so
    # its shards take over what the queued PRs' green runs compiled.
    queued = jobs["shard"]["steps"][shard.index("Reuse successful queued PR builds")]
    assert "lean_pool.queue_build" in queued["run"]
    assert "--receipts" not in queued["run"]
    assert "github.event_name == 'merge_group'" in queued["if"]
    assert queued["continue-on-error"] is True
    assert shard.index("Reuse successful queued PR builds") < shard.index(
        "Build this shard's projects"
    )
    steps = jobs["finalize"]["steps"]
    names = [step.get("name") for step in steps]
    assert names.index(
        "Reuse compiled files from this PR's successful runs"
    ) < names.index("Download shard build outputs")
    assert names.index("Reuse successful queued PR builds") < names.index(
        "Build project"
    )
    for job in jobs.values():
        for step in job["steps"]:
            if step.get("uses", "").startswith("actions/cache/save@"):
                key = step["with"]["key"]
                if key.startswith(("LeanPoolBuild-", "LeanDependencies-")):
                    assert "github.ref == 'refs/heads/main'" in step["if"]


@pytest.mark.parametrize(
    ("workflow", "checkouts"),
    [
        ("content-pr-guard.yml", 1),
        ("docs.yml", 1),
        ("exposition-verify.yml", 1),
        ("lean_action_ci.yml", 6),
        ("python_ci.yml", 1),
    ],
)
def test_checks_fetch_the_history_of_their_own_commit_only(
    workflow: str, checkouts: int
) -> None:
    """Depth 0 fetches over a thousand branches, which takes twice as long."""
    jobs = yaml.safe_load((WORKFLOWS / workflow).read_text())["jobs"]
    depths = [
        step["with"]["fetch-depth"]
        for job in jobs.values()
        for step in job.get("steps", [])
        if "fetch-depth" in step.get("with", {})
    ]
    assert depths == [ALL_HISTORY] * checkouts


def test_that_history_is_complete_and_leads_back_to_main(tmp_path: Path) -> None:
    """The depth cuts nothing off, and a queue group still finds where main is."""
    origin, clone = tmp_path / "origin", tmp_path / "clone"

    def git(root: Path, *arguments: str) -> str:
        identity = ("-c", "user.name=T", "-c", "user.email=t@example.com")
        command = ["git", *identity, *arguments]
        return subprocess.check_output(command, cwd=root, text=True).strip()

    def commit(name: str) -> str:
        git(origin, "commit", "--quiet", "--allow-empty", "-m", name)
        return git(origin, "rev-parse", "HEAD")

    for root in (origin, clone):
        root.mkdir()
        git(root, "init", "--quiet", "--initial-branch=main")
    git(origin, "config", "uploadpack.allowAnySHA1InWant", "true")
    first, main = commit("first"), commit("second")
    git(origin, "checkout", "--quiet", "-b", "unrelated")
    unrelated = commit("unrelated")
    git(origin, "checkout", "--quiet", "-b", "queue", "main")
    ahead, group = commit("group ahead"), commit("group")
    git(origin, "checkout", "--quiet", "main")
    git(clone, "remote", "add", "origin", f"file://{origin}")
    git(
        clone,
        "fetch",
        "--quiet",
        "--no-tags",
        f"--depth={ALL_HISTORY}",
        "origin",
        group,
    )
    git(clone, "checkout", "--quiet", "--detach", group)
    assert git(clone, "rev-parse", "--is-shallow-repository") == "false"
    known = git(clone, "rev-list", "--all", "HEAD").splitlines()
    assert known == [group, ahead, main, first]
    assert unrelated not in known

    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    checkers = {step.get("id"): step for step in jobs["plan"]["steps"]}["checkers"]
    script = checkers["run"].split('echo "revision=$revision" >> "$GITHUB_OUTPUT"')[1]
    output = tmp_path / "output"
    subprocess.run(
        ["bash", "-euo", "pipefail", "-c", script],
        cwd=clone,
        env={
            "PATH": os.environ["PATH"],
            "BASE_SHA": ahead,
            "GITHUB_EVENT_NAME": "merge_group",
            "GITHUB_OUTPUT": str(output),
        },
        check=True,
    )
    assert output.read_text() == f"receipts_base={main}\n"


def test_queue_groups_hand_their_projects_from_pull_request_to_main() -> None:
    """A queue run reuses its PRs' files and results, and main those of the queue."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    steps = {step.get("name"): step for step in jobs["projects"]["steps"]}
    names = list(steps)
    queued = "github.event_name == 'merge_group'"
    for name, before in (
        ("Reuse successful queued PR builds", "Build the affected projects"),
        ("Reuse successful queued validation", "Lint"),
    ):
        assert queued in steps[name]["if"]
        assert names.index(name) < names.index(before)
    # Its base and head must be the queue group's, or main cannot find the build.
    package = steps["Package PR project build"]["env"]
    assert "merge_group.base_sha" in package["BASE_SHA"]
    assert "merge_group.head_sha" in package["HEAD_SHA"]
    plan = {step.get("name"): step for step in jobs["plan"]["steps"]}["Plan the build"]
    assert "lean_pool.main_status passed" in plan["run"]
    assert 'MAIN_PASSED="$main_passed"' in plan["run"]
    # Main starts from its last success. The planner counts the same results as the
    # jobs, or it would shard the pool for results that they then find.
    checkers = {step.get("id"): step for step in jobs["plan"]["steps"]}["checkers"]
    assert "lean_pool.main_status last-passed" in checkers["run"]
    for name, output in (
        ("plan", "steps.checkers"),
        ("build", "needs.plan"),
        ("finalize", "needs.plan"),
    ):
        steps = {step.get("name"): step for step in jobs[name]["steps"]}
        reuse = steps["Reuse successful queued validation"]
        assert "github.event_name == 'push'" in reuse["if"]
        assert reuse["env"]["BASE_SHA"] == f"${{{{ {output}.outputs.receipts_base }}}}"
        assert '--event "$BUILD_EVENT"' in reuse["run"]


def test_extraction_caches_survive_failure_and_retry_keys_can_advance():
    """Failed batches save verified siblings; immutable retry keys can gain work."""
    for workflow, job in (
        ("docs-publish.yml", "exposition"),
        ("exposition-verify.yml", "prepare"),
    ):
        steps = yaml.safe_load((WORKFLOWS / workflow).read_text())["jobs"][job]["steps"]
        names = {step.get("name"): step for step in steps}
        restored = names["Restore project extraction cache"]
        saved = names["Save project extraction cache"]
        assert saved["if"].startswith("always() &&")
        assert "steps.extraction-cache.outcome == 'success'" in saved["if"]
        assert (
            "${{ github.run_id }}-${{ github.run_attempt }}" in restored["with"]["key"]
        )
        assert "github.run_id" not in restored["with"]["restore-keys"]
        # Builder/UI/tests do not produce extraction records; their edits must
        # still verify minimal files without throwing away valid extraction.
        extraction_key = restored["with"]["key"]
        assert "scripts/exposition/**" not in extraction_key
        assert "scripts/exposition/build-minimal.mjs" not in extraction_key
        assert "scripts/exposition/Extract.lean" in extraction_key
        assert "scripts/exposition/extract-all.sh" in extraction_key


def test_minimal_build_wait_does_not_consume_verification_window() -> None:
    """A cold producer cannot use the verifier's six-hour execution allowance."""
    jobs = yaml.safe_load((WORKFLOWS / "exposition-verify.yml").read_text())["jobs"]
    assert jobs["prepare"]["needs"] == ["scope", "build-ready"]
    waiting = jobs["build-ready"]
    assert waiting["needs"] == "scope"
    assert "needs.scope.outputs.applicable == 'true'" in waiting["if"]
    assert "github.event_name == 'pull_request'" in waiting["if"]
    commands = [step.get("run", "") for step in waiting["steps"]]
    assert any("lean_pool.ci_artifacts wait" in command for command in commands)
    assert any("--wait-seconds 18000" in command for command in commands)
    assert not any(
        "lake build" in command or "extract-all" in command for command in commands
    )
    guard = jobs["verify"]["steps"][0]
    for event, result, accepted in (
        ("pull_request", "success", True),
        ("pull_request", "failure", False),
        ("pull_request", "cancelled", False),
        ("pull_request", "skipped", False),
        ("pull_request", "", False),
        ("merge_group", "skipped", True),
        ("merge_group", "failure", False),
        ("schedule", "skipped", True),
        ("schedule", "failure", False),
        ("workflow_dispatch", "skipped", True),
        ("workflow_dispatch", "failure", False),
    ):
        process = subprocess.run(
            ["bash", "-e", "-c", guard["run"]],
            env={
                **os.environ,
                "SCOPE_RESULT": "success",
                "APPLICABLE": "true",
                "BUILD_READY_RESULT": result,
                "EVENT": event,
                "PREPARE_RESULT": "success",
                "SHARDS": "2",
                "COMPILE_RESULT": "success",
            },
            capture_output=True,
        )
        assert (process.returncode == 0) == accepted


@pytest.fixture
def scope_repository(tmp_path: Path) -> tuple[Path, str]:
    """Create a real diff for executing the workflow classifiers."""
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(
        ["git", "config", "core.quotePath", "true"], cwd=tmp_path, check=True
    )
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "--allow-empty",
            "-qm",
            "base",
        ],
        cwd=tmp_path,
        check=True,
    )
    base = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=tmp_path, text=True
    ).strip()
    return tmp_path, base


@pytest.mark.parametrize("event", ["pull_request", "merge_group"])
@pytest.mark.parametrize(
    "filename,changed,expected",
    [
        ("docs.yml", "LeanPool/Example/Proof.lean", False),
        ("docs.yml", "LeanPool/projects/example.yaml", False),
        ("docs.yml", "README.md", False),
        ("docs.yml", "docbuild/lakefile.toml", True),
        ("docs.yml", "python/lean_pool/documentation_search.py", True),
        ("docs.yml", "python/lean_pool/documents.py", False),
        ("docs.yml", "docbuild/名前.lean", True),
        ("docs.yml", "docbuild/line\nbreak.lean", True),
        ("docs.yml", "lean-toolchain", True),
        ("docs.yml", "lake-manifest.json", True),
        ("docs.yml", "python/lean_pool/exposition/generate.py", True),
        ("docs.yml", "python/lean_pool/documentation.py", True),
        ("docs.yml", "python/lean_pool/indexes.py", True),
        ("docs.yml", "scripts/exposition/extract-all.sh", True),
        ("docs.yml", ".github/workflows/docs.yml", True),
        ("workflow_lint.yml", "LeanPool/Example/Proof.lean", False),
        ("workflow_lint.yml", "python/lean_pool/ci_cache.py", False),
        ("workflow_lint.yml", ".github/workflows/cache-maintenance.yml", True),
        ("workflow_lint.yml", ".github/workflows/名前.yml", True),
        ("workflow_lint.yml", ".github/workflows/line\nbreak.yml", True),
    ],
)
def test_scoped_checks_classify_real_diffs(
    scope_repository, filename, changed, expected, event
) -> None:
    """Only relevant PR and queue changes allocate expensive validation jobs."""
    root, base = scope_repository
    path = root / changed
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("change\n")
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
    workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
    command = workflow["jobs"]["scope"]["steps"][-1]["run"]
    output = root / "output"
    subprocess.run(
        ["bash", "-e", "-c", command],
        cwd=root,
        check=True,
        env={**os.environ, "EVENT": event, "BASE": base, "GITHUB_OUTPUT": str(output)},
    )
    assert output.read_text().strip() == f"applicable={str(expected).lower()}"


@pytest.mark.parametrize("event", ["pull_request", "merge_group"])
@pytest.mark.parametrize(
    "filename,original",
    [
        ("docs.yml", "docbuild/lean-toolchain"),
        ("workflow_lint.yml", ".github/workflows/example.yml"),
    ],
)
def test_moving_files_out_of_scope_still_runs_validation(
    scope_repository, filename, original, event
):
    """Renaming a configuration outside its directory must validate its removal."""
    root, _ = scope_repository
    base = _move_scope_file(root, original)
    workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
    output = root / "output"
    subprocess.run(
        ["bash", "-e", "-c", workflow["jobs"]["scope"]["steps"][-1]["run"]],
        cwd=root,
        check=True,
        env={**os.environ, "EVENT": event, "BASE": base, "GITHUB_OUTPUT": str(output)},
    )
    assert output.read_text().strip() == "applicable=true"
    if filename == "docs.yml" and event == "pull_request":
        detection = next(
            step
            for step in workflow["jobs"]["preflight"]["steps"]
            if step.get("name") == "Detect README-only change"
        )
        output.write_text("")
        subprocess.run(
            ["bash", "-e", "-c", detection["run"]],
            cwd=root,
            check=True,
            env={
                **os.environ,
                "EVENT_NAME": event,
                "BASE_SHA": base,
                "HEAD_SHA": "HEAD",
                "GITHUB_OUTPUT": str(output),
            },
        )
        assert output.read_text().strip() == "readme_only=false"


def _scope_commit(root: Path) -> None:
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-qm",
            "configuration change",
        ],
        cwd=root,
        check=True,
    )


def _merge_into_newer_main(root: Path, stale_base: str, changed: str) -> None:
    """Merge a PR that changes one file into a main that changed the exposition."""
    subprocess.run(["git", "switch", "-qc", "contributor"], cwd=root, check=True)
    (root / changed).parent.mkdir(parents=True, exist_ok=True)
    (root / changed).write_text("The PR changes only this file.\n")
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    _scope_commit(root)
    subprocess.run(
        ["git", "switch", "-qc", "test-base", stale_base], cwd=root, check=True
    )
    exposition_file = root / "python/lean_pool/exposition/verify.py"
    exposition_file.parent.mkdir(parents=True, exist_ok=True)
    exposition_file.write_text("# Main added an exposition input.\n")
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    _scope_commit(root)
    identity = ["-c", "user.name=Test", "-c", "user.email=test@example.com"]
    subprocess.run(
        [*("git", *identity, "merge", "--no-ff", "-qm", "tested merge"), "contributor"],
        cwd=root,
        check=True,
    )


@pytest.mark.parametrize(
    ("changed", "tested_head", "applicable"),
    [
        ("CONTRIBUTING.md", "contributor", "false"),
        ("scripts/exposition/extract-all.sh", "contributor", "true"),
        # Without the PR's own merge commit, the event's base decides.
        ("CONTRIBUTING.md", "test-base^1", "true"),
    ],
)
def test_stale_event_base_does_not_add_mains_changes_to_the_pr(
    scope_repository, changed: str, tested_head: str, applicable: str
) -> None:
    """Exposition files that main changed after the event's base are not the PR's.

    Lean CI still publishes the build for them. It may publish one that nobody
    reads, but never lacks one that the verification waits for.
    """
    root, stale_base = scope_repository
    _merge_into_newer_main(root, stale_base, changed)
    output = root / "output"
    environment = {
        **os.environ,
        "EVENT": "pull_request",
        "EVENT_NAME": "pull_request",
        "BASE": stale_base,
        "BASE_SHA": stale_base,
        "PR_HEAD": subprocess.check_output(
            ["git", "rev-parse", tested_head], cwd=root, text=True
        ).strip(),
        "RUNNER_TEMP": str(root),
        "GITHUB_OUTPUT": str(output),
    }
    verify = yaml.safe_load((WORKFLOWS / "exposition-verify.yml").read_text())["jobs"]
    classifier = verify["scope"]["steps"][-1]
    assert classifier["env"]["PR_HEAD"] == "${{ github.event.pull_request.head.sha }}"
    subprocess.run(
        ["bash", "-e", "-c", classifier["run"]], cwd=root, env=environment, check=True
    )
    assert output.read_text().strip() == f"applicable={applicable}"
    output.write_text("")
    lean = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    planner = next(
        step["run"] for step in lean["plan"]["steps"] if step.get("id") == "plan"
    )
    subprocess.run(
        ["bash", "-c", planner.split("dependency_tests=true", 1)[0]],
        cwd=root,
        env=environment,
        check=True,
    )
    assert "minimal_build=true" in output.read_text().splitlines()
    if tested_head == "contributor":
        assert (root / "changed-files.txt").read_text().splitlines() == [changed]


@pytest.mark.parametrize(
    ("changed", "applicable"),
    [("CONTRIBUTING.md", "false"), ("python/lean_pool/exposition/x.py", "true")],
)
def test_merge_group_is_compared_with_its_own_base(
    scope_repository, changed: str, applicable: str
) -> None:
    """GitHub sets a merge group's base when it builds it, so it is never stale."""
    root, base = scope_repository
    (root / changed).parent.mkdir(parents=True, exist_ok=True)
    (root / changed).write_text("One squashed pull request.\n")
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    _scope_commit(root)
    output = root / "output"
    verify = yaml.safe_load((WORKFLOWS / "exposition-verify.yml").read_text())["jobs"]
    environment = {"EVENT": "merge_group", "BASE": base, "PR_HEAD": ""}
    subprocess.run(
        ["bash", "-e", "-c", verify["scope"]["steps"][-1]["run"]],
        cwd=root,
        env={**os.environ, **environment, "GITHUB_OUTPUT": str(output)},
        check=True,
    )
    assert output.read_text().strip() == f"applicable={applicable}"


def _move_scope_file(root: Path, original: str) -> str:
    path = root / original
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("original configuration\n")
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    _scope_commit(root)
    base = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=root, text=True
    ).strip()
    path.rename(root / "README.md")
    subprocess.run(["git", "add", "-A"], cwd=root, check=True)
    _scope_commit(root)
    return base


@pytest.mark.parametrize("event", ["pull_request", "merge_group", "push"])
def test_lean_planner_retains_removed_configuration_after_rename(
    scope_repository, event
):
    """A renamed toolchain remains a build and dependency-test input."""
    root, _ = scope_repository
    base = _move_scope_file(root, "lean-toolchain")
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    planning = next(step for step in jobs["plan"]["steps"] if step.get("id") == "plan")
    command = (
        'case "$EVENT_NAME" in'
        + planning["run"].split('case "$EVENT_NAME" in', 1)[1].split("esac", 1)[0]
        + "esac"
    )
    changed_files = root / "changed"
    subprocess.run(
        ["bash", "-e", "-c", command],
        cwd=root,
        check=True,
        env={
            **os.environ,
            "EVENT_NAME": event,
            "BASE_SHA": base,
            "BEFORE_SHA": base,
            "changed_files": str(changed_files),
        },
    )
    assert set(changed_files.read_text().splitlines()) == {
        "README.md",
        "lean-toolchain",
    }
    command = (
        "dependency_tests=true"
        + planning["run"].split("dependency_tests=true", 1)[1].split("cold=false", 1)[0]
    )
    output = root / "output"
    subprocess.run(
        ["bash", "-e", "-c", command],
        cwd=root,
        check=True,
        env={
            **os.environ,
            "changed_files": str(changed_files),
            "diff_available": "true",
            "FORCE_FULL": "false",
            "GITHUB_OUTPUT": str(output),
        },
    )
    assert output.read_text().strip() == "dependency_tests=true"


@pytest.mark.parametrize("filename", ["docs.yml", "workflow_lint.yml"])
def test_scoped_checks_do_not_skip_when_git_diff_fails(scope_repository, filename):
    """An unavailable base produces failure rather than a false skip decision."""
    root, _ = scope_repository
    workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
    command = workflow["jobs"]["scope"]["steps"][-1]["run"]
    output = root / "output"
    process = subprocess.run(
        ["bash", "-e", "-c", command],
        cwd=root,
        capture_output=True,
        env={
            **os.environ,
            "EVENT": "pull_request",
            "BASE": "missing-base",
            "GITHUB_OUTPUT": str(output),
        },
    )
    assert process.returncode != 0
    assert not output.exists()


@pytest.mark.parametrize("filename", ["docs.yml", "workflow_lint.yml"])
@pytest.mark.parametrize("event", ["push", "workflow_dispatch"])
def test_scoped_checks_run_for_main_and_manual_requests(tmp_path, filename, event):
    """Publishing and explicit requests retain validation without needing a diff."""
    workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
    command = workflow["jobs"]["scope"]["steps"][-1]["run"]
    output = tmp_path / "output"
    subprocess.run(
        ["bash", "-e", "-c", command],
        cwd=tmp_path,
        check=True,
        env={
            **os.environ,
            "EVENT": event,
            "BASE": "missing-base",
            "GITHUB_OUTPUT": str(output),
        },
    )
    assert output.read_text().strip() == "applicable=true"


@pytest.mark.parametrize("filename", ["docs.yml", "workflow_lint.yml"])
def test_scoped_checks_handle_large_diffs(tmp_path, filename):
    """An early match cannot become a false skip through a broken shell pipe."""
    commands = tmp_path / "commands"
    commands.mkdir()
    git = commands / "git"
    git.write_text('#!/bin/bash\ncat "$CHANGED_FILES"\n')
    git.chmod(0o755)
    changed_files = tmp_path / "changed"
    changed_files.write_text(
        ".github/workflows/docs.yml\n"
        + "LeanPool/Example/LongPath/Proof.lean\n" * 10000
    )
    workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
    command = workflow["jobs"]["scope"]["steps"][-1]["run"]
    output = tmp_path / "output"
    subprocess.run(
        ["bash", "-e", "-c", command],
        cwd=tmp_path,
        check=True,
        env={
            **os.environ,
            "PATH": f"{commands}:{os.environ['PATH']}",
            "EVENT": "pull_request",
            "BASE": "base",
            "CHANGED_FILES": str(changed_files),
            "GITHUB_OUTPUT": str(output),
        },
    )
    assert output.read_text().strip() == "applicable=true"


@pytest.mark.parametrize(
    "changed,diff_available,force_full,expected",
    [
        ("LeanPool/Example/Proof.lean", "true", "false", False),
        ("LeanPool/projects/example.yaml", "true", "false", False),
        ("lean-toolchain", "true", "false", True),
        ("lakefile.toml", "true", "false", True),
        ("lake-manifest.json", "true", "false", True),
        ("python/lean_pool/ci_pr_build.py", "true", "false", True),
        ("python/tests/test_ci_pr_build.py", "true", "false", True),
        ("python/lean_pool/quality.py", "true", "false", True),
        ("python/tests/test_axiom_audit_lean.py", "true", "false", True),
        ('"python/lean_pool/quoted.py"', "true", "false", True),
        ("scripts/ProjectIndexes.lean", "true", "false", True),
        ("scripts/exposition/Extract.lean", "true", "false", True),
        ("scripts/exposition/tests/EmbeddedNames.lean", "true", "false", True),
        (".github/workflows/lean_action_ci.yml", "true", "false", True),
        ("", "false", "false", True),
        ("LeanPool/Example/Proof.lean", "true", "true", True),
    ],
)
def test_dependency_tracking_tests_scope(
    tmp_path, changed, diff_available, force_full, expected
):
    """Dependency tracking is tested for tooling changes and unknown/manual scopes."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    planning = next(step for step in jobs["plan"]["steps"] if step.get("id") == "plan")
    command = (
        "dependency_tests=true"
        + planning["run"].split("dependency_tests=true", 1)[1].split("cold=false", 1)[0]
    )
    changed_files = tmp_path / "changed"
    changed_files.write_text(changed + "\n")
    output = tmp_path / "output"
    subprocess.run(
        ["bash", "-e", "-c", command],
        check=True,
        env={
            **os.environ,
            "changed_files": str(changed_files),
            "diff_available": diff_available,
            "FORCE_FULL": force_full,
            "GITHUB_OUTPUT": str(output),
        },
    )
    assert output.read_text().strip() == f"dependency_tests={str(expected).lower()}"
    for name in ("build", "finalize", "rebase"):
        tracking = next(
            step
            for step in jobs[name]["steps"]
            if step.get("name")
            == "Check compiled artifact dependency tracking with pinned Lean"
        )
        assert tracking["if"] == "needs.plan.outputs.dependency_tests == 'true'"


@pytest.mark.parametrize("job_name", ["build", "finalize", "rebase"])
def test_pinned_lean_ci_runs_compiled_axiom_audit(job_name: str) -> None:
    """The compiled axiom fixture must run rather than silently skip in CI."""
    jobs = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"]
    step = next(
        step
        for step in jobs[job_name]["steps"]
        if step.get("name")
        == "Check compiled artifact dependency tracking with pinned Lean"
    )
    assert step["env"]["LEAN_POOL_REQUIRE_TEST_TOOLCHAIN"] == "1"
    command = shlex.split(step["run"])
    assert "python/tests/test_axiom_audit_lean.py" in command
    assert command[command.index("-k") + 1] == (
        "test_lake_ or test_compiled_axiom_audit"
    )


def test_profiling_is_automatic_and_cache_pruning_follows_main_runs() -> None:
    """PRs get advisory profiles while cache pruning stays off the build path."""
    profiling = yaml.safe_load((WORKFLOWS / "proof-profile.yml").read_text())
    assert set(profiling.get("on", profiling.get(True))) == {
        "pull_request",
        "issue_comment",
        "workflow_dispatch",
    }
    maintenance = yaml.safe_load((WORKFLOWS / "cache-maintenance.yml").read_text())
    triggers = maintenance.get("on", maintenance.get(True))
    assert set(triggers) == {"workflow_run", "schedule", "workflow_dispatch"}
    # GitHub starts few scheduled runs, so the run that saves an 11 GB pool
    # build must itself start the pruning; the trigger names it by `name:`.
    build = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())
    assert triggers["workflow_run"] == {
        "workflows": [build["name"]],
        "types": ["completed"],
        "branches": ["main"],
    }
    assert "push" in build.get("on", build.get(True))
    assert maintenance["permissions"]["actions"] == "write"
    assert maintenance["concurrency"]["cancel-in-progress"] is False
    for filename in ("lean_action_ci.yml", "docs.yml"):
        workflow = yaml.safe_load((WORKFLOWS / filename).read_text())
        assert not any(
            "lean_pool.ci_cache prune" in step.get("run", "")
            for job in workflow["jobs"].values()
            for step in job["steps"]
        )


def test_cold_main_push_restores_the_merged_queue_build() -> None:
    """Cold queue builds publish the full archive that a cold main push restores."""
    workflow = (WORKFLOWS / "lean_action_ci.yml").read_text()
    jobs = yaml.safe_load(workflow)["jobs"]
    for name in ("build", "finalize"):
        steps = {step.get("name"): step for step in jobs[name]["steps"]}
        for producer in (
            "Package build for documentation",
            "Share build with documentation",
        ):
            condition = steps[producer]["if"]
            assert (
                "github.event_name == 'merge_group' && "
                "steps.cache.outputs.cache-matched-key == ''"
            ) in condition
    plan = next(
        step for step in jobs["plan"]["steps"] if step.get("name") == "Plan the build"
    )
    assert "ci_artifacts restore-queue" in plan["run"]
    assert '--check; then\n  plan=\'{"mode":"single"' in plan["run"]
    steps = jobs["build"]["steps"]
    names = [step.get("name") for step in steps]
    restore = steps[names.index("Restore the merge queue's full build")]
    assert restore["continue-on-error"] is True
    assert "ci_artifacts restore-queue" in restore["run"]
    assert "--check" not in restore["run"]
    assert names.index("Restore pool build") < names.index(
        "Restore the merge queue's full build"
    )
    assert names.index("Restore the merge queue's full build") < names.index(
        "Build project"
    )
    assert "needs.plan.outputs.queue_build == 'true'" in restore["if"]
    assert "queue_build=true" in plan["run"]
    assert jobs["plan"]["outputs"]["queue_build"]
    fallback = steps[
        names.index("Rebuild in shards when the queue build is unavailable")
    ]
    assert fallback["if"] == "steps.queue-full-build.outcome == 'failure'"
    assert "-f force_full=true" in fallback["run"]
    assert "exit 1" in fallback["run"]
    assert names.index("Restore the merge queue's full build") < names.index(
        "Rebuild in shards when the queue build is unavailable"
    )
    assert names.index(
        "Rebuild in shards when the queue build is unavailable"
    ) < names.index("Build project")
    overlay = steps[names.index("Reuse compiled projects from merged PRs")]
    assert "steps.queue-full-build.outcome != 'success'" in overlay["if"]


@pytest.mark.parametrize(
    ("listings", "status", "requests"),
    [
        (["1"], 0, 1),
        (["0", "0", "1"], 0, 3),
        (["unavailable", "1"], 0, 2),
        (["0"] * 6, 1, 6),
        (["unavailable"] * 6, 1, 6),
    ],
)
def test_pool_cache_check_asks_again_before_reporting_a_missing_cache(
    tmp_path: Path, listings: list[str], status: int, requests: int
) -> None:
    """The listing can trail the save; only a cache still unlisted fails the run."""
    check = _step_lists(ACTIONS / "save-pool-build/action.yml")[0][-1]
    tools = tmp_path / "bin"
    tools.mkdir()
    (tools / "gh").write_text(
        "#!/bin/sh\n"
        'count=$(($(cat "$REQUESTS" 2>/dev/null || echo 0) + 1))\n'
        'echo "$count" > "$REQUESTS"\n'
        'answer=$(sed -n "${count}p" "$LISTINGS")\n'
        '[ "$answer" = unavailable ] && exit 1\n'
        'echo "$answer"\n'
    )
    (tools / "sleep").write_text("#!/bin/sh\nexit 0\n")
    for tool in tools.iterdir():
        tool.chmod(0o755)
    (tmp_path / "listings").write_text("\n".join(listings) + "\n")
    result = subprocess.run(
        [
            "bash",
            "--noprofile",
            "--norc",
            "-eo",
            "pipefail",
            "-c",
            check["run"],
        ],
        env={
            "PATH": f"{tools}{os.pathsep}{os.environ['PATH']}",
            "KEY": "LeanPoolBuild-v2-Linux-pins-revision",
            "GITHUB_REPOSITORY": "owner/repo",
            "REQUESTS": str(tmp_path / "requests"),
            "LISTINGS": str(tmp_path / "listings"),
        },
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == status, result.stderr
    assert (tmp_path / "requests").read_text().strip() == str(requests)
    assert ("was not saved" in result.stdout) == (status == 1)


@pytest.mark.parametrize(
    ("job", "build"),
    [
        ("build", "Build project"),
        ("shard", "Build this shard's projects"),
        ("finalize", "Build project"),
    ],
)
def test_cold_jobs_fetch_tau_ceti_before_they_build(job: str, build: str) -> None:
    """Mathlib's cache lacks Tau Ceti, which would otherwise be compiled per job."""
    steps = yaml.safe_load((WORKFLOWS / "lean_action_ci.yml").read_text())["jobs"][job][
        "steps"
    ]
    names = [step.get("name") for step in steps]
    fetch = names.index("Fetch Tau Ceti's build")
    assert steps[fetch]["uses"] == "./.github/actions/fetch-tau-ceti"
    assert names.index("Install Mathlib cache") < fetch < names.index(build)


@pytest.mark.parametrize("published", [True, False])
def test_tau_ceti_fetch_configures_lake_only_when_a_build_is_published(
    tmp_path: Path, published: bool
) -> None:
    """A pin without a published build is compiled, and the step still passes."""
    action = yaml.safe_load((ACTIONS / "fetch-tau-ceti/action.yml").read_text())
    (step,) = action["runs"]["steps"]
    lake = tmp_path / ".elan/bin/lake"
    lake.parent.mkdir(parents=True)
    status = 0 if published else 1
    lake.write_text(
        '#!/bin/sh\necho "$LAKE_CACHE_DIR $*" > "$HOME/call"\n' + f"exit {status}\n"
    )
    lake.chmod(0o755)
    settings = tmp_path / "github-env"
    settings.touch()
    subprocess.run(
        ["bash", "-e", "-c", step["run"]],
        env={
            "PATH": os.environ["PATH"],
            "HOME": str(tmp_path),
            "RUNNER_TEMP": "/runner-temp",
            "GITHUB_ENV": str(settings),
        },
        check=True,
    )
    cache = "/runner-temp/lake-artifact-cache"
    call = (tmp_path / "call").read_text().strip()
    assert call == f"{cache} cache get --package=TauCeti --mappings-only"
    expected = [f"LAKE_CACHE_DIR={cache}", "LAKE_RESTORE_ARTIFACTS=true"]
    assert settings.read_text().splitlines() == (expected if published else [])
