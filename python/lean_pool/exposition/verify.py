"""Verify that minimal Lean files really compile.

Assembles a minimal file for every project card's ``main_declarations`` with
the same builder module the browser uses
(``scripts/exposition/build-minimal.mjs``), then compiles each with ``lean``
against the built dependencies. A file passes when ``lean`` exits zero and
reports nothing beyond ``declaration uses 'sorry'`` warnings.

The work is split so that several machines can compile (``MAX_SHARDS`` in
:mod:`lean_pool.exposition.minimal_shards`). From ``python/``, with a generated
site and LEAN_PATH set (or via ``lake env``)::

    uv run python -m lean_pool.exposition.verify prepare \
        --site <site-dir> --repo-root .. --out <work-dir>
    uv run python -m lean_pool.exposition.verify compile \
        --plan <work-dir>/plan.json --shard 01 --out <reports-dir>/01.json
    uv run python -m lean_pool.exposition.verify merge \
        --plan <work-dir>/plan.json --reports <reports-dir> \
        --repo-root .. --out <work-dir>

Compile every shard that ``prepare`` names, from the same directory: the plan
holds the files' paths as ``prepare`` was given them.
"""

from __future__ import annotations

import json
import logging
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import click

from lean_pool.exposition.minimal_compile import (
    COMPILE_TIMEOUT_SECONDS,
    compile_file,
)
from lean_pool.exposition.minimal_files import (
    TOOLCHAIN_ROOTS,
    Target,
    assemble,
    imported_modules,
    project_data,
    registered_targets,
    target_path,
)
from lean_pool.exposition.minimal_results import (
    load_results,
    result_keys,
    save_results,
)
from lean_pool.exposition.minimal_shards import (
    CoverageError,
    Plan,
    PlannedFile,
    assign_shards,
    estimated_seconds,
    job_matrix,
    join_reports,
    plan_files,
    reusable_results,
    run_report,
)

logger = logging.getLogger(__name__)

DIRECTORY = click.Path(file_okay=False, path_type=Path)
EXISTING_DIRECTORY = click.Path(exists=True, file_okay=False, path_type=Path)
FILE = click.Path(dir_okay=False, path_type=Path)
EXISTING_FILE = click.Path(exists=True, dir_okay=False, path_type=Path)


def preflight(lean_command: str, out_dir: Path) -> str | None:
    """Check that ``lean`` can see Mathlib; return an error message if it cannot.

    Without this, a missing LEAN_PATH makes every single target fail at
    ``import Mathlib`` and the report reads as a pipeline regression rather
    than a broken environment.
    """
    probe = out_dir / "_preflight.lean"
    probe.write_text("import Mathlib\n")
    try:
        result = subprocess.run(
            [lean_command, str(probe)],
            capture_output=True,
            text=True,
            timeout=COMPILE_TIMEOUT_SECONDS,
            check=False,
        )
    except (subprocess.TimeoutExpired, OSError) as error:
        return f"could not run `{lean_command}`: {error}"
    finally:
        probe.unlink(missing_ok=True)
    if result.returncode != 0:
        return (
            "`lean` cannot import Mathlib — LEAN_PATH is unset or wrong.\n"
            "Run under `lake env` from the repository root, e.g.\n"
            '  export LEAN_PATH="$(lake env printenv LEAN_PATH)"\n'
            f"lean said: {(result.stdout + result.stderr).strip()[:300]}"
        )
    return None


def assembled_targets(
    site_dir: Path, repo_root: Path
) -> tuple[list[Target], list[str]]:
    """List the targets that can be assembled, and the projects without data."""
    registered = registered_targets(repo_root)
    without_data = sorted(
        {
            target.project
            for target in registered
            if not project_data(site_dir, target.project).is_file()
        }
    )
    for project in without_data:
        logger.warning("no shard for project %s; skipping its targets", project)
    targets = [target for target in registered if target.project not in without_data]
    return targets, without_data


def prepare_plan(
    site_dir: Path,
    repo_root: Path,
    out_dir: Path,
    jobs: int,
    results: dict[str, dict],
    reuse: bool,
) -> Plan:
    """Assemble every file and split those without a known result into shards."""
    targets, without_data = assembled_targets(site_dir, repo_root)
    files = [
        (target, target_path(out_dir, index, target))
        for index, target in enumerate(targets)
    ]
    failures = assemble(repo_root, site_dir, files, jobs)
    keys = result_keys(repo_root, [path for _, path in files if path not in failures])
    planned = plan_files(files, failures, keys, results if reuse else {})
    for file in planned:
        if file.stage:
            # Only the files to compile are handed to the shards.
            Path(file.path).unlink(missing_ok=True)
    seconds = {
        (result["project"], result["name"]): result["seconds"]
        for result in results.values()
    }
    assign_shards(
        [
            (file, estimated_seconds(file, Path(file.path).stat().st_size, seconds))
            for file in planned
            if not file.stage
        ]
    )
    return Plan(planned, without_data)


def compile_files(files: list[PlannedFile], lean_command: str, jobs: int) -> list[dict]:
    """Compile files side by side, and keep their planned order in the results."""

    def compile_one(file: PlannedFile) -> dict:
        started = time.monotonic()
        compilation = compile_file(lean_command, Path(file.path))
        return {
            "project": file.project,
            "name": file.name,
            "path": file.path,
            "stage": compilation.stage,
            "message": compilation.message,
            "reusable": compilation.reusable,
            "seconds": round(time.monotonic() - started, 1),
        }

    with ThreadPoolExecutor(max_workers=jobs) as executor:
        return list(executor.map(compile_one, files))


def write_step_outputs(path: Path, plan: Plan) -> None:
    """Tell the workflow which compile jobs to start."""
    with path.open("a") as outputs:
        outputs.write(f"matrix={json.dumps(job_matrix(plan))}\n")
        outputs.write(f"shards={len(plan.shards)}\n")


def print_verdict(report: dict, baseline: int) -> bool:
    """List the failures and say whether enough files pass."""
    passed, total = report["passed"], report["total"]
    for failure in report["failures"]:
        click.echo(f"FAIL [{failure['stage']}] {failure['project']}/{failure['name']}")
    click.echo(f"passed {passed}/{total}")
    if passed == total:
        return True
    if baseline and passed >= baseline:
        click.echo(
            f"at or above the {baseline} baseline; {total - passed} still "
            "fail — see report.json"
        )
        if passed > baseline:
            click.echo(f"raise --baseline to {passed} to lock in the gain")
        return True
    if baseline:
        click.echo(f"REGRESSION: {passed} passing is below the {baseline} baseline")
    return False


@click.group()
def cli() -> None:
    """Assemble and compile minimal files for every main declaration."""
    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")


@cli.command()
@click.option(
    "--site",
    "site_dir",
    type=EXISTING_DIRECTORY,
    required=True,
    help="Generated exposition site directory (with data/projects/).",
)
@click.option(
    "--repo-root",
    "repo_root",
    type=EXISTING_DIRECTORY,
    required=True,
    help="Repository root (sources + scripts/exposition/).",
)
@click.option(
    "--out",
    "out_dir",
    type=DIRECTORY,
    required=True,
    help="Work directory for the assembled files and plan.json.",
)
@click.option("--jobs", default=3, show_default=True, help="Concurrent builders.")
@click.option(
    "--results", "results_path", type=FILE, help="Saved results of earlier runs."
)
@click.option(
    "--fresh",
    is_flag=True,
    help="Compile every file; saved results only predict how long each takes.",
)
@click.option(
    "--step-outputs", type=FILE, help="Append the job matrix to this GitHub file."
)
def prepare(
    site_dir: Path,
    repo_root: Path,
    out_dir: Path,
    jobs: int,
    results_path: Path | None,
    fresh: bool,
    step_outputs: Path | None,
) -> None:
    """Assemble the minimal files and plan which shard compiles which."""
    out_dir.mkdir(parents=True, exist_ok=True)
    results = load_results(results_path) if results_path else {}
    plan = prepare_plan(site_dir, repo_root, out_dir, jobs, results, not fresh)
    (out_dir / "plan.json").write_text(plan.to_json())
    if step_outputs:
        write_step_outputs(step_outputs, plan)
    remaining = sum(1 for file in plan.files if file.shard)
    click.echo(
        f"{len(plan.files)} minimal files: {remaining} to compile in "
        f"{len(plan.shards)} shards, the outcome of the others is known"
    )


@cli.command()
@click.option("--plan", "plan_path", type=EXISTING_FILE, required=True)
@click.option("--shard", required=True, help="Shard to read, as named in the plan.")
def imports(plan_path: Path, shard: str) -> None:
    """Print the modules that a shard needs built, one per line."""
    plan = Plan.from_json(plan_path.read_text())
    modules = {"Mathlib"}
    for file in plan.files:
        if file.shard == shard:
            modules.update(imported_modules(Path(file.path).read_text()))
    for module in sorted(modules):
        if module.split(".")[0] not in TOOLCHAIN_ROOTS:
            click.echo(module)


@cli.command("compile")
@click.option("--plan", "plan_path", type=EXISTING_FILE, required=True)
@click.option("--shard", required=True, help="Shard to compile, as named in the plan.")
@click.option("--out", "report_path", type=FILE, required=True, help="Report to write.")
@click.option("--jobs", default=3, show_default=True, help="Concurrent lean compiles.")
@click.option(
    "--lean", "lean_command", default="lean", show_default=True, help="lean binary."
)
def compile_shard(
    plan_path: Path, shard: str, report_path: Path, jobs: int, lean_command: str
) -> None:
    """Compile one shard's files; report every outcome, whatever it is."""
    plan = Plan.from_json(plan_path.read_text())
    files = [file for file in plan.files if file.shard == shard]
    if not files:
        raise click.ClickException(f"the plan has no shard {shard}")
    report_path.parent.mkdir(parents=True, exist_ok=True)
    environment_error = preflight(lean_command, report_path.parent)
    if environment_error:
        raise click.ClickException(environment_error)
    click.echo(f"compiling {len(files)} minimal files")
    results = compile_files(files, lean_command, jobs)
    report = {"shard": shard, "plan": plan.digest(), "results": results}
    report_path.write_text(json.dumps(report, indent=1))
    passed = sum(1 for result in results if result["stage"] == "pass")
    click.echo(f"passed {passed}/{len(files)}")


@cli.command()
@click.option("--plan", "plan_path", type=EXISTING_FILE, required=True)
@click.option(
    "--reports",
    "reports_dir",
    type=DIRECTORY,
    required=True,
    help="Directory with one report of each shard; absent if there was no shard.",
)
@click.option(
    "--repo-root",
    "repo_root",
    type=EXISTING_DIRECTORY,
    required=True,
    help="Repository root, for the registry that lists the targets.",
)
@click.option(
    "--out",
    "out_dir",
    type=DIRECTORY,
    required=True,
    help="Work directory for report.json.",
)
@click.option(
    "--results", "results_path", type=FILE, help="Save reusable results here."
)
@click.option(
    "--baseline",
    default=0,
    show_default=True,
    help="Minimum passing count to accept; 0 requires every target to pass.",
)
def merge(
    plan_path: Path,
    reports_dir: Path,
    repo_root: Path,
    out_dir: Path,
    results_path: Path | None,
    baseline: int,
) -> None:
    """Join the shards' reports into report.json and decide the check."""
    plan = Plan.from_json(plan_path.read_text())
    reports = [
        json.loads(path.read_text()) for path in sorted(reports_dir.glob("*.json"))
    ]
    try:
        join_reports(plan, reports, registered_targets(repo_root))
    except CoverageError as error:
        raise click.ClickException(f"incomplete verification:\n{error}") from error
    report = run_report(plan)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "report.json").write_text(json.dumps(report, indent=2))
    if results_path:
        save_results(results_path, reusable_results(plan))
    if not print_verdict(report, baseline):
        sys.exit(1)


if __name__ == "__main__":
    cli()
