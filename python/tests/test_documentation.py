"""Exercise bounded analysis, checkpoint recovery and publication boundaries."""

from __future__ import annotations

import json
import logging
import sqlite3
import subprocess
import sys
import threading
import time
from pathlib import Path

import pytest
import yaml

from lean_pool import documentation


@pytest.fixture
def repository(tmp_path: Path) -> Path:
    """Provide local modules with an import order different from their filenames."""
    (tmp_path / "LeanPool").mkdir()
    (tmp_path / "docbuild").mkdir()
    (tmp_path / "LeanPool.lean").write_text("module\n")
    (tmp_path / "LeanPool" / "A.lean").write_text(
        "module\nimport all LeanPool.Z\n"
        "/- public import LeanPool.A -/\n"
        'def text := "import LeanPool.A"\n'
    )
    (tmp_path / "LeanPool" / "Z.lean").write_text("module\n")
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        (tmp_path / name).write_text("pinned\n")
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (tmp_path / "docbuild" / name).write_text("pinned\n")
    for module, imports in (
        ("LeanPool", {}),
        ("LeanPool.A", {"LeanPool.Z": {}, "Mathlib.Logic.Basic": {}}),
        ("LeanPool.Z", {}),
    ):
        inventory(tmp_path, module, imports)
    return tmp_path


def inventory(root: Path, module: str, imports: dict) -> None:
    """Write Lake's transitive import inventory for one module."""
    path = root / documentation.IR / (module.replace(".", "/") + ".setup.json")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"name": module, "importArts": imports}))


def populate(build: Path, value: str = "previous", modules: tuple = ()) -> None:
    """Write a consistent SQLite database shaped like doc-gen's."""
    build.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(build / "api-docs.db") as connection:
        connection.execute("PRAGMA foreign_keys = ON")
        connection.execute("CREATE TABLE IF NOT EXISTS contents (value TEXT)")
        connection.execute("CREATE TABLE IF NOT EXISTS modules (name TEXT PRIMARY KEY)")
        connection.execute(
            "CREATE TABLE IF NOT EXISTS name_info (module_name TEXT NOT NULL, "
            "FOREIGN KEY (module_name) REFERENCES modules(name) ON DELETE CASCADE)"
        )
        connection.execute("DELETE FROM contents")
        connection.execute("INSERT INTO contents VALUES (?)", (value,))
        for name in modules:
            connection.execute("INSERT OR IGNORE INTO modules VALUES (?)", (name,))
            connection.execute("INSERT INTO name_info VALUES (?)", (name,))
    connection.close()


def compile_modules(
    root: Path,
    digest: str = "0",
    *modules: str,
    artifact: str = "olean",
    cache_hash: bool = True,
) -> None:
    """Write real artifact presence and optional Lake content-hash sidecars."""
    for module in modules or tuple(documentation.module_sources(root)):
        path = (
            root / documentation.COMPILED / (module.replace(".", "/") + f".{artifact}")
        )
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"compiled {digest}\n")
        cached = Path(f"{path}.hash")
        if cache_hash:
            cached.write_text(digest)
        else:
            cached.unlink(missing_ok=True)


class RecordingAnalyzer:
    """Stand in for doc-gen: record each module and store it in the database."""

    def __init__(self, root: Path, fail: str | None = None) -> None:
        """Analyze into the repository's checkpoint, failing on one chosen module."""
        self.build = root / "docbuild" / ".lake" / "build"
        self.fail = fail
        self.modules: list[str] = []
        self.running = self.peak = 0
        self.lock = threading.Lock()

    def analyze(self, module: str) -> None:
        """Count simultaneous analyses and commit the module's records."""
        with self.lock:
            self.modules.append(module)
            self.running += 1
            self.peak = max(self.peak, self.running)
        try:
            if module == self.fail:
                raise subprocess.CalledProcessError(1, ["doc-gen4", "single", module])
            time.sleep(0.01)
            with self.lock:
                populate(self.build, modules=(module,))
        finally:
            with self.lock:
                self.running -= 1


@pytest.fixture
def analyzer(repository: Path, monkeypatch) -> RecordingAnalyzer:
    """Replace Lake's preparation and doc-gen's analysis with a recorder."""
    recorder = RecordingAnalyzer(repository)
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    return recorder


def new_modules(analyzer: RecordingAnalyzer) -> list[str]:
    """Return and forget the modules analyzed since the previous call."""
    modules, analyzer.modules = sorted(analyzer.modules), []
    return modules


def write_fake_lake(tmp_path: Path, calls: Path) -> Path:
    """Write a Lake stand-in that records calls and provides a fake doc-gen."""
    tools = tmp_path / "tools"
    tools.mkdir()
    analyzer = tools / "doc-gen4"
    analyzer.write_text("#!/bin/sh\n")
    analyzer.chmod(0o755)
    lake = tmp_path / "lake"
    lake.write_text(
        f"#!{sys.executable}\n"
        "import json, os, sys\n"
        f"with open({str(calls)!r}, 'a') as stream:\n"
        "    stream.write(json.dumps([os.getcwd(), sys.argv[1:]]) + '\\n')\n"
        "if sys.argv[1] == 'query':\n"
        "    print('https://example.com/pool/blob/commit')\n"
        "if sys.argv[1] == 'env':\n"
        f"    os.environ['PATH'] = {str(tools)!r} + os.pathsep + os.environ['PATH']\n"
        "    os.environ['LEAN_PATH'] = 'compiled'\n"
        "    os.execvp(sys.argv[2], sys.argv[2:])\n"
    )
    lake.chmod(0o755)
    return lake


def test_import_order_ignores_comments_and_strings(repository: Path) -> None:
    """Read as imports, the commented and quoted self-imports would be a cycle."""
    modules = documentation.ordered_modules(repository)
    assert modules == ["LeanPool", "LeanPool.A", "LeanPool.Z"]
    assert documentation.external_modules(repository) == ["Init", "Lake", "Lean", "Std"]


def test_projects_are_listed_one_after_another(repository: Path) -> None:
    """A pool-wide depth order would finish every large project only at the end."""
    for project, depth in (("Deep", 3), ("Wide", 2)):
        (repository / "LeanPool" / project).mkdir()
        for level in range(depth):
            imported = f"import LeanPool.{project}.M{level - 1}\n" if level else ""
            (repository / "LeanPool" / project / f"M{level}.lean").write_text(
                f"module\n{imported}"
            )
    modules = documentation.ordered_modules(repository, {"Deep", "Wide"})
    assert modules == [
        "LeanPool.Deep.M0",
        "LeanPool.Deep.M1",
        "LeanPool.Deep.M2",
        "LeanPool.Wide.M0",
        "LeanPool.Wide.M1",
    ]


def test_cli_default_bounds_simultaneous_analyzers(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """A cold pool must finish without ever exceeding the fixed analyzer count."""
    for number in range(40):
        (repository / "LeanPool" / f"Independent{number}.lean").write_text("module\n")
    monkeypatch.setattr(
        sys, "argv", ["documentation", "batch", "--repo", str(repository)]
    )
    documentation.main()
    documentation.require_complete(repository)
    assert len(analyzer.modules) == len(set(analyzer.modules)) == 43
    assert 1 < analyzer.peak <= documentation.ANALYZERS


@pytest.mark.parametrize("workers", [1, 4])
def test_failed_analyzer_starts_no_further_work_and_fails_the_stage(
    repository: Path, monkeypatch, workers: int
) -> None:
    """An analysis error must surface, with no writer left running behind it."""
    for number in range(20):
        (repository / "LeanPool" / f"Independent{number}.lean").write_text("module\n")
    recorder = RecordingAnalyzer(repository, fail="LeanPool.Independent3")
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    with pytest.raises(subprocess.CalledProcessError):
        documentation.build_batches(repository, "lake", 60, 128, workers=workers)
    assert recorder.running == 0
    assert "LeanPool.Independent3" in recorder.modules
    if workers == 1:
        assert recorder.modules[-1] == "LeanPool.Independent3"
    assert len(recorder.modules) < 23
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)


def test_checkpoint_without_partial_records_is_still_reused(
    repository: Path, analyzer: RecordingAnalyzer
) -> None:
    """A checkpoint that only lists completed projects has no unfinished ones."""
    build = repository / "docbuild" / ".lake" / "build"
    populate(build, modules=tuple(documentation.module_sources(repository)))
    state = {
        "identity": documentation.input_identity(repository),
        "projects": documentation.project_fingerprints(repository),
    }
    (build / documentation.STATE).write_text(json.dumps(state) + "\n")
    assert documentation.build_batches(repository, "lake", 60, 128)
    assert analyzer.modules == []
    documentation.require_complete(repository)


def test_failed_reanalysis_rejects_reverted_completion(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """Committed replacement rows cannot retain the previous completion certificate."""
    paths = [repository / "LeanPool" / f"{name}.lean" for name in ("A", "Z")]
    original = [path.read_text() for path in paths]
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    for path, text in zip(paths, original, strict=True):
        path.write_text(text + "-- changed documentation\n")
    analyze = analyzer.analyze

    def replace(module: str) -> None:
        analyze(module)
        populate(analyzer.build, value="changed")

    monkeypatch.setattr(analyzer, "analyze", replace)
    analyzer.fail = "LeanPool.Z"
    with pytest.raises(subprocess.CalledProcessError):
        documentation.build_batches(repository, "lake", 60, 8, workers=1)
    with sqlite3.connect(analyzer.build / "api-docs.db") as connection:
        assert connection.execute("SELECT value FROM contents").fetchone() == (
            "changed",
        )
    for path, text in zip(paths, original, strict=True):
        path.write_text(text)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    analyzer.fail = None
    analyzer.modules.clear()
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    assert set(analyzer.modules) == {"LeanPool.A", "LeanPool.Z"}
    documentation.require_complete(repository)


def test_failed_preparation_invalidates_completion(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """A prerequisite can commit database rows before preparation fails."""
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)

    def fail_after_write(root: Path, lake: str) -> None:
        populate(analyzer.build, value="changed by prerequisite")
        raise RuntimeError("prerequisite failed after writing")

    monkeypatch.setattr(documentation, "prepare_analysis", fail_after_write)
    with pytest.raises(RuntimeError, match="prerequisite failed"):
        documentation.build_batches(repository, "lake", 60, 8, workers=1)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)


def test_failed_pruning_rejects_restored_modules(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """Restoring a removed source must not certify its pruned database rows."""
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    path = repository / "LeanPool" / "A.lean"
    original = path.read_text()
    path.unlink()

    def fail_after_pruning(root: Path, projects: set[str]) -> list[str]:
        raise RuntimeError("failed after pruning")

    monkeypatch.setattr(documentation, "ordered_modules", fail_after_pruning)
    with pytest.raises(RuntimeError, match="failed after pruning"):
        documentation.build_batches(repository, "lake", 60, 8, workers=1)
    with sqlite3.connect(analyzer.build / "api-docs.db") as connection:
        assert connection.execute(
            "SELECT COUNT(*) FROM modules WHERE name = 'LeanPool.A'"
        ).fetchone() == (0,)
    path.write_text(original)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)


def test_legacy_checkpoint_reanalyzes_possibly_replaced_rows(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """A pre-fix completion certificate may already disagree with its database."""
    current_version = documentation.STATE_VERSION
    monkeypatch.setattr(documentation, "STATE_VERSION", 2)
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    populate(analyzer.build, value="legacy replacement after failure")
    monkeypatch.setattr(documentation, "STATE_VERSION", current_version)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    analyzer.modules.clear()
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    assert set(analyzer.modules) == {"LeanPool", "LeanPool.A", "LeanPool.Z"}
    documentation.require_complete(repository)


def test_analyzer_runs_doc_gen_like_its_lake_facet(tmp_path: Path, caplog) -> None:
    """The direct command must match the facet's arguments and environment."""
    build = tmp_path / "docbuild" / ".lake" / "build"
    build.mkdir(parents=True)
    script = tmp_path / "doc-gen4"
    script.write_text(
        f"#!{sys.executable}\n"
        "import json, os, sys\n"
        "print('WARNING: noted')\n"
        "json.dump([sys.argv[1:], os.getcwd(), os.environ['LEAN_PATH']], "
        "open('seen.json', 'w'))\n"
        "sys.exit(int(os.environ['STATUS']))\n"
    )
    script.chmod(0o755)
    environment = {"LEAN_PATH": "compiled", "STATUS": "0"}
    analyzer = documentation.Analyzer(
        str(script), environment, build, "https://example.com/pool/blob/commit"
    )
    with caplog.at_level(logging.INFO):
        analyzer.analyze("LeanPool.Project.Module")
    assert json.loads((tmp_path / "docbuild" / "seen.json").read_text()) == [
        [
            "single",
            "--build",
            str(build),
            "LeanPool.Project.Module",
            "api-docs.db",
            "https://example.com/pool/blob/commit/LeanPool/Project/Module.lean",
        ],
        str(tmp_path / "docbuild"),
        "compiled",
    ]
    assert "LeanPool.Project.Module: WARNING: noted" in caplog.text
    environment["STATUS"] = "3"
    with pytest.raises(subprocess.CalledProcessError):
        analyzer.analyze("LeanPool.Project.Module")


def test_stuck_analyzer_is_stopped_and_named(tmp_path: Path, monkeypatch) -> None:
    """A hang must fail with its module instead of exhausting the whole job."""
    build = tmp_path / "docbuild" / ".lake" / "build"
    build.mkdir(parents=True)
    script = tmp_path / "doc-gen4"
    script.write_text(f"#!{sys.executable}\nimport time\ntime.sleep(60)\n")
    script.chmod(0o755)
    monkeypatch.setattr(documentation, "ANALYSIS_SECONDS", 0.2)
    analyzer = documentation.Analyzer(str(script), {}, build, "https://example.com")
    with pytest.raises(subprocess.TimeoutExpired, match="LeanPool.Stuck"):
        analyzer.analyze("LeanPool.Stuck")


def sleeping_doc_gen(tmp_path: Path, seconds: dict[str, float]) -> Path:
    """Write a doc-gen stand-in that sleeps for a time chosen by module."""
    script = tmp_path / "doc-gen4"
    script.write_text(
        f"#!{sys.executable}\nimport sys, time\ntime.sleep({seconds!r}[sys.argv[4]])\n"
    )
    script.chmod(0o755)
    return script


def test_analyzer_exhausting_memory_is_stopped_and_named(
    tmp_path: Path, monkeypatch
) -> None:
    """A runner that runs out of memory dies without a message or a checkpoint.

    On 2026-11-21 doc-gen passed 27 GiB on one module and the hosted runner was
    shut down after three and a half hours of analysis, none of it saved.
    """
    build = tmp_path / "docbuild" / ".lake" / "build"
    build.mkdir(parents=True)
    script = sleeping_doc_gen(tmp_path, {"LeanPool.Huge": 60})
    monkeypatch.setattr(documentation, "MEMORY_POLL_SECONDS", 0.05)
    monkeypatch.setattr(documentation, "free_memory", lambda: 2**30)
    monkeypatch.setattr(documentation, "process_memory", lambda pid: 14 * 2**30)
    analyzer = documentation.Analyzer(str(script), {}, build, "https://example.com")
    started = time.monotonic()
    with pytest.raises(
        documentation.AnalysisMemoryError,
        match=r"LeanPool\.Huge was stopped: it held 14\.0 GiB .* had 1\.0 GiB left",
    ):
        analyzer.analyze("LeanPool.Huge")
    assert time.monotonic() - started < 30
    assert documentation._RUNNING == {}


def test_only_the_largest_analyzer_stops_under_a_shortage(
    tmp_path: Path, monkeypatch
) -> None:
    """The other analyzers finish their modules, and the error names them."""
    build = tmp_path / "docbuild" / ".lake" / "build"
    build.mkdir(parents=True)
    script = sleeping_doc_gen(tmp_path, {"LeanPool.Huge": 60, "LeanPool.Small": 1})
    monkeypatch.setattr(documentation, "MEMORY_POLL_SECONDS", 0.05)
    sizes = {"LeanPool.Huge": 13 * 2**30, "LeanPool.Small": 2**28}

    def held(pid: int) -> int | None:
        module = documentation._RUNNING.get(pid)
        return sizes[module] if module else None

    def free() -> int:
        # The shortage lasts while both run, and ends with the large analyzer.
        both = len(documentation._RUNNING) == 2
        huge = "LeanPool.Huge" in documentation._RUNNING.values()
        return 2**29 if both and huge else 8 * 2**30

    monkeypatch.setattr(documentation, "process_memory", held)
    monkeypatch.setattr(documentation, "free_memory", free)
    analyzer = documentation.Analyzer(str(script), {}, build, "https://example.com")
    outcome: dict[str, BaseException | None] = {}

    def run(module: str) -> None:
        try:
            analyzer.analyze(module)
            outcome[module] = None
        except BaseException as error:
            outcome[module] = error

    threads = [threading.Thread(target=run, args=(module,)) for module in sizes]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout=30)
    assert outcome["LeanPool.Small"] is None
    assert isinstance(outcome["LeanPool.Huge"], documentation.AnalysisMemoryError)
    assert "other analyzers: LeanPool.Small 0.2 GiB" in str(outcome["LeanPool.Huge"])


def test_analyzer_does_not_act_on_a_reading_older_than_another_stop(
    tmp_path: Path, monkeypatch
) -> None:
    """A stale "memory is low" must not stop a second, healthy analyzer.

    The small analyzer reads the low figure and is slow to decide. Meanwhile
    the large one would stop and leave the list, and the small one, deciding
    on its old reading, would find itself the largest and stop as well.
    """
    build = tmp_path / "docbuild" / ".lake" / "build"
    build.mkdir(parents=True)
    script = sleeping_doc_gen(tmp_path, {"LeanPool.Huge": 60, "LeanPool.Small": 2})
    monkeypatch.setattr(documentation, "MEMORY_POLL_SECONDS", 0.05)
    sizes = {"LeanPool.Huge": 13 * 2**30, "LeanPool.Small": 2**28}

    def held(pid: int) -> int | None:
        module = documentation._RUNNING.get(pid)
        return sizes[module] if module else None

    def free() -> int:
        low = "LeanPool.Huge" in documentation._RUNNING.values()
        if low and threading.current_thread().name == "LeanPool.Small":
            time.sleep(0.5)
        return 2**29 if low else 8 * 2**30

    monkeypatch.setattr(documentation, "process_memory", held)
    monkeypatch.setattr(documentation, "free_memory", free)
    analyzer = documentation.Analyzer(str(script), {}, build, "https://example.com")
    outcome: dict[str, BaseException | None] = {}

    def run(module: str) -> None:
        try:
            analyzer.analyze(module)
            outcome[module] = None
        except BaseException as error:
            outcome[module] = error

    threads = [
        threading.Thread(target=run, args=(module,), name=module) for module in sizes
    ]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout=30)
    assert isinstance(outcome["LeanPool.Huge"], documentation.AnalysisMemoryError)
    assert outcome["LeanPool.Small"] is None


def test_memory_polling_keeps_output_larger_than_a_pipe(
    tmp_path: Path, monkeypatch, caplog
) -> None:
    """Polling must not lose or block on what doc-gen prints between two looks."""
    build = tmp_path / "docbuild" / ".lake" / "build"
    build.mkdir(parents=True)
    script = tmp_path / "doc-gen4"
    script.write_text(
        f"#!{sys.executable}\n"
        "import sys, time\n"
        "print('first ' + 'x' * 300000, flush=True)\n"
        "time.sleep(0.3)\n"
        "print('last line')\n"
    )
    script.chmod(0o755)
    monkeypatch.setattr(documentation, "MEMORY_POLL_SECONDS", 0.05)
    analyzer = documentation.Analyzer(str(script), {}, build, "https://example.com")
    with caplog.at_level(logging.INFO):
        analyzer.analyze("LeanPool.Verbose")
    assert "LeanPool.Verbose: first x" in caplog.text
    assert "x\nlast line" in caplog.text


def test_failed_stage_keeps_its_finished_batches_for_the_next_run(
    repository: Path, monkeypatch, tmp_path: Path
) -> None:
    """One module that cannot be analyzed must not cost the hours before it."""
    (repository / "LeanPool" / "Large").mkdir()
    for number in range(8):
        (repository / "LeanPool" / "Large" / f"M{number}.lean").write_text("module\n")
    failing = RecordingAnalyzer(repository, fail="LeanPool.Large.M6")
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: failing)
    output = tmp_path / "github-output"
    monkeypatch.setenv("GITHUB_OUTPUT", str(output))
    arguments = ["documentation", "batch", "--repo", str(repository)]
    monkeypatch.setattr(
        sys, "argv", [*arguments, "--batch-size", "2", "--workers", "1"]
    )
    with pytest.raises(subprocess.CalledProcessError):
        documentation.main()
    assert output.read_text() == "resumable=true\n"
    finished = [module for module in failing.modules if module != "LeanPool.Large.M6"]
    assert len(finished) >= 4
    working = RecordingAnalyzer(repository)
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: working)
    output.write_text("")
    documentation.main()
    assert output.read_text() == "complete=true\n"
    # Whole batches that finished before the failure are not analyzed again.
    assert len(working.modules) < len(failing.modules)
    assert "LeanPool.Large.M6" in working.modules
    documentation.require_complete(repository)


def test_stage_that_fails_before_analysis_replaces_no_checkpoint(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch, tmp_path: Path
) -> None:
    """Preparation may rewrite rows, so its failure leaves nothing worth saving."""
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)

    def fail(root: Path, lake: str) -> None:
        raise RuntimeError("prerequisite failed")

    monkeypatch.setattr(documentation, "prepare_analysis", fail)
    output = tmp_path / "github-output"
    monkeypatch.setenv("GITHUB_OUTPUT", str(output))
    monkeypatch.setattr(
        sys, "argv", ["documentation", "batch", "--repo", str(repository)]
    )
    with pytest.raises(RuntimeError, match="prerequisite failed"):
        documentation.main()
    assert output.read_text() == "resumable=false\n"


def test_failed_stage_saves_only_a_resumable_checkpoint() -> None:
    """The save step must follow the analysis's own word, never a cancelled job."""
    workflow = Path(__file__).resolve().parents[2] / ".github/workflows/docs-build.yml"
    steps = yaml.safe_load(workflow.read_text())["jobs"]["build"]["steps"]
    save = next(
        step for step in steps if step.get("name") == "Save completed analysis batches"
    )
    condition = save["if"]
    assert "!cancelled()" in condition
    assert "inputs.phase == 'analysis'" in condition
    assert "steps.analysis.outcome == 'success'" in condition
    assert "steps.analysis.outputs.resumable == 'true'" in condition
    assert "always()" not in condition


class UnanalyzableAnalyzer(RecordingAnalyzer):
    """Stand in for doc-gen failing on chosen modules the way a real run does."""

    def __init__(self, root: Path, errors: dict[str, BaseException]) -> None:
        """Raise the given error for each listed module."""
        super().__init__(root)
        self.errors = errors

    def analyze(self, module: str) -> None:
        """Record the attempt, then fail or commit the module's records."""
        if module in self.errors:
            with self.lock:
                self.modules.append(module)
            raise self.errors[module]
        super().analyze(module)


def exhausted(module: str, gibibytes: float) -> documentation.AnalysisMemoryError:
    """Build the error of an analyzer stopped while holding that much."""
    return documentation.AnalysisMemoryError(
        f"documentation analysis of {module} was stopped: it held {gibibytes} GiB",
        int(gibibytes * 2**30),
    )


def add_project(root: Path, name: str, modules: int) -> list[str]:
    """Add a project of independent modules and return their names."""
    (root / "LeanPool" / name).mkdir()
    for number in range(modules):
        (root / "LeanPool" / name / f"M{number}.lean").write_text("module\n")
    return [f"LeanPool.{name}.M{number}" for number in range(modules)]


def test_project_doc_gen_cannot_analyze_is_left_out_and_named(
    repository: Path, monkeypatch
) -> None:
    """One project's module must not keep every other project unpublished.

    FastDynamo, imported on 2026-11-20, has modules on which doc-gen allocates
    without end. Every later documentation run would have ended there.
    """
    add_project(repository, "Large", 6)
    add_project(repository, "Later", 3)
    recorder = UnanalyzableAnalyzer(
        repository, {"LeanPool.Large.M2": exhausted("LeanPool.Large.M2", 13.2)}
    )
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    assert documentation.build_batches(repository, "lake", 60, 2, workers=1)
    build = repository / "docbuild" / ".lake" / "build"
    state = json.loads((build / documentation.STATE).read_text())
    assert sorted(state["projects"]) == ["", "A", "Later", "Z"]
    assert state["partial"] == {}
    assert state["undocumented"]["Large"]["module"] == "LeanPool.Large.M2"
    assert "it held 13.2 GiB" in state["undocumented"]["Large"]["reason"]
    # No further module of the project was started.
    assert [name for name in recorder.modules if ".Large." in name] == [
        "LeanPool.Large.M0",
        "LeanPool.Large.M1",
        "LeanPool.Large.M2",
    ]
    documentation.require_complete(repository)
    # The next run does not try the unchanged project again ...
    recorder.modules.clear()
    assert documentation.build_batches(repository, "lake", 60, 2, workers=1)
    assert recorder.modules == []
    # ... and analyzes it again once its sources change.
    (repository / "LeanPool" / "Large" / "M2.lean").write_text("module\n-- repaired\n")
    recorder.errors.clear()
    assert documentation.build_batches(repository, "lake", 60, 2, workers=1)
    assert len([name for name in recorder.modules if ".Large." in name]) == 6
    state = json.loads((build / documentation.STATE).read_text())
    assert "undocumented" not in state
    assert "Large" in state["projects"]


def test_stuck_module_leaves_its_project_out(repository: Path, monkeypatch) -> None:
    """An analysis that never ends is the project's property as well."""
    add_project(repository, "Slow", 2)
    stuck = subprocess.TimeoutExpired(["doc-gen4", "single", "LeanPool.Slow.M0"], 1800)
    recorder = UnanalyzableAnalyzer(repository, {"LeanPool.Slow.M0": stuck})
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    build = repository / "docbuild" / ".lake" / "build"
    state = json.loads((build / documentation.STATE).read_text())
    assert state["undocumented"]["Slow"]["module"] == "LeanPool.Slow.M0"
    assert "1800 seconds" in state["undocumented"]["Slow"]["reason"]


def test_analyzer_stopped_as_a_bystander_fails_the_stage(
    repository: Path, monkeypatch
) -> None:
    """A small analyzer stopped in a shortage says nothing about its project."""
    add_project(repository, "Small", 2)
    recorder = UnanalyzableAnalyzer(
        repository, {"LeanPool.Small.M0": exhausted("LeanPool.Small.M0", 0.3)}
    )
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    with pytest.raises(documentation.AnalysisMemoryError, match="LeanPool.Small.M0"):
        documentation.build_batches(repository, "lake", 60, 8, workers=1)
    build = repository / "docbuild" / ".lake" / "build"
    assert "undocumented" not in json.loads((build / documentation.STATE).read_text())
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)


def test_many_unanalyzable_projects_fail_instead_of_emptying_the_site(
    repository: Path, monkeypatch
) -> None:
    """A broken doc-gen or runner must not publish a site without its projects."""
    errors = {}
    for number in range(documentation.MAX_UNDOCUMENTED_PROJECTS + 1):
        module = add_project(repository, f"Broken{number}", 1)[0]
        errors[module] = exhausted(module, 12.0)
    recorder = UnanalyzableAnalyzer(repository, errors)
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    with pytest.raises(RuntimeError, match="leaves out at most"):
        documentation.build_batches(repository, "lake", 60, 128, workers=1)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)


def test_site_has_no_page_of_a_project_left_out_and_reports_it(
    repository: Path, monkeypatch, tmp_path: Path, capsys
) -> None:
    """A partly analyzed project is not published, and the site says which."""
    modules = add_project(repository, "Large", 3)
    recorder = UnanalyzableAnalyzer(
        repository, {modules[2]: exhausted(modules[2], 13.2)}
    )
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    build = repository / "docbuild" / ".lake" / "build"
    left_out = documentation.undocumented_projects(repository)
    assert list(left_out) == ["Large"]
    # Rendering first removes the rows of the modules that were analyzed.
    kept = {
        name
        for name in documentation.module_sources(repository)
        if documentation.project_of(name) not in left_out
    }
    assert documentation.prune_modules(build, kept) == modules[:2]
    site = build / "doc"
    for name in ("index.html", *documentation.PARTS, "LeanPool.html"):
        (site / name).parent.mkdir(parents=True, exist_ok=True)
        (site / name).write_text("content")
    (site / "LeanPool").mkdir()
    for name in ("A", "Z"):
        (site / "LeanPool" / f"{name}.html").write_text("content")
    documentation.validate_site(repository)
    (site / "LeanPool" / "Large").mkdir()
    (site / "LeanPool" / "Large" / "M0.html").write_text("content")
    with pytest.raises(ValueError, match="pages of a project that was left out"):
        documentation.validate_site(repository)
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    documentation.report_undocumented(site, left_out)
    report = json.loads((site / "undocumented.json").read_text())
    assert report["Large"]["module"] == modules[2]
    assert "::warning::Project Large is not in this documentation" in (
        capsys.readouterr().out
    )
    assert "Project Large is not in this documentation" in summary.read_text()
    documentation.report_undocumented(site, {})
    assert json.loads((site / "undocumented.json").read_text()) == {}


def test_lake_prepares_every_input_before_direct_analysis(tmp_path: Path) -> None:
    """Lake must still compile the pool and doc-gen's prerequisites first."""
    (tmp_path / "docbuild").mkdir()
    calls = tmp_path / "calls.jsonl"
    lake = write_fake_lake(tmp_path, calls)
    analyzer = documentation.prepare_analysis(tmp_path, str(lake))
    recorded = [json.loads(line) for line in calls.read_text().splitlines()]
    docbuild = str(tmp_path / "docbuild")
    assert [(directory, command[:2]) for directory, command in recorded] == [
        (str(tmp_path), ["build", "LeanPool"]),
        (docbuild, ["build", "doc-gen4"]),
        (docbuild, ["query", "lean-pool/LeanPool:srcUri"]),
        (docbuild, ["env", sys.executable]),
    ]
    assert recorded[1][1][1:] == [
        "doc-gen4",
        "doc-gen4/bibPrepass",
        "doc-gen4/coreDocs",
    ]
    assert analyzer.executable == str(tmp_path / "tools" / "doc-gen4")
    assert analyzer.environment["LEAN_PATH"] == "compiled"
    assert analyzer.build == tmp_path / "docbuild" / ".lake" / "build"
    assert analyzer.sources == "https://example.com/pool/blob/commit"


def test_render_compiles_the_pool_before_checking_completeness(
    repository: Path,
) -> None:
    """Rendering must fingerprint the same compiled snapshot that analysis recorded."""
    calls = repository / "calls.jsonl"
    lake = write_fake_lake(repository, calls)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.render(repository, str(lake))
    assert [json.loads(line) for line in calls.read_text().splitlines()] == [
        [str(repository), ["build", "LeanPool"]]
    ]


def test_render_builds_uncached_dependencies(repository: Path) -> None:
    """Tau Ceti has no olean cache, so rendering must compile what it links to."""
    (repository / "LeanPool" / "Z.lean").write_text(
        "module\n"
        "public import TauCeti.LinearAlgebra.Dual.Rank\n"
        "import Mathlib.Logic.Basic\n"
    )
    assert documentation.compiled_dependencies(repository) == [
        "Mathlib.Logic.Basic",
        "TauCeti.LinearAlgebra.Dual.Rank",
    ]


def test_resume_reanalyzes_only_changed_projects(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """An edit sends its project and importers back; shared inputs reset all."""
    everything = ["LeanPool", "LeanPool.A", "LeanPool.Z"]
    assert documentation.build_batches(repository, "lake", 60, 2)
    assert new_modules(analyzer) == everything
    documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 2)
    assert new_modules(analyzer) == []
    (repository / "LeanPool" / "Z.lean").write_text("module\n-- changed\n")
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 2)
    assert new_modules(analyzer) == ["LeanPool.A", "LeanPool.Z"]
    documentation.require_complete(repository)
    monkeypatch.setenv("DOCGEN_DEPS_DOCS_URL", "https://example.com/new-docs")
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(analyzer) == everything


def test_modules_compiled_by_preparation_are_recorded_as_analyzed(
    repository: Path, monkeypatch
) -> None:
    """Lake may compile stale modules first; fingerprint what was then analyzed."""
    recorder = RecordingAnalyzer(repository)

    def prepare(root: Path, lake: str) -> RecordingAnalyzer:
        compile_modules(repository)
        return recorder

    monkeypatch.setattr(documentation, "prepare_analysis", prepare)
    assert documentation.build_batches(repository, "lake", 60, 3)
    documentation.require_complete(repository)
    assert len(new_modules(recorder)) == 3
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(recorder) == []


def test_option_edit_reuses_projects_with_unchanged_compiled_modules(
    repository: Path, analyzer: RecordingAnalyzer
) -> None:
    """Pool options reach pages only through compiled modules, so hash those instead."""
    compile_modules(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    new_modules(analyzer)
    (repository / "lakefile.toml").write_text("changed options\n")
    documentation.require_complete(repository)
    compile_modules(repository, "1", "LeanPool.A")
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(analyzer) == ["LeanPool.A"]


@pytest.mark.parametrize("contents", [None, "broken", '{"name": "LeanPool.Z"}'])
def test_missing_inventory_hashes_the_whole_pool(
    repository: Path, analyzer: RecordingAnalyzer, contents
) -> None:
    """Without Lake's import inventory, any pool edit re-analyzes the project."""
    path = repository / documentation.IR / "LeanPool/A.setup.json"
    if contents is None:
        path.unlink()
    else:
        path.write_text(contents)
    assert documentation.build_batches(repository, "lake", 60, 3)
    new_modules(analyzer)
    (repository / "LeanPool.lean").write_text("module\n-- changed\n")
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(analyzer) == ["LeanPool", "LeanPool.A"]


def challenge_project(root: Path) -> set[str]:
    """Add project P laid out like a pool project and return its modules.

    `Imports` leaves `Challenge` out, and only `Challenge` borrows `LeanPool.Z`.
    """
    (root / "LeanPool" / "P").mkdir()
    for name in ("P", "P/Imports", "P/Main", "P/Submission", "P/Challenge"):
        (root / "LeanPool" / f"{name}.lean").write_text("module\n")
    main = {"LeanPool.P.Main": {}}
    inventory(root, "LeanPool.P", main)
    inventory(
        root,
        "LeanPool.P.Imports",
        {"LeanPool.P": {}, "LeanPool.P.Submission": {}, **main},
    )
    inventory(root, "LeanPool.P.Main", {})
    inventory(root, "LeanPool.P.Submission", main)
    inventory(
        root,
        "LeanPool.P.Challenge",
        {"LeanPool.Z": {}, "LeanPoolLinters.Challenge": {}, **main},
    )
    return {
        module
        for module in documentation.module_sources(root)
        if documentation.project_of(module) == "P"
    }


def test_source_outside_the_aggregates_adds_its_own_imports(
    repository: Path, analyzer: RecordingAnalyzer, caplog
) -> None:
    """No aggregate imports `Challenge`; that must not tie a project to the pool.

    When it did, every project was analyzed again after any merge: the run of
    2026-12-10 reused 1 of 510 projects and analyzed 81,638 modules.
    """
    own = challenge_project(repository)
    modules = set(documentation.module_sources(repository))
    closure = documentation.local_closure(repository, "P", modules)
    assert closure == own | {"LeanPool.Z"}
    with caplog.at_level(logging.WARNING):
        assert documentation.build_batches(repository, "lake", 60, 8)
    assert "import inventory" not in caplog.text
    new_modules(analyzer)
    (repository / "LeanPool.lean").write_text("module\n-- changed\n")
    assert documentation.build_batches(repository, "lake", 60, 8)
    assert new_modules(analyzer) == ["LeanPool"]
    (repository / "LeanPool" / "Z.lean").write_text("module\n-- changed\n")
    assert documentation.build_batches(repository, "lake", 60, 8)
    assert new_modules(analyzer) == ["LeanPool.A", *sorted(own), "LeanPool.Z"]


def private_import_chain(root: Path) -> set[str]:
    """Model a public aggregate with private imports across two projects."""
    own = challenge_project(root)
    (root / "LeanPool/P/Imports.lean").write_text(
        "module\npublic import LeanPool.P.Main\n"
    )
    (root / "LeanPool/P/Main.lean").write_text("module\nimport LeanPool.Z\n")
    (root / "LeanPool/Z.lean").write_text("module\nimport LeanPool.Hidden\n")
    (root / "LeanPool/Hidden.lean").write_text("module\n")
    inventory(root, "LeanPool.P.Challenge", {"LeanPool.P.Main": {}})
    inventory(root, "LeanPool.P.Main", {"LeanPool.Z": {}})
    inventory(root, "LeanPool.Z", {"LeanPool.Hidden": {}})
    inventory(root, "LeanPool.Hidden", {})
    return own


def test_fingerprints_follow_private_imports_transitively(repository: Path) -> None:
    """A private dependency omitted by an aggregate still invalidates its pages."""
    own = private_import_chain(repository)
    modules = set(documentation.module_sources(repository))
    compile_modules(repository)
    fingerprint = documentation.project_fingerprints(repository, {"P"})

    (repository / "LeanPool.lean").write_text("module\n-- unrelated edit\n")
    assert documentation.project_fingerprints(repository, {"P"}) == fingerprint
    (repository / "LeanPool/Z.lean").write_text(
        "module\nimport LeanPool.Hidden\n-- edit\n"
    )
    after_direct = documentation.project_fingerprints(repository, {"P"})
    assert after_direct != fingerprint
    compile_modules(repository, "changed", "LeanPool.Hidden", artifact="olean.private")
    assert documentation.project_fingerprints(repository, {"P"}) != after_direct
    assert documentation.local_closure(repository, "P", modules) == own | {
        "LeanPool.Hidden",
        "LeanPool.Z",
    }


def test_unreadable_borrowed_inventory_hashes_the_whole_pool(repository: Path) -> None:
    """A missing inventory across a private edge triggers the conservative fallback."""
    private_import_chain(repository)
    (repository / documentation.IR / "LeanPool/Z.setup.json").unlink()
    fingerprint = documentation.project_fingerprints(repository, {"P"})
    (repository / "LeanPool.lean").write_text("module\n-- unrelated edit\n")
    assert documentation.project_fingerprints(repository, {"P"}) != fingerprint


@pytest.mark.parametrize("contents", [None, "broken", '{"name": "LeanPool.P.Main"}'])
def test_unreadable_inventory_outside_the_aggregates_hashes_the_whole_pool(
    repository: Path, analyzer: RecordingAnalyzer, caplog, contents
) -> None:
    """What `Challenge` imports is then unknown, and the run's log names the project."""
    own = challenge_project(repository)
    path = repository / documentation.IR / "LeanPool/P/Challenge.setup.json"
    if contents is None:
        path.unlink()
    else:
        path.write_text(contents)
    modules = set(documentation.module_sources(repository))
    assert documentation.local_closure(repository, "P", modules) is None
    with caplog.at_level(logging.WARNING):
        assert documentation.build_batches(repository, "lake", 60, 8)
    assert "1 of 4 projects have no readable import inventory" in caplog.text
    assert caplog.text.rstrip().endswith("change to the pool: P")
    new_modules(analyzer)
    (repository / "LeanPool.lean").write_text("module\n-- changed\n")
    assert documentation.build_batches(repository, "lake", 60, 8)
    assert new_modules(analyzer) == ["LeanPool", *sorted(own)]


def test_option_edit_without_compiled_hashes_reanalyzes_everything(
    repository: Path, analyzer: RecordingAnalyzer
) -> None:
    """Missing Lake hashes conservatively tie every project to the pool options."""
    assert documentation.build_batches(repository, "lake", 60, 3)
    new_modules(analyzer)
    (repository / "lakefile.toml").write_text("changed options\n")
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert len(new_modules(analyzer)) == 3


def test_deleted_modules_and_lake_markers_leave_the_checkpoint(
    repository: Path, analyzer: RecordingAnalyzer
) -> None:
    """A removed module cannot keep a page, nor a marker vouch for replaced records."""
    assert documentation.build_batches(repository, "lake", 60, 3)
    build = repository / "docbuild" / ".lake" / "build"
    populate(build, modules=("Mathlib.Logic.Basic",))
    (build / "doc-data").mkdir()
    for name in ("LeanPool.Z.doc", "LeanPool.Z.doc.trace", "references.json"):
        (build / "doc-data" / name).write_text("lake")
    (repository / "LeanPool" / "Z.lean").unlink()
    (repository / "LeanPool" / "A.lean").write_text("module\n")
    assert documentation.build_batches(repository, "lake", 60, 3)
    with sqlite3.connect(build / "api-docs.db") as connection:
        modules = {name for (name,) in connection.execute("SELECT name FROM modules")}
        orphans = connection.execute(
            "SELECT COUNT(*) FROM name_info WHERE module_name = 'LeanPool.Z'"
        ).fetchone()
    assert modules == {"LeanPool", "LeanPool.A", "Mathlib.Logic.Basic"}
    assert orphans == (0,)
    assert [path.name for path in (build / "doc-data").iterdir()] == ["references.json"]
    documentation.require_complete(repository)


def test_deadline_keeps_analyzed_modules_and_resumes_the_rest(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """Running out of time inside a large project must not repeat its finished part."""
    (repository / "LeanPool" / "Large").mkdir()
    for number in range(6):
        (repository / "LeanPool" / "Large" / f"M{number}.lean").write_text("module\n")
    clock = [0.0]
    monkeypatch.setattr(documentation.time, "monotonic", lambda: clock[0])
    analyze = analyzer.analyze

    def expire_after_five(module: str) -> None:
        analyze(module)
        if len(analyzer.modules) == 5:
            clock[0] = 61

    monkeypatch.setattr(analyzer, "analyze", expire_after_five)
    assert not documentation.build_batches(repository, "lake", 60, 2, workers=1)
    first = new_modules(analyzer)
    assert len(first) == 5
    build = repository / "docbuild" / ".lake" / "build"
    state = json.loads((build / documentation.STATE).read_text())
    assert sorted(state["projects"]) == ["", "A"]
    assert state["partial"]["Large"]["modules"] == [
        module for module in first if module.startswith("LeanPool.Large.")
    ]
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    monkeypatch.setattr(analyzer, "analyze", analyze)
    assert documentation.build_batches(repository, "lake", 60, 2, workers=1)
    assert set(new_modules(analyzer)).isdisjoint(first)
    assert len(analyzer.modules) == 0
    documentation.require_complete(repository)
    state = json.loads((build / documentation.STATE).read_text())
    assert state["partial"] == {}


def test_stage_without_any_analysis_reports_no_progress(
    repository: Path, analyzer: RecordingAnalyzer, monkeypatch
) -> None:
    """A stage that cannot advance must fail rather than repeat silently."""
    clock = iter([0.0])
    monkeypatch.setattr(documentation.time, "monotonic", lambda: next(clock, 61.0))
    with pytest.raises(RuntimeError, match="no module was analyzed"):
        documentation.build_batches(repository, "lake", 60, 2)
    assert analyzer.modules == []


def test_changed_project_discards_its_partial_progress(
    repository: Path, analyzer: RecordingAnalyzer
) -> None:
    """Modules analyzed before an edit to their project must be analyzed again."""
    (repository / "LeanPool" / "Large").mkdir()
    for number in range(3):
        (repository / "LeanPool" / "Large" / f"M{number}.lean").write_text("module\n")
    build = repository / "docbuild" / ".lake" / "build"
    fingerprints = documentation.project_fingerprints(repository)
    documentation.write_progress(
        build,
        documentation.input_identity(repository),
        {},
        {"Large": {"LeanPool.Large.M0", "LeanPool.Large.M1"}},
        fingerprints,
    )
    (repository / "LeanPool" / "Large" / "M2.lean").write_text("module\n-- changed\n")
    assert documentation.build_batches(repository, "lake", 60, 128)
    assert len(new_modules(analyzer)) == 6
    documentation.require_complete(repository)


def test_site_requires_every_module_and_excludes_dependencies(repository: Path) -> None:
    """A root-only site or accidental Mathlib tree cannot pass publication checks."""
    site = repository / "docbuild" / ".lake" / "build" / "doc"
    for name in ("index.html", *documentation.PARTS, "LeanPool.html"):
        path = site / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("content")
    with pytest.raises(ValueError, match="missing documentation pages"):
        documentation.validate_site(repository)
    for name in ("A", "Z"):
        (site / "LeanPool").mkdir(exist_ok=True)
        (site / "LeanPool" / f"{name}.html").write_text("content")
    documentation.validate_site(repository)
    (site / "Mathlib").mkdir()
    with pytest.raises(ValueError, match="unexpected dependency"):
        documentation.validate_site(repository)


@pytest.mark.parametrize(
    "result,previous,phase,expected",
    [
        ("success", "false", "analysis", True),
        ("failure", "false", "analysis", False),
        ("cancelled", "false", "analysis", False),
        ("skipped", "true", "analysis", True),
        ("skipped", "false", "analysis", False),
        ("skipped", "true", "render", False),
    ],
)
def test_reused_analysis_propagates_completion(
    tmp_path: Path, result: str, previous: str, phase: str, expected: bool
) -> None:
    """Propagate completed stages and reject failures or unintended skips."""
    workflow = Path(__file__).resolve().parents[2] / ".github/workflows/docs-build.yml"
    command = yaml.safe_load(workflow.read_text())["jobs"]["receipt"]["steps"][0]["run"]
    output = tmp_path / "output"
    process = subprocess.run(
        ["bash", "-c", command],
        env={
            "RESULT": result,
            "PREVIOUS": previous,
            "PHASE": phase,
            "COMPLETE": "true",
            "GITHUB_OUTPUT": str(output),
        },
        capture_output=True,
    )
    assert (process.returncode == 0) == expected
    if expected:
        assert output.read_text() == "complete=true\n"


def test_failed_run_is_retried_once_and_only_on_main() -> None:
    """A transient GitHub error must not leave the site a day old."""
    workflows = Path(__file__).resolve().parents[2] / ".github/workflows"
    retry = yaml.safe_load((workflows / "docs-retry.yml").read_text())
    trigger = retry["on"]["workflow_run"]
    published = yaml.safe_load((workflows / "docs-publish.yml").read_text())
    assert trigger == {
        "workflows": [published["name"]],
        "types": ["completed"],
        "branches": ["main"],
    }
    job = retry["jobs"]["retry"]
    condition = " ".join(job["if"].split())
    assert "github.event.workflow_run.conclusion == 'failure'" in condition
    # Without this bound a failure that repeats would re-run forever.
    assert "github.event.workflow_run.run_attempt == 1" in condition
    assert retry["permissions"] == {}
    assert job["permissions"] == {"actions": "write"}
    (step,) = job["steps"]
    assert "actions/runs/${RUN_ID}/rerun-failed-jobs" in step["run"]
    assert step["env"]["RUN_ID"] == "${{ github.event.workflow_run.id }}"


RETRY_FAKE_GH = """#!/bin/sh
# Stands in for gh: answers the run's state and the newest run, records writes.
case " $* " in
  *" --method POST "*) echo "$@" >> "$CALLS" ;;
  *" repos/LeanPool/lean-pool/actions/workflows/docs-publish.yml/runs "*)
    case " $* " in *" branch=main "*) ;; *) exit 2 ;; esac
    [ "$LATEST_STATUS" = 0 ] || exit "$LATEST_STATUS"
    echo "$LATEST" ;;
  *" repos/LeanPool/lean-pool/actions/runs/77 "*)
    [ "$READ_STATUS" = 0 ] || exit "$READ_STATUS"
    echo "$CURRENT" ;;
  *) echo "unexpected gh call: $*" >&2; exit 2 ;;
esac
"""
RERUN = "api --method POST repos/LeanPool/lean-pool/actions/runs/77/rerun-failed-jobs"


def _retry(
    tmp_path: Path,
    current: str,
    *,
    latest: str = "40",
    read_status: int = 0,
    latest_status: int = 0,
) -> tuple[int, list[str]]:
    """Run the retry step with a fake ``gh``.

    Args:
        tmp_path: Directory for the fake and its record.
        current: Attempt, status, conclusion and number of run 77 as read now.
        latest: Number of the newest documentation run on ``main``.
        read_status: Exit status of reading run 77.
        latest_status: Exit status of listing the newest run.

    Returns:
        The step's exit status and the requests that wrote, in order.
    """
    workflow = Path(__file__).resolve().parents[2] / ".github/workflows/docs-retry.yml"
    (step,) = yaml.safe_load(workflow.read_text())["jobs"]["retry"]["steps"]
    binaries = tmp_path / "bin"
    binaries.mkdir()
    (binaries / "gh").write_text(RETRY_FAKE_GH)
    (binaries / "gh").chmod(0o755)
    calls = tmp_path / "calls"
    calls.write_text("")
    result = subprocess.run(
        ["bash", "-c", step["run"]],
        env={
            "PATH": f"{binaries}:/usr/bin:/bin",
            "GITHUB_REPOSITORY": "LeanPool/lean-pool",
            "RUN_ID": "77",
            "CALLS": str(calls),
            "CURRENT": current,
            "LATEST": latest,
            "READ_STATUS": str(read_status),
            "LATEST_STATUS": str(latest_status),
        },
        capture_output=True,
        text=True,
        check=False,
    )
    return result.returncode, calls.read_text().splitlines()


def test_first_failed_attempt_of_the_newest_run_is_run_again(tmp_path: Path) -> None:
    """The state the event announced still holds, so the failed jobs run again."""
    assert _retry(tmp_path, "1 completed failure 40") == (0, [RERUN])


@pytest.mark.parametrize(
    "current",
    [
        "2 completed failure 40",
        "2 in_progress null 40",
        "2 completed success 40",
        "1 completed success 40",
        "1 completed cancelled 40",
        "1 in_progress null 40",
        "3 completed failure 40",
        "",
    ],
)
def test_run_that_moved_on_is_left_alone(tmp_path: Path, current: str) -> None:
    """A run re-run by hand, or this job run twice, must not start a third attempt."""
    assert _retry(tmp_path, current) == (0, [])


@pytest.mark.parametrize("latest", ["41", "99"])
def test_superseded_run_is_left_alone(tmp_path: Path, latest: str) -> None:
    """Its re-run could not publish and would wait where a newer run waits."""
    assert _retry(tmp_path, "1 completed failure 40", latest=latest) == (0, [])


def test_unread_run_is_not_run_again(tmp_path: Path) -> None:
    """Without the current state there is no bound, so the step fails instead."""
    status, calls = _retry(tmp_path, "1 completed failure 40", read_status=1)
    assert status != 0
    assert calls == []


@pytest.mark.parametrize(("latest", "latest_status"), [("", 0), ("null", 0), ("40", 1)])
def test_unknown_newest_run_is_not_run_again(
    tmp_path: Path, latest: str, latest_status: int
) -> None:
    """Without the newest run number the step cannot tell a superseded run."""
    status, calls = _retry(
        tmp_path,
        "1 completed failure 40",
        latest=latest,
        latest_status=latest_status,
    )
    assert status != 0
    assert calls == []


DEPLOY_GUARD_FAKE_GH = """#!/bin/sh
# Stands in for gh: answers from files and applies the caller's --jq program.
program=
for argument in "$@"; do
  if [ "$previous" = --jq ]; then program=$argument; fi
  previous=$argument
done
case " $* " in
  *" graphql "*)
    case " $* " in
      *" commit=$GITHUB_SHA "*) pages=$FIXTURES/deployments.json ;;
      *) exit 2 ;;
    esac ;;
  *" repos/LeanPool/lean-pool/actions/runs/"*)
    run=${*#*actions/runs/}
    pages=$FIXTURES/run-${run%% *}.json ;;
  *" repos/LeanPool/lean-pool/actions/jobs/"*)
    job=${*#*actions/jobs/}
    pages=$FIXTURES/job-${job%% *}.json ;;
  *" repos/LeanPool/lean-pool/actions/workflows/docs-publish.yml/runs "*)
    case " $* " in *" branch=main "*) ;; *) exit 2 ;; esac
    # History older than the asking run is never requested.
    case " $* " in *" created=>=2026-12-11T00:08:46Z "*) ;; *) exit 2 ;; esac
    case " $* " in
      *" --paginate "*) pages=$(ls "$FIXTURES"/runs-*.json) ;;
      *) pages=$FIXTURES/runs-1.json ;;
    esac ;;
  *" repos/LeanPool/lean-pool/pages/deployments/"*)
    commit=${*#*pages/deployments/}
    pages=$FIXTURES/status-${commit%% *}.json ;;
  *) echo "unexpected gh call: $*" >&2; exit 2 ;;
esac
for page in $pages; do
  [ -f "$page" ] || exit 1
  jq -r "${program:-.}" "$page" || exit 1
done
"""
# Nothing but GitHub's own record is evidence: the site is not asked.
DEPLOY_GUARD_FAKE_CURL = """#!/bin/sh
echo "$@" >> "$FIXTURES/curl-calls"
exit 2
"""
DEPLOY_GUARDS = [("deployment_freshness", "check"), ("deploy", "final-freshness")]


def _commit(number: int) -> str:
    """Return the commit that documentation run ``number`` was dispatched on."""
    return f"{number:040x}"


def _deploy_guard(
    tmp_path: Path,
    guard: tuple[str, str],
    runs: list[int] | list[list[int]] | str,
    statuses: dict[int, str | dict[str, str] | None] | None = None,
    *,
    created: str | None = "2026-12-11T00:08:46Z",
    commits: dict[int, str] | None = None,
    deployments: dict | None = None,
    publisher_runs: dict[int, dict] | None = None,
    deployment_jobs: dict[int, dict] | None = None,
) -> tuple[int, str]:
    """Run one of run 71's two deployment guards with a fake ``gh``.

    Args:
        tmp_path: Directory for the fake, its answers and the step's output.
        guard: Job and step identifier of the guard.
        runs: Numbers of the documentation runs on ``main`` created since run
            71, newest first, as one page or as several pages, or the raw
            answer to the request for them.
        statuses: Pages deployment status of a run's commit; a commit that is
            not listed was never published. ``None`` fails the request.
        created: Creation time GitHub reports for run 71, or ``None`` to fail
            the request.
        commits: Overrides for runs that document the same commit.
        deployments: The GitHub GraphQL deployment response, if available.
        publisher_runs: Workflow run records referenced by deployment statuses.
        deployment_jobs: Workflow jobs referenced by deployment statuses.

    Returns:
        The step's exit status and what it wrote to its outputs.
    """
    workflows = Path(__file__).resolve().parents[2] / ".github/workflows"
    job, identifier = guard
    steps = yaml.safe_load((workflows / "docs-publish.yml").read_text())["jobs"][job][
        "steps"
    ]
    (step,) = [step for step in steps if step.get("id") == identifier]
    binaries = tmp_path / "bin"
    binaries.mkdir()
    for name, script in [
        ("gh", DEPLOY_GUARD_FAKE_GH),
        ("curl", DEPLOY_GUARD_FAKE_CURL),
    ]:
        (binaries / name).write_text(script)
        (binaries / name).chmod(0o755)
    if created is not None:
        (tmp_path / "run-7100.json").write_text(json.dumps({"created_at": created}))
    if deployments is not None:
        (tmp_path / "deployments.json").write_text(json.dumps(deployments))
    for run_id, run in (publisher_runs or {}).items():
        (tmp_path / f"run-{run_id}.json").write_text(json.dumps(run))
    for job_id, job in (deployment_jobs or {}).items():
        (tmp_path / f"job-{job_id}.json").write_text(json.dumps(job))
    commits = commits or {}
    if isinstance(runs, str):
        (tmp_path / "runs-1.json").write_text(runs)
    else:
        pages = runs if runs and isinstance(runs[0], list) else [runs]
        for index, page in enumerate(pages, start=1):
            listed = [
                {"run_number": number, "head_sha": commits.get(number, _commit(number))}
                for number in page
            ]
            (tmp_path / f"runs-{index}.json").write_text(
                json.dumps({"total_count": 200, "workflow_runs": listed})
            )
        status_by_commit = {
            commits.get(number, _commit(number)): ""
            for page in pages
            for number in page
        }
        status_by_commit.update(
            {
                commits.get(number, _commit(number)): status
                for number, status in (statuses or {}).items()
            }
        )
        for commit, status in status_by_commit.items():
            if status is not None:
                path = tmp_path / f"status-{commit}.json"
                path.write_text(
                    json.dumps(
                        status if isinstance(status, dict) else {"status": status}
                    )
                )
    output = tmp_path / "output"
    output.write_text("")
    result = subprocess.run(
        ["bash", "-c", step["run"]],
        env={
            "PATH": f"{binaries}:/usr/bin:/bin",
            "GITHUB_REPOSITORY": "LeanPool/lean-pool",
            "GITHUB_RUN_NUMBER": "71",
            "GITHUB_RUN_ID": "7100",
            "GITHUB_SHA": _commit(71),
            "GITHUB_OUTPUT": str(output),
            "FIXTURES": str(tmp_path),
        },
        capture_output=True,
        text=True,
        check=False,
    )
    assert not (tmp_path / "curl-calls").exists()
    return result.returncode, output.read_text()


@pytest.mark.parametrize("guard", DEPLOY_GUARDS)
@pytest.mark.parametrize(
    ("runs", "statuses"),
    [
        # Run 72 waited while run 71 finished its 25-hour cold analysis.
        ([72, 71], {}),
        ([71], {}),
        # Run 71's own earlier attempt published; no newer run has.
        ([73, 72, 71], {71: "succeed"}),
        # A newer run is publishing, or its publication failed.
        ([72, 71], {72: "deployment_in_progress"}),
        ([72, 71], {72: "deployment_failed"}),
    ],
)
def test_newer_run_that_published_nothing_does_not_discard_a_finished_site(
    tmp_path: Path, guard: tuple[str, str], runs: list[int], statuses: dict
) -> None:
    """A run that waits, was cancelled or skipped its deployment changed no site.

    How the newer run ended is not asked: run 71 itself ended successfully
    with its deployment skipped.
    """
    assert _deploy_guard(tmp_path, guard, runs, statuses) == (0, "deploy=true\n")


@pytest.mark.parametrize("guard", DEPLOY_GUARDS)
@pytest.mark.parametrize(
    ("runs", "statuses"),
    [
        # However the newer run ended afterwards, and whatever the site's
        # cache still serves, GitHub records its publication.
        ([72, 71], {72: "succeed"}),
        ([73, 72, 71], {72: "succeed"}),
        # The newer run is on a later page of the answer.
        ([[73, 72], [74, 71]], {74: "succeed"}),
    ],
)
def test_older_run_does_not_replace_a_site_a_newer_run_published(
    tmp_path: Path, guard: tuple[str, str], runs: list, statuses: dict
) -> None:
    """A re-run of an old run must not put its older site over a newer one."""
    assert _deploy_guard(tmp_path, guard, runs, statuses) == (0, "deploy=false\n")


def _deployment_record(
    number: int, state: str, *, published: bool, truncated: bool = False
) -> dict:
    """Model a workflow environment deployment and its latest status."""
    log_url = f"https://github.com/LeanPool/lean-pool/actions/runs/{number}00/job"
    return {
        "statuses": {
            "pageInfo": {"hasNextPage": truncated},
            "nodes": [
                {
                    "state": state,
                    "logUrl": f"{log_url}/{_deployment_job_id(number)}",
                    "environmentUrl": (
                        "https://leanpool.github.io/lean-pool/" if published else None
                    ),
                }
            ],
        }
    }


def _deployment_job_id(number: int) -> int:
    """Return the job ID referenced by a run's deployment records."""
    return number * 100 + 1


def _deployment_job(number: int, conclusion: str | None, **fields: object) -> dict:
    """Model a deploy job with a recorded conclusion for its Pages step."""
    return {
        "id": _deployment_job_id(number),
        "run_id": number * 100,
        "head_sha": _commit(71),
        "steps": [
            {
                "name": "Deploy Pages",
                "status": "completed" if conclusion is not None else "in_progress",
                "conclusion": conclusion,
            }
        ],
        **fields,
    }


def _same_commit_guard(
    tmp_path: Path,
    guard: tuple[str, str],
    records: list[dict],
    *,
    truncated: bool = False,
    publisher_fields: dict | None = None,
    deployment_jobs: dict[int, dict] | None = None,
) -> tuple[int, str]:
    """Run the guards when both listed runs have the commit currently served."""
    response = {
        "data": {
            "repository": {
                "object": {
                    "deployments": {
                        "pageInfo": {"hasNextPage": truncated},
                        "nodes": records,
                    }
                }
            }
        }
    }
    publisher_runs = {}
    for number in (70, 71, 72):
        run_id = number * 100
        publisher_runs[run_id] = {
            "id": run_id,
            "run_number": number,
            "head_sha": _commit(71),
            "head_branch": "main",
            "path": ".github/workflows/docs-publish.yml",
            "created_at": "2026-12-11T00:08:46Z",
            **(publisher_fields or {}),
        }
    return _deploy_guard(
        tmp_path,
        guard,
        [72, 71],
        {71: "succeed"},
        commits={72: _commit(71)},
        deployments=response,
        publisher_runs=publisher_runs,
        deployment_jobs=deployment_jobs,
    )


@pytest.mark.parametrize("guard", DEPLOY_GUARDS)
@pytest.mark.parametrize(
    ("publisher", "publisher_state", "other_attempt", "expected"),
    [
        (70, "SUCCESS", None, "true"),
        (71, "SUCCESS", (72, "WAITING"), "true"),
        (71, "SUCCESS", (72, "FAILURE"), "true"),
        # The deploy job can succeed even when its conditional Pages step is skipped.
        (71, "SUCCESS", (72, "SUCCESS"), "true"),
        # A late rerun of an older workflow does not supersede the asking run.
        (71, "SUCCESS", (70, "FAILURE"), "true"),
        (72, "SUCCESS", None, "false"),
        # The separate verification step can fail after the Pages step succeeds.
        (72, "FAILURE", None, "false"),
    ],
)
def test_same_commit_uses_the_run_that_published(
    tmp_path: Path,
    guard: tuple[str, str],
    publisher: int,
    publisher_state: str,
    other_attempt: tuple[int, str] | None,
    expected: str,
) -> None:
    """Only a later publication supersedes a finished build at the same commit."""
    records = [_deployment_record(publisher, publisher_state, published=True)]
    jobs = {}
    if other_attempt is not None:
        number, state = other_attempt
        records.insert(0, _deployment_record(number, state, published=False))
        if number > 71 and state != "WAITING":
            jobs[_deployment_job_id(number)] = _deployment_job(number, "skipped")
    assert _same_commit_guard(tmp_path, guard, records, deployment_jobs=jobs) == (
        0,
        f"deploy={expected}\n",
    )


@pytest.mark.parametrize("guard", DEPLOY_GUARDS)
def test_same_commit_pages_step_can_confirm_publication_without_a_url(
    tmp_path: Path, guard: tuple[str, str]
) -> None:
    """The Pages step can finish before the environment deployment records its URL."""
    records = [
        _deployment_record(72, "IN_PROGRESS", published=False),
        _deployment_record(71, "SUCCESS", published=True),
    ]
    jobs = {_deployment_job_id(72): _deployment_job(72, "success")}
    assert _same_commit_guard(tmp_path, guard, records, deployment_jobs=jobs) == (
        0,
        "deploy=false\n",
    )


@pytest.mark.parametrize("guard", DEPLOY_GUARDS)
@pytest.mark.parametrize(
    ("state", "job"),
    [
        ("IN_PROGRESS", _deployment_job(72, None)),
        ("FAILURE", _deployment_job(72, "failure")),
        ("FAILURE", _deployment_job(72, "cancelled")),
        ("FAILURE", _deployment_job(72, "timed_out")),
        ("FAILURE", _deployment_job(72, "success", run_id=7100)),
        ("FAILURE", _deployment_job(72, "skipped", head_sha=_commit(72))),
        ("FAILURE", _deployment_job(72, None, steps=[])),
        (
            "FAILURE",
            _deployment_job(
                72, None, steps=_deployment_job(72, "skipped")["steps"] * 2
            ),
        ),
        ("FAILURE", None),
    ],
)
def test_unresolved_later_attempt_blocks_same_commit_deployment(
    tmp_path: Path, guard: tuple[str, str], state: str, job: dict | None
) -> None:
    """An older publisher cannot establish what the later attempt actually served."""
    records = [
        _deployment_record(72, state, published=False),
        _deployment_record(71, "SUCCESS", published=True),
    ]
    jobs = {_deployment_job_id(72): job} if job is not None else {}
    status, output = _same_commit_guard(tmp_path, guard, records, deployment_jobs=jobs)
    assert status != 0
    assert output == ""


@pytest.mark.parametrize("guard", DEPLOY_GUARDS)
@pytest.mark.parametrize(
    ("records", "truncated", "publisher_fields"),
    [
        ([], False, None),
        ([_deployment_record(72, "SUCCESS", published=True)], True, None),
        (
            [_deployment_record(72, "SUCCESS", published=True, truncated=True)],
            False,
            None,
        ),
        ([{"statuses": None}], False, None),
        (
            [_deployment_record(72, "SUCCESS", published=True)],
            False,
            {"path": "other.yml"},
        ),
        (
            [_deployment_record(72, "SUCCESS", published=True)],
            False,
            {"head_sha": _commit(72)},
        ),
    ],
)
def test_unverified_same_commit_publisher_stops_the_deployment(
    tmp_path: Path,
    guard: tuple[str, str],
    records: list[dict],
    truncated: bool,
    publisher_fields: dict | None,
) -> None:
    """Publication at the same SHA needs readable, complete, run-specific evidence."""
    status, output = _same_commit_guard(
        tmp_path, guard, records, truncated=truncated, publisher_fields=publisher_fields
    )
    assert status != 0
    assert output == ""


@pytest.mark.parametrize("guard", DEPLOY_GUARDS)
@pytest.mark.parametrize(
    ("runs", "statuses", "created"),
    [
        ([72, 71], {72: "succeed"}, None),
        ("{}", {}, "2026-12-11T00:08:46Z"),
        ("", {}, "2026-12-11T00:08:46Z"),
        # The answer must contain the run that asks, or it was not read.
        ([73, 72], {}, "2026-12-11T00:08:46Z"),
        # A run without a commit cannot be checked.
        (
            '{"workflow_runs": [{"run_number": 72}, {"run_number": 71}]}',
            {},
            "2026-12-11T00:08:46Z",
        ),
        # The newer run's publication cannot be read.
        ([72, 71], {72: None}, "2026-12-11T00:08:46Z"),
        ([72, 71], {72: {}}, "2026-12-11T00:08:46Z"),
    ],
)
def test_unread_runs_stop_the_deployment(
    tmp_path: Path,
    guard: tuple[str, str],
    runs: list[int] | str,
    statuses: dict,
    created: str | None,
) -> None:
    """Without the answer the step cannot tell a superseded run, so it fails."""
    status, output = _deploy_guard(tmp_path, guard, runs, statuses, created=created)
    assert status != 0
    assert output == ""


def test_both_deployment_guards_ask_the_same_question() -> None:
    """The job-level guard and the recheck before publishing must not drift apart."""
    workflows = Path(__file__).resolve().parents[2] / ".github/workflows"
    jobs = yaml.safe_load((workflows / "docs-publish.yml").read_text())["jobs"]
    scripts = [
        step["run"]
        for job, identifier in DEPLOY_GUARDS
        for step in jobs[job]["steps"]
        if step.get("id") == identifier
    ]
    assert len(scripts) == 2
    assert scripts[0] == scripts[1]
    deploy = jobs["deploy"]
    assert deploy["if"] == "needs.deployment_freshness.outputs.deploy == 'true'"
    assert deploy["environment"]["url"] == (
        "${{ steps.deployment.outcome == 'success' && "
        "steps.deployment.outputs.page_url || '' }}"
    )
    publish = next(step for step in deploy["steps"] if step.get("id") == "deployment")
    assert publish["if"] == "steps.final-freshness.outputs.deploy == 'true'"


def test_stage_job_outlasts_its_analysis_allowance() -> None:
    """A job stopped before its allowance ends would save no checkpoint at all."""
    workflow = Path(__file__).resolve().parents[2] / ".github/workflows/docs-build.yml"
    job = yaml.safe_load(workflow.read_text())["jobs"]["build"]
    command = next(step for step in job["steps"] if step.get("id") == "analysis")
    allowance = int(command["run"].split("--seconds ")[1].split()[0])
    setup = 3600
    assert (
        allowance + documentation.ANALYSIS_SECONDS + setup
        <= job["timeout-minutes"] * 60
    )


@pytest.mark.parametrize("artifact", ["olean.server", "olean.private"])
def test_companion_only_changes_invalidate_completion_and_reanalyze(
    repository: Path, analyzer: RecordingAnalyzer, artifact: str
) -> None:
    """Unchanged public oleans cannot conceal new documentation metadata."""
    compile_modules(repository)
    compile_modules(repository, "old", "LeanPool.A", artifact=artifact)
    assert documentation.build_batches(repository, "lake", 60, 3)
    documentation.require_complete(repository)
    new_modules(analyzer)
    (repository / "lakefile.toml").write_text("changed documentation options\n")
    compile_modules(repository, "new", "LeanPool.A", artifact=artifact)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(analyzer) == ["LeanPool.A"]
    documentation.require_complete(repository)


@pytest.mark.parametrize("artifact", ["olean.server", "olean.private"])
def test_companion_presence_and_absence_invalidate_completed_projects(
    repository: Path, analyzer: RecordingAnalyzer, artifact: str
) -> None:
    """Legacy modules may omit companions, but their later appearance matters."""
    compile_modules(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    documentation.require_complete(repository)
    new_modules(analyzer)
    compile_modules(repository, "new", "LeanPool.A", artifact=artifact)
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    path = repository / documentation.COMPILED / f"LeanPool/A.{artifact}"
    path.unlink()  # A leftover hash must not stand in for an absent artifact.
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(analyzer) == ["LeanPool.A"] * 2
    documentation.require_complete(repository)


@pytest.mark.parametrize("artifact", ["olean", "olean.server", "olean.private"])
def test_missing_cached_hash_still_tracks_actual_artifact_content(
    repository: Path, analyzer: RecordingAnalyzer, artifact: str
) -> None:
    """Hash actual output when Lake's sidecar is absent, without guessing validity."""
    compile_modules(repository)
    compile_modules(
        repository, "old", "LeanPool.A", artifact=artifact, cache_hash=False
    )
    assert documentation.build_batches(repository, "lake", 60, 3)
    new_modules(analyzer)
    compile_modules(
        repository, "new", "LeanPool.A", artifact=artifact, cache_hash=False
    )
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(analyzer) == ["LeanPool.A"]
    documentation.require_complete(repository)


def test_missing_public_artifact_keeps_conservative_configuration_identity(
    repository: Path, analyzer: RecordingAnalyzer
) -> None:
    """An old hash alone is not evidence of a current compiled public module."""
    compile_modules(repository)
    (repository / documentation.COMPILED / "LeanPool/A.olean").unlink()
    assert documentation.build_batches(repository, "lake", 60, 3)
    new_modules(analyzer)
    (repository / "lakefile.toml").write_text("changed options\n")
    with pytest.raises(ValueError, match="incomplete"):
        documentation.require_complete(repository)
    assert documentation.build_batches(repository, "lake", 60, 3)
    assert new_modules(analyzer) == ["LeanPool.A"]


WORKFLOWS = Path(__file__).resolve().parents[2] / ".github" / "workflows"
PREFLIGHT_STEPS = (
    "Build the pinned doc-gen",
    "Keep one small project",
    "Document that project from analysis to the validated site",
)


def sample_pool(root: Path) -> None:
    """Write projects of growing size; only the third and fourth need Mathlib alone."""
    (root / "LeanPool.lean").write_text("module\n")
    sources = {
        "LeanPool/Tiny.lean": "import TauCeti.Basic\n",
        "LeanPool/Borrow/Main.lean": "public import LeanPool.Solo.Main\n-- note\n",
        "LeanPool/Solo.lean": "module\npublic import LeanPool.Solo.Main\n",
        "LeanPool/Solo/Main.lean": (
            "module\npublic import Mathlib.Logic.Basic\n"
            "/-\nimport TauCeti.Basic\n-/\ntheorem solo : True := trivial\n"
        ),
        "LeanPool/Large/Main.lean": "import Mathlib\n" + "-- filler\n" * 40,
    }
    for name, text in sources.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)


def test_sample_is_the_smallest_project_that_needs_mathlib_alone(
    tmp_path: Path,
) -> None:
    """A project that imports Tau Ceti or another project would compile that first."""
    sample_pool(tmp_path)
    assert documentation.sample_project(tmp_path) == "Solo"
    (tmp_path / "LeanPool/Solo/Main.lean").write_text("import LeanPool.Large.Main\n")
    assert documentation.sample_project(tmp_path) == "Large"
    (tmp_path / "LeanPool/Large/Main.lean").write_text("import TauCeti.Basic\n")
    with pytest.raises(ValueError, match="no project imports only Mathlib"):
        documentation.sample_project(tmp_path)


def preflight_steps() -> list[dict]:
    """Return the steps of the required documentation check, in order."""
    workflow = yaml.safe_load((WORKFLOWS / "docs.yml").read_text())
    return workflow["jobs"]["preflight"]["steps"]


def test_preflight_publishes_one_project_with_the_commands_of_the_daily_run() -> None:
    """A pin that the publisher does not fit fails in its pull request.

    The first publication on Lean 4.37 found out a day after the merge.
    """
    steps = preflight_steps()
    build, _, publish = steps[-3:]
    assert tuple(step["name"] for step in steps[-3:]) == PREFLIGHT_STEPS
    (install,) = [step for step in steps if step.get("name") == "Install Lean"]
    assert {step["if"] for step in steps[-3:]} == {install["if"]}
    stage = yaml.safe_load((WORKFLOWS / "docs-build.yml").read_text())
    daily = {step.get("name"): step for step in stage["jobs"]["build"]["steps"]}
    assert build["run"] == daily["Verify pinned doc-gen compatibility"]["run"]
    # The links of a page depend on these, so the trial must render as the run does.
    assert publish["env"] == stage["env"]
    assert set(publish["env"]) == set(documentation.LINK_POLICY)
    lines = [line for line in publish["run"].splitlines()[1:] if "#" not in line]
    commands = [line.split() for line in lines]
    assert [command[4] for command in commands] == [
        "prepare",
        "batch",
        "render",
        "validate",
    ]
    # The daily run may leave a project out; a pool of one project may not.
    assert commands.pop()[5:] == ["--every-project"]
    for command, name in zip(
        commands[1:],
        ("Analyze a bounded batch", "Render and validate the complete local API"),
        strict=True,
    ):
        expected = daily[name]["run"].split()
        if "--seconds" in expected:
            position = expected.index("--seconds") + 1
            assert int(command[position]) <= int(expected[position])
            command[position] = expected[position]
        assert command == expected
    assert commands[0] == daily["Verify documentation workspace"]["run"].split()


def test_preflight_refuses_a_site_without_its_one_project(
    repository: Path, monkeypatch
) -> None:
    """A sample that doc-gen could not analyze would leave no page to check."""
    modules = add_project(repository, "Large", 2)
    recorder = UnanalyzableAnalyzer(
        repository, {modules[1]: exhausted(modules[1], 13.2)}
    )
    monkeypatch.setattr(documentation, "prepare_analysis", lambda root, lake: recorder)
    assert documentation.build_batches(repository, "lake", 60, 8, workers=1)
    site = repository / "docbuild" / ".lake" / "build" / "doc"
    for name in ("index.html", *documentation.PARTS, "LeanPool.html"):
        (site / name).parent.mkdir(parents=True, exist_ok=True)
        (site / name).write_text("content")
    (site / "LeanPool").mkdir()
    for name in ("A", "Z"):
        (site / "LeanPool" / f"{name}.html").write_text("content")
    command = ["documentation", "validate", "--repo", str(repository)]
    monkeypatch.setattr(sys, "argv", command)
    documentation.main()
    monkeypatch.setattr(sys, "argv", [*command, "--every-project"])
    with pytest.raises(ValueError, match="left out of the documentation: Large: "):
        documentation.main()
    # With every project analyzed the same command passes.
    state = site.parent / documentation.STATE
    record = json.loads(state.read_text())
    assert list(record.pop("undocumented")) == ["Large"]
    state.write_text(json.dumps(record))
    documentation.require_every_project(repository)


def test_preflight_leaves_exactly_the_sample_project_in_the_working_tree(
    tmp_path: Path,
) -> None:
    """The publisher documents every module it finds, so it must find one project."""
    sample_pool(tmp_path)
    (tmp_path / "docbuild").mkdir()
    (tmp_path / "docbuild/lakefile.toml").write_text("pinned\n")
    (tmp_path / "lakefile.toml").write_text("pinned\n")
    git = ["git", "-c", "user.name=test", "-c", "user.email=test@example.org"]
    for command in ("init --quiet", "add .", "commit --quiet -m sample"):
        subprocess.run([*git, *command.split()], cwd=tmp_path, check=True)
    # Untracked, like the tooling's own outputs in a real checkout.
    (tmp_path / "python").symlink_to(Path(documentation.__file__).parents[1])
    (step,) = [step for step in preflight_steps() if step["name"] == PREFLIGHT_STEPS[1]]
    result = subprocess.run(
        ["bash", "-c", step["run"]],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    assert result.stdout.splitlines()[-1] == "Documenting LeanPool.Solo"
    assert set(documentation.module_sources(tmp_path)) == {
        "LeanPool",
        "LeanPool.Solo",
        "LeanPool.Solo.Main",
    }
    assert sorted(path.name for path in (tmp_path / "LeanPool").iterdir()) == [
        "Solo",
        "Solo.lean",
    ]
    assert (tmp_path / "docbuild/lakefile.toml").is_file()
    assert (tmp_path / "lakefile.toml").is_file()
