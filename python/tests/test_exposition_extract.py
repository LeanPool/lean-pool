"""Exercise incremental extraction, invalidation, and failure publication rules."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest
import yaml

from lean_pool.exposition import extract as extraction
from lean_pool.exposition.extract import (
    BUILD_CONFIGURATION,
    COMPILED,
    GLOBAL_INPUTS,
    OUTPUTS,
    run_extraction,
)


@pytest.fixture
def repository(tmp_path: Path) -> Path:
    """Create two projects and a fake Lean process producing valid extractor JSONL."""
    for name in (*GLOBAL_INPUTS, BUILD_CONFIGURATION):
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("configuration\n")
    (tmp_path / "LeanPool").mkdir()
    (tmp_path / "LeanPool.lean").write_text(
        "public import LeanPool.B\nimport LeanPool.A\n"
    )
    for project in ("A", "B"):
        (tmp_path / f"LeanPool/{project}.lean").write_text(f"-- {project}\n")
        _inventory(tmp_path, project, {})
    executable = tmp_path / "lean"
    executable.write_text(
        f"#!{sys.executable}\n"
        "import json, pathlib, sys\n"
        "_, _, _, declarations, commands, module = sys.argv\n"
        "with open('calls', 'a') as log: log.write(module + '\\n')\n"
        "if pathlib.Path('fail').exists(): raise SystemExit(1)\n"
        "source = pathlib.Path(module.replace('.', '/') + '.lean').read_text()\n"
        "data = {'id': module + '.theorem', 'n': 'theorem', 'm': module}\n"
        "data |= {'k': 'theorem', 'r': [1, 0, 1, 7], 's': [1, 0], 'source': source}\n"
        "pathlib.Path(declarations).write_text(json.dumps(data) + '\\n')\n"
        "commands_data = json.dumps({'m': module, 'c': []})\n"
        "pathlib.Path(commands).write_text(commands_data + '\\n')\n"
    )
    executable.chmod(0o755)
    return tmp_path


def _inventory(root: Path, project: str, imports: dict) -> None:
    path = root / f".lake/build/ir/LeanPool/{project}.setup.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"name": f"LeanPool.{project}", "importArts": imports}))


def _run(root: Path, refresh: bool = False):
    return run_extraction(
        root,
        root / ".lake/exposition-cache/v1",
        tuple(root / name for name in OUTPUTS),
        lean=str(root / "lean"),
        refresh=refresh,
        timings=root / ".lake/exposition-timings.json",
    )


def _outputs(root: Path) -> tuple[bytes, ...]:
    return tuple((root / name).read_bytes() for name in OUTPUTS)


def test_warm_cache_and_refresh_match_cold_outputs(repository: Path) -> None:
    """Warm builds skip Lean completely; forced extraction produces identical data."""
    results = _run(repository)
    assert not any(item.cached for item in results)
    expected = _outputs(repository)
    extraction.combine(results, tuple(repository / name for name in OUTPUTS))
    assert _outputs(repository) == expected
    assert [json.loads(line)["m"] for line in expected[0].splitlines()] == [
        "LeanPool.A",
        "LeanPool.B",
    ]
    assert all(item.cached for item in _run(repository))
    assert len((repository / "calls").read_text().splitlines()) == 2
    assert _outputs(repository) == expected
    assert not any(item.cached for item in _run(repository, refresh=True))
    assert _outputs(repository) == expected


def test_edit_only_reextracts_affected_project(repository: Path) -> None:
    """A project source edit invalidates that project without repeating its siblings."""
    _run(repository)
    (repository / "LeanPool/A.lean").write_text("-- changed\n")
    assert [item.cached for item in _run(repository)] == [False, True]
    expected = _outputs(repository)
    _run(repository, refresh=True)
    assert _outputs(repository) == expected


def test_transitive_import_invalidates_consumer(repository: Path) -> None:
    """Cross-project dependencies come from the compiler's transitive inventory."""
    _inventory(repository, "B", {"LeanPool.A": {"olean": "irrelevant"}})
    _run(repository)
    (repository / "LeanPool/A.lean").write_text("-- changed dependency\n")
    assert not any(item.cached for item in _run(repository))


@pytest.mark.parametrize("name", GLOBAL_INPUTS)
def test_global_input_invalidates_every_project(repository: Path, name: str) -> None:
    """Toolchain, configuration, dependency pins, and extractor edits invalidate all."""
    _run(repository)
    (repository / name).write_text("changed configuration\n")
    assert not any(item.cached for item in _run(repository))


def test_only_a_new_driver_digest_invalidates_for_the_driver(
    repository: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An edit that leaves the outputs alone must not cost a full extraction."""
    driver = repository / extraction.DRIVER
    _run(repository)
    driver.write_text("# a different time limit\n")
    assert all(item.cached for item in _run(repository))
    monkeypatch.setattr(extraction, "DRIVER_DIGEST", "changed")
    assert not any(item.cached for item in _run(repository))


def _compile(
    root: Path,
    project: str,
    digest: str = "0",
    *,
    artifact: str = "olean",
    cache_hash: bool = True,
) -> None:
    path = root / COMPILED / f"LeanPool/{project}.{artifact}"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"compiled {digest}\n")
    cached = Path(f"{path}.hash")
    if cache_hash:
        cached.write_text(digest)
    else:
        cached.unlink(missing_ok=True)


def test_missing_compiled_hashes_fall_back_to_build_configuration(
    repository: Path,
) -> None:
    """A project without Lake's module hashes is invalidated by any option edit."""
    _compile(repository, "A")
    _run(repository)
    (repository / BUILD_CONFIGURATION).write_text("changed configuration\n")
    assert [item.cached for item in _run(repository)] == [True, False]


def test_compiled_hashes_replace_build_configuration(repository: Path) -> None:
    """An option edit that leaves compiled modules identical keeps their extraction."""
    for project in ("A", "B"):
        _compile(repository, project)
    _run(repository)
    (repository / BUILD_CONFIGURATION).write_text("changed configuration\n")
    assert all(item.cached for item in _run(repository))
    _compile(repository, "B", "1")
    assert [item.cached for item in _run(repository)] == [True, False]


@pytest.mark.parametrize("contents", [None, "broken", "{}", '{"name": "wrong"}'])
def test_missing_inventory_conservatively_hashes_pool(
    repository: Path, contents
) -> None:
    """Older cache formats never silently miss a cross-project dependency."""
    path = repository / ".lake/build/ir/LeanPool/B.setup.json"
    if contents is None:
        path.unlink()
    else:
        path.write_text(contents)
    _run(repository)
    (repository / "LeanPool/A.lean").write_text("-- changed\n")
    assert not any(item.cached for item in _run(repository))


def test_deleted_project_disappears_from_outputs_and_cache(repository: Path) -> None:
    """Assembly uses the current index, never stale cached project names."""
    _run(repository)
    (repository / "LeanPool.lean").write_text("import LeanPool.B\n")
    (repository / "LeanPool/A.lean").unlink()
    assert [item.project for item in _run(repository)] == ["B"]
    assert b"LeanPool.A" not in _outputs(repository)[0]
    assert not (repository / ".lake/exposition-cache/v1/A").exists()


@pytest.mark.parametrize("name", [*OUTPUTS, "manifest.json"])
def test_corrupt_cache_reextracts_project(repository: Path, name: str) -> None:
    """Both outputs and their manifest must be intact to reuse a project."""
    results = _run(repository)
    expected = _outputs(repository)
    (results[0].directory / name).write_text("corrupt")
    assert [item.cached for item in _run(repository)] == [False, True]
    assert _outputs(repository) == expected


def test_failed_extraction_keeps_published_output_and_diagnostics(
    repository: Path,
) -> None:
    """A failed process cannot publish a truncated aggregate or a successful cache."""
    _run(repository)
    expected = _outputs(repository)
    (repository / "fail").touch()
    (repository / "LeanPool/A.lean").write_text("-- changed\n")
    with pytest.raises(subprocess.CalledProcessError):
        _run(repository)
    assert _outputs(repository) == expected
    assert (repository / ".lake/exposition-cache/v1/A/failed.log").exists()
    (repository / "fail").unlink()
    assert [item.cached for item in _run(repository)] == [False, True]


def test_invalid_jsonl_is_not_cached(repository: Path) -> None:
    """A zero exit code with malformed extraction output is still a failed run."""
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace("json.dumps(data)", "'broken'")
    )
    with pytest.raises(ValueError):
        _run(repository)
    assert not (repository / OUTPUTS[0]).exists()
    assert not list(
        (repository / ".lake/exposition-cache/v1").glob("*/*/manifest.json")
    )


def test_partial_batch_reuses_completed_project_after_failure(repository: Path) -> None:
    """A retry preserves verified siblings without accepting the failed project."""
    _run(repository)
    published = _outputs(repository)
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace(
            "if pathlib.Path('fail').exists(): raise SystemExit(1)",
            "if pathlib.Path('fail').exists() and module == 'LeanPool.B': "
            "raise SystemExit(1)",
        )
    )
    for name in ("A", "B"):
        (repository / f"LeanPool/{name}.lean").write_text(f"-- {name} changed\n")
    (repository / "fail").touch()
    with pytest.raises(subprocess.CalledProcessError):
        _run(repository)
    assert _outputs(repository) == published
    report = json.loads((repository / ".lake/exposition-timings.json").read_text())
    assert report["state"] == "failed"
    assert [item["project"] for item in report["projects"]] == ["A"]
    (repository / "fail").unlink()
    assert [item.cached for item in _run(repository)] == [True, False]
    calls = (repository / "calls").read_text().splitlines()
    assert calls.count("LeanPool.A") == 2
    assert calls.count("LeanPool.B") == 3
    recovered = _outputs(repository)
    _run(repository, refresh=True)
    assert _outputs(repository) == recovered


def _limited(root: Path, seconds: float | None, allowed: int, failed: list):
    return run_extraction(
        root,
        root / ".lake/exposition-cache/v1",
        tuple(root / name for name in OUTPUTS),
        lean=str(root / "lean"),
        timings=root / ".lake/exposition-timings.json",
        project_seconds=seconds,
        max_omitted=allowed,
        failed=failed,
    )


def _stall(root: Path, module: str) -> None:
    """Make the fake Lean record its process and never finish one module."""
    executable = root / "lean"
    executable.write_text(
        executable.read_text().replace(
            "source = pathlib.Path",
            "import os, time\n"
            f"if module == {module!r} and pathlib.Path('stall').exists():\n"
            "    pathlib.Path('stalled').write_text(str(os.getpid()))\n"
            "    time.sleep(600)\n"
            "source = pathlib.Path",
        )
    )
    (root / "stall").touch()


def _modules(root: Path) -> list[str]:
    lines = (root / OUTPUTS[0]).read_text().splitlines()
    return [json.loads(line)["m"] for line in lines]


def test_project_over_the_time_limit_is_stopped_and_left_out(
    repository: Path,
) -> None:
    """One project that never finishes cannot withhold the others' publication."""
    _stall(repository, "LeanPool.B")
    failed: list = []
    results = _limited(repository, 5, 1, failed)
    assert [item.project for item in results] == ["A"]
    assert _modules(repository) == ["LeanPool.A"]
    assert [(item.project, item.reason) for item in failed] == [
        ("B", "stopped at the time limit of 5 seconds")
    ]
    process = (repository / "stalled").read_text()
    assert not Path(f"/proc/{process}").exists()
    report = json.loads((repository / ".lake/exposition-timings.json").read_text())
    assert report["state"] == "complete"
    assert [item["project"] for item in report["projects"]] == ["A"]
    assert [item["project"] for item in report["failed"]] == ["B"]
    assert (repository / ".lake/exposition-cache/v1/B/failed.log").exists()
    assert not list(
        (repository / ".lake/exposition-cache/v1/B").glob("*/manifest.json")
    )
    (repository / "stall").unlink()
    assert [item.cached for item in _run(repository)] == [True, False]
    assert _modules(repository) == ["LeanPool.A", "LeanPool.B"]


def test_time_limit_alone_fails_the_run_and_names_the_project(
    repository: Path,
) -> None:
    """Without an allowance a stopped project fails the run, as any failure does."""
    _run(repository)
    published = _outputs(repository)
    (repository / "LeanPool/B.lean").write_text("-- changed\n")
    _stall(repository, "LeanPool.B")
    failed: list = []
    with pytest.raises(subprocess.TimeoutExpired):
        _limited(repository, 5, 0, failed)
    assert _outputs(repository) == published
    assert [item.project for item in failed] == ["B"]
    report = json.loads((repository / ".lake/exposition-timings.json").read_text())
    assert report["state"] == "failed"
    assert [item["project"] for item in report["failed"]] == ["B"]


_NO_COMMANDS = "json.dumps({'m': module, 'c': []}) + '\\n'"
_NO_POSITION = "json.dumps({'id': 'x', 'n': 'x', 'm': module, 'k': 'def'}) + '\\n'"
_FIELDS = "'id': 'x', 'n': 'x', 'm': module, 'k': 'def', 'r': [1, 0, 1, 1], 's': [1, 0]"
_DECLARATION = f"json.dumps({{{_FIELDS}}}) + '\\n'"
_NESTED_DEPENDENCY = f"json.dumps({{{_FIELDS}, 'deps': [['x']]}}) + '\\n'"
_BEFORE_THE_FILE = _DECLARATION.replace("[1, 0, 1, 1]", "[-100, 0, 1, 4]")
_NESTED_COMMAND_NAME = (
    "json.dumps({'m': module, 'c': [{'t': 'd', 's': 0, 'e': 1, 'n': [['x']]}]}) + '\\n'"
)


@pytest.mark.parametrize(
    ("replacement", "reason"),
    [
        ("pathlib.Path(declarations).write_text('')", "Empty extraction output"),
        ("pass", "Missing extraction output declarations.jsonl"),
        (
            "pathlib.Path(declarations).write_text(json.dumps("
            "{'id': 'x', 'n': 'x', 'm': module, 'k': 'def', "
            "'r': [1, 0, 1, 1], 's': [1, 0]}) + '\\n')",
            "Missing extraction output commands.jsonl",
        ),
        (
            f"pathlib.Path(declarations).write_text({_NO_POSITION}); "
            f"pathlib.Path(commands).write_text({_NO_COMMANDS})",
            "Invalid extraction record",
        ),
        (
            f"pathlib.Path(declarations).write_text({_NESTED_DEPENDENCY}); "
            f"pathlib.Path(commands).write_text({_NO_COMMANDS})",
            "Invalid extraction record",
        ),
        (
            f"pathlib.Path(declarations).write_text({_DECLARATION}); "
            f"pathlib.Path(commands).write_text({_NESTED_COMMAND_NAME})",
            "Invalid extraction record",
        ),
        (
            f"pathlib.Path(declarations).write_text({_BEFORE_THE_FILE}); "
            f"pathlib.Path(commands).write_text({_NO_COMMANDS})",
            "Invalid extraction record",
        ),
    ],
)
def test_failed_project_is_left_out_within_the_allowance(
    repository: Path, replacement: str, reason: str
) -> None:
    """Missing or unusable output after a successful Lean exit can be omitted.

    The site generator reads a declaration's position without checking, so a
    record lacking one must never be cached as a successful extraction.
    """
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace(
            "source = pathlib.Path",
            f"if module == 'LeanPool.A':\n    {replacement}\n    raise SystemExit(0)\n"
            "source = pathlib.Path",
        )
    )
    failed: list = []
    results = _limited(repository, None, 1, failed)
    assert [item.project for item in results] == ["B"]
    assert _modules(repository) == ["LeanPool.B"]
    assert [item.project for item in failed] == ["A"]
    assert reason in failed[0].reason
    assert not list(
        (repository / ".lake/exposition-cache/v1/A").glob("*/manifest.json")
    )


def test_omitted_owner_is_removed_from_both_streams(repository: Path) -> None:
    """A successful importer cannot republish modules of an omitted project."""
    _inventory(repository, "B", {"LeanPool.A": {}})
    (repository / "omit-A").touch()
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace(
            "source = pathlib.Path",
            "if module == 'LeanPool.A' and pathlib.Path('omit-A').exists(): "
            "raise SystemExit(0)\n"
            "source = pathlib.Path",
        )
        + "if module == 'LeanPool.B':\n"
        + "    for imported in ('LeanPool.A', 'LeanPool.A.Nested'):\n"
        + "        with open(declarations, 'a') as stream:\n"
        + "            record = data | {'id': imported, 'm': imported}\n"
        + "            stream.write(json.dumps(record) + '\\n')\n"
        + "        with open(commands, 'a') as stream:\n"
        + "            stream.write(json.dumps({'m': imported, 'c': []}) + '\\n')\n"
    )
    failed: list = []
    (result,) = _limited(repository, None, 1, failed)
    assert result.project == "B"
    assert [item.project for item in failed] == ["A"]
    for name in OUTPUTS:
        published = (repository / name).read_text().splitlines()
        cached = (result.directory / name).read_text().splitlines()
        assert [json.loads(line)["m"] for line in published] == ["LeanPool.B"]
        assert [json.loads(line)["m"] for line in cached] == [
            "LeanPool.B",
            "LeanPool.A",
            "LeanPool.A.Nested",
        ]

    (repository / "omit-A").unlink()
    assert [item.cached for item in _run(repository)] == [False, True]
    for name in OUTPUTS:
        modules = {
            json.loads(line)["m"]
            for line in (repository / name).read_text().splitlines()
        }
        assert modules == {"LeanPool.A", "LeanPool.A.Nested", "LeanPool.B"}


def test_output_io_exit_is_fatal_with_an_omission_allowance(repository: Path) -> None:
    """An extractor exiting on a file-size error cannot publish a partial site."""
    _run(repository)
    published = _outputs(repository)
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace(
            "source = pathlib.Path",
            "if module == 'LeanPool.B':\n"
            "    import errno, resource, signal\n"
            "    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)\n"
            "    resource.setrlimit(resource.RLIMIT_FSIZE, (32, 32))\n"
            "    try:\n"
            "        pathlib.Path(declarations).write_bytes(b'x' * 64)\n"
            "    except OSError as error:\n"
            "        raise SystemExit(1 if error.errno == errno.EFBIG else 3)\n"
            "    raise SystemExit(4)\n"
            "source = pathlib.Path",
        )
    )
    (repository / "LeanPool/B.lean").write_text("-- B changed\n")
    failed: list = []
    with pytest.raises(subprocess.CalledProcessError) as error:
        _limited(repository, None, 1, failed)
    assert error.value.returncode == 1
    assert [(item.project, item.reason) for item in failed] == [
        ("B", "Lean exited with status 1")
    ]
    assert _outputs(repository) == published


_RECORD = {"id": "x", "n": "x", "m": "M", "k": "def", "r": [1, 0, 1, 1], "s": [1, 0]}


@pytest.mark.parametrize(
    ("changes", "usable"),
    [
        ({}, True),
        ({"deps": ["y"], "tdeps": [], "ext": 2, "p": True, "d": "text"}, True),
        ({"r": [1, 0, 1]}, False),
        ({"r": [-100, 0, 1, 4]}, False),
        ({"r": [0, 0, 1, 4]}, False),
        ({"r": [1, -1, 1, 4]}, False),
        ({"r": [2, 0, 1, 4]}, False),
        ({"r": [3, 5, 3, 5]}, True),
        ({"s": [0, 0]}, False),
        ({"s": [True, 0]}, False),
        ({"s": None}, False),
        ({"n": None}, False),
        ({"deps": [["y"]]}, False),
        ({"deps": "y"}, False),
        ({"tdeps": [1]}, False),
    ],
)
def test_declaration_needs_what_the_site_generator_reads(
    changes: dict, usable: bool
) -> None:
    """Names, module, kind, positions and dependency names are read unchecked."""
    assert extraction.usable_declaration(_RECORD | changes) is usable


@pytest.mark.parametrize(
    ("record", "usable"),
    [
        ({"m": "M", "c": []}, True),
        ({"m": "M", "c": [{"t": "d", "s": 0, "e": 1, "n": ["x"], "sd": ["y"]}]}, True),
        ({"m": "M", "c": [{"t": "c", "s": 0, "e": 1, "k": "nota", "nd": ["x"]}]}, True),
        ({"m": "M", "c": [{"t": "d", "s": 0, "e": 1, "n": [["x"]]}]}, False),
        ({"m": "M", "c": [{"t": "d", "s": 0, "e": 1, "n": ["x"], "sd": "y"}]}, False),
        ({"m": "M", "c": [{"t": "c", "s": 0, "e": 1, "k": "nota", "nd": [1]}]}, False),
        ({"m": "M", "c": ["entry"]}, False),
        ({"m": "M", "c": None}, False),
        ({"c": []}, False),
    ],
)
def test_command_table_needs_a_module_and_named_entries(
    record: dict, usable: bool
) -> None:
    """A command table is a list of entries whose name lists hold names."""
    assert extraction.usable_commands(record) is usable


def test_one_failure_more_than_the_allowance_fails_the_run(repository: Path) -> None:
    """Omittable failures beyond the allowance prevent publication."""
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace("raise SystemExit(1)", "raise SystemExit(0)")
    )
    (repository / "fail").touch()
    failed: list = []
    with pytest.raises(extraction.ProjectOutputError):
        _limited(repository, None, 1, failed)
    assert sorted(item.project for item in failed) == ["A", "B"]
    assert not any((repository / name).exists() for name in OUTPUTS)
    report = json.loads((repository / ".lake/exposition-timings.json").read_text())
    assert report["state"] == "failed"


def test_machine_failure_is_not_attributed_to_a_project(repository: Path) -> None:
    """A missing compiler fails the run whatever the allowance."""
    (repository / "lean").unlink()
    failed: list = []
    with pytest.raises(FileNotFoundError):
        _limited(repository, None, 2, failed)
    assert failed == []
    assert not any((repository / name).exists() for name in OUTPUTS)


def test_negative_allowance_is_rejected(repository: Path) -> None:
    """The allowance is a count of projects."""
    with pytest.raises(ValueError, match="max_omitted"):
        _limited(repository, None, -1, [])


@pytest.mark.parametrize(
    "seconds", [0.0, -1.0, float("nan"), float("inf"), float("-inf")]
)
def test_invalid_project_limit_is_rejected(repository: Path, seconds: float) -> None:
    """Reject an invalid API limit before discovery or a worker can start."""
    with pytest.raises(ValueError, match="positive and finite"):
        _limited(repository, seconds, 2, [])
    assert not (repository / "calls").exists()
    assert not any((repository / name).exists() for name in OUTPUTS)


@pytest.mark.parametrize("seconds", ["0", "-1", "nan", "inf", "-inf", "bad"])
@pytest.mark.parametrize("via_environment", [False, True])
def test_invalid_limit_from_cli_or_environment(
    repository: Path,
    seconds: str,
    via_environment: bool,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture,
) -> None:
    """Reject bad CLI and environment limits even with an omission allowance."""
    monkeypatch.chdir(repository)
    monkeypatch.setenv("LEAN_CMD", str(repository / "lean"))
    monkeypatch.setenv("EXTRACT_MAX_OMITTED", "2")
    monkeypatch.delenv("EXTRACT_PROJECT_SECONDS", raising=False)
    arguments = ["extract", *OUTPUTS]
    if via_environment:
        monkeypatch.setenv("EXTRACT_PROJECT_SECONDS", seconds)
    else:
        arguments.append(f"--project-seconds={seconds}")
    monkeypatch.setattr(sys, "argv", arguments)
    with pytest.raises(SystemExit) as error:
        extraction.main()
    assert error.value.code == 2
    assert "--project-seconds" in capsys.readouterr().err
    assert not (repository / "calls").exists()


def test_command_line_reads_the_limits_and_reports_what_it_left_out(
    repository: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture
) -> None:
    """The publishing workflow sets both limits in the step's environment."""
    _stall(repository, "LeanPool.B")
    monkeypatch.chdir(repository)
    monkeypatch.setenv("LEAN_CMD", str(repository / "lean"))
    monkeypatch.setenv("EXTRACT_PROJECT_SECONDS", "5")
    monkeypatch.setenv("EXTRACT_MAX_OMITTED", "1")
    monkeypatch.setattr(sys, "argv", ["extract", *OUTPUTS])
    extraction.main()
    assert _modules(repository) == ["LeanPool.A"]
    warning = "::warning title=Exposition extraction failed::B: stopped at the time"
    assert warning in capsys.readouterr().out


def test_command_line_without_limits_requires_every_project(
    repository: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture
) -> None:
    """Unset or empty limits keep the rule that every project must succeed."""
    (repository / "fail").touch()
    monkeypatch.chdir(repository)
    monkeypatch.setenv("LEAN_CMD", str(repository / "lean"))
    monkeypatch.setenv("EXTRACT_PROJECT_SECONDS", "")
    monkeypatch.delenv("EXTRACT_MAX_OMITTED", raising=False)
    monkeypatch.setattr(sys, "argv", ["extract", *OUTPUTS])
    with pytest.raises(subprocess.CalledProcessError):
        extraction.main()
    assert "::warning title=Exposition extraction failed::" in capsys.readouterr().out
    assert not any((repository / name).exists() for name in OUTPUTS)


def test_only_the_publisher_may_leave_a_project_out() -> None:
    """The verification gate stays strict; the daily publication is bounded.

    The publisher's limits must fit its job: three projects stopped at the limit,
    two at a time, take two limits of wall time.
    """
    workflows = Path(__file__).resolve().parents[2] / ".github/workflows"

    def extraction_step(name: str, job: str) -> dict:
        steps = yaml.safe_load((workflows / name).read_text())["jobs"][job]["steps"]
        (step,) = [item for item in steps if item.get("name") == "Extract declarations"]
        return step

    verification = extraction_step("exposition-verify.yml", "prepare")["env"]
    assert "EXTRACT_MAX_OMITTED" not in verification
    assert "EXTRACT_PROJECT_SECONDS" not in verification
    publication = yaml.safe_load((workflows / "docs-publish.yml").read_text())
    job = publication["jobs"]["exposition"]
    environment = extraction_step("docs-publish.yml", "exposition")["env"]
    assert environment["EXTRACT_JOBS"] == "2"
    assert 0 < int(environment["EXTRACT_MAX_OMITTED"]) <= 3
    seconds = int(environment["EXTRACT_PROJECT_SECONDS"])
    budget_step = job["steps"][0]
    assert budget_step["id"] == "extraction-budget"
    budget = int(budget_step["env"]["EXTRACTION_BUDGET_MINUTES"])
    assert job["timeout-minutes"] - budget >= 45
    assert 2 * seconds <= (budget - 25) * 60
    assert (
        environment["EXTRACTION_DEADLINE"]
        == "${{ steps.extraction-budget.outputs.deadline }}"
    )


def test_timings_record_completed_sibling_before_batch_finishes(
    repository: Path,
) -> None:
    """Cancellation can leave useful progress even while a project is stalled."""
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace(
            "source = pathlib.Path",
            "import time\n"
            "deadline = time.monotonic() + 5\n"
            "while module == 'LeanPool.B' and not pathlib.Path('release').exists():\n"
            "    if time.monotonic() > deadline: raise SystemExit(1)\n"
            "    time.sleep(0.01)\n"
            "source = pathlib.Path",
        )
    )
    with ThreadPoolExecutor(max_workers=1) as executor:
        future = executor.submit(_run, repository)
        try:
            deadline = time.monotonic() + 4
            while time.monotonic() < deadline:
                report_path = repository / ".lake/exposition-timings.json"
                if report_path.exists():
                    report = json.loads(report_path.read_text())
                    if report["projects"]:
                        break
                time.sleep(0.01)
            else:
                pytest.fail("completed project was missing from progress diagnostics")
            assert report["state"] == "in_progress"
            assert [item["project"] for item in report["projects"]] == ["A"]
            assert not future.done()
        finally:
            (repository / "release").touch()
        future.result(timeout=5)
    complete = json.loads(report_path.read_text())
    assert complete["state"] == "complete"
    assert [item["project"] for item in complete["projects"]] == ["A", "B"]


def test_empty_extraction_is_not_cached(repository: Path) -> None:
    """A successful exit with no records is a failed extraction, never a cache entry."""
    executable = repository / "lean"
    executable.write_text(
        executable.read_text().replace(
            "pathlib.Path(declarations).write_text(json.dumps(data) + '\\n')",
            "pathlib.Path(declarations).write_text('')",
        )
    )
    with pytest.raises(ValueError, match="Empty extraction output"):
        _run(repository)
    assert not (repository / OUTPUTS[0]).exists()
    assert not list(
        (repository / ".lake/exposition-cache/v1").glob("*/*/manifest.json")
    )


def test_additional_source_invalidates_project(repository: Path) -> None:
    """Adding a module changes the project key even before the inventory mentions it."""
    _run(repository)
    directory = repository / "LeanPool/A"
    directory.mkdir()
    (directory / "New.lean").write_text("-- new module\n")
    assert [item.cached for item in _run(repository)] == [False, True]


@pytest.mark.parametrize(
    ("path", "exception", "message"),
    [
        ("LeanPool/A.lean", ValueError, "existing project entry modules"),
        ("scripts/exposition/Extract.lean", FileNotFoundError, r"Extract\.lean"),
    ],
)
def test_pre_worker_failure_marks_timings_failed(
    repository: Path, path: str, exception: type[Exception], message: str
) -> None:
    """Discovery and fingerprint errors fail before any extraction can start."""
    (repository / path).unlink()
    with pytest.raises(exception, match=message):
        _run(repository)
    report = json.loads((repository / ".lake/exposition-timings.json").read_text())
    assert report["state"] == "failed"
    assert report["projects"] == []
    assert not (repository / "calls").exists()
    assert not any((repository / name).exists() for name in OUTPUTS)


@pytest.mark.parametrize("stage", ["combine", "prune"])
def test_publication_failure_preserves_completed_project_diagnostics(
    repository: Path, monkeypatch: pytest.MonkeyPatch, stage: str
) -> None:
    """An actual publication or pruning I/O failure retains completed projects."""
    _run(repository)
    published = _outputs(repository)
    failure = OSError(f"{stage} I/O failure")
    if stage == "combine":
        replace = Path.replace

        def reject_publication(path, target):
            if Path(target) == repository / OUTPUTS[0]:
                raise failure
            return replace(path, target)

        monkeypatch.setattr(Path, "replace", reject_publication)
    else:
        obsolete = repository / ".lake/exposition-cache/v1/obsolete/generation"
        obsolete.mkdir(parents=True)
        remove = extraction.shutil.rmtree

        def reject_pruning(path, *arguments, **keywords):
            if Path(path) == obsolete:
                raise failure
            return remove(path, *arguments, **keywords)

        monkeypatch.setattr(extraction.shutil, "rmtree", reject_pruning)
    with pytest.raises(OSError, match=f"{stage} I/O failure") as error:
        _run(repository)
    assert error.value is failure
    report = json.loads((repository / ".lake/exposition-timings.json").read_text())
    assert report["state"] == "failed"
    assert [item["project"] for item in report["projects"]] == ["A", "B"]
    assert all(item["cached"] for item in report["projects"])
    assert _outputs(repository) == published


def test_failed_timing_write_cannot_replace_original_failure(
    repository: Path, monkeypatch: pytest.MonkeyPatch, caplog: pytest.LogCaptureFixture
) -> None:
    """Failure diagnostics are best effort when their destination also fails."""
    failure = ValueError("original discovery failure")
    write_timings = extraction.write_timings

    def reject_discovery(root):
        raise failure

    def reject_failed_timings(destination, started, results, state, failed):
        if state == "failed":
            raise OSError("timings destination unavailable")
        write_timings(destination, started, results, state, failed)

    monkeypatch.setattr(extraction, "projects", reject_discovery)
    monkeypatch.setattr(extraction, "write_timings", reject_failed_timings)
    with pytest.raises(ValueError, match="original discovery failure") as error:
        _run(repository)
    assert error.value is failure
    assert "Could not write failed extraction timings" in caplog.text
    assert not (repository / "calls").exists()


@pytest.mark.parametrize("artifact", ["olean.server", "olean.private"])
def test_companion_only_changes_invalidate_extraction(
    repository: Path, artifact: str
) -> None:
    """Public module stability does not make changed companion metadata reusable."""
    for project in ("A", "B"):
        _compile(repository, project)
    _compile(repository, "B", "old", artifact=artifact)
    _run(repository)
    (repository / BUILD_CONFIGURATION).write_text("changed documentation options\n")
    _compile(repository, "B", "new", artifact=artifact)
    assert [item.cached for item in _run(repository)] == [True, False]
    assert all(item.cached for item in _run(repository))


@pytest.mark.parametrize("artifact", ["olean.server", "olean.private"])
def test_companion_presence_and_absence_invalidate_extraction(
    repository: Path, artifact: str
) -> None:
    """A legacy absent companion and a newly present one have different identities."""
    for project in ("A", "B"):
        _compile(repository, project)
    _run(repository)
    _compile(repository, "B", "new", artifact=artifact)
    assert [item.cached for item in _run(repository)] == [True, False]
    (repository / COMPILED / f"LeanPool/B.{artifact}").unlink()
    assert [item.cached for item in _run(repository)] == [True, False]
    assert all(item.cached for item in _run(repository))


@pytest.mark.parametrize("artifact", ["olean", "olean.server", "olean.private"])
def test_missing_cached_hash_still_tracks_extraction_artifact(
    repository: Path, artifact: str
) -> None:
    """An uncached companion is hashed directly instead of being ignored."""
    for project in ("A", "B"):
        _compile(repository, project)
    _compile(repository, "B", "old", artifact=artifact, cache_hash=False)
    _run(repository)
    _compile(repository, "B", "new", artifact=artifact, cache_hash=False)
    assert [item.cached for item in _run(repository)] == [True, False]


def test_missing_public_artifact_keeps_extraction_configuration_fallback(
    repository: Path,
) -> None:
    """A stale public hash with no artifact cannot disable the options fallback."""
    for project in ("A", "B"):
        _compile(repository, project)
    (repository / COMPILED / "LeanPool/B.olean").unlink()
    _run(repository)
    (repository / BUILD_CONFIGURATION).write_text("changed options\n")
    assert [item.cached for item in _run(repository)] == [True, False]


def _command_tables(
    tmp_path: Path, sources: dict[str, str]
) -> dict[str, list[dict[str, object]]]:
    """Compile modules in order, then extract the tables visible from the last."""
    root = Path(__file__).resolve().parents[2]
    prefix = Path(
        subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip()
    )
    lean = prefix / "bin/lean"
    environment = {
        **os.environ,
        "LEAN_PATH": str(tmp_path),
        "LEAN_SYSROOT": str(prefix),
    }
    (tmp_path / "LeanPool").mkdir()
    for name, source_text in sources.items():
        source = tmp_path / f"LeanPool/{name}.lean"
        source.write_text(source_text)
        subprocess.run(
            [lean, "-o", source.with_suffix(".olean"), source.relative_to(tmp_path)],
            cwd=tmp_path,
            env=environment,
            check=True,
        )
    subprocess.run(
        [
            lean,
            "--run",
            root / "scripts/exposition/Extract.lean",
            "declarations.jsonl",
            "commands.jsonl",
            f"LeanPool.{list(sources)[-1]}",
        ],
        cwd=tmp_path,
        env=environment,
        check=True,
    )
    records = map(json.loads, (tmp_path / "commands.jsonl").read_text().splitlines())
    return {record["m"]: record["c"] for record in records}


def _command_references(tmp_path: Path, source_text: str) -> dict[str, set[str]]:
    tables = _command_tables(tmp_path, {"Certificate": source_text})
    return {
        name: set(command.get("sd", []))
        for command in tables["LeanPool.Certificate"]
        if command["t"] == "d"
        for name in command["n"]
    }


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean is required")
def test_command_references_prioritize_the_current_namespace(tmp_path: Path) -> None:
    """Repeated certificate names should contribute only the local target."""
    references = _command_references(
        tmp_path,
        "namespace Certificate.One\n"
        "def rows : Nat := 1\n"
        "theorem checked : rows = 1 := rfl\n"
        "end Certificate.One\n"
        "namespace Certificate.Two\n"
        "def rows : Nat := 2\n"
        "theorem checked : rows = 2 := rfl\n"
        "end Certificate.Two\n"
        "open Certificate.One in\n"
        "theorem wrapped : rows = 1 := rfl\n",
    )
    assert references["Certificate.One.checked"] == {"Certificate.One.rows"}
    assert references["Certificate.Two.checked"] == {"Certificate.Two.rows"}
    assert not references["Certificate.One.rows"]
    assert "Certificate.One.rows" in references["wrapped"]


@pytest.fixture(scope="module")
def scoped_command_references(
    tmp_path_factory: pytest.TempPathFactory,
) -> dict[str, set[str]]:
    """Extract commands with competing global names and local binders."""
    if shutil.which("lean") is None:
        pytest.skip("Lean is required")
    return _command_references(
        tmp_path_factory.mktemp("scoped-command-references"),
        "import Lean.Elab.Tactic.Guard\n"
        "namespace Binders\n"
        "abbrev RowCount := Nat\n"
        "def rows : Nat := 1\n"
        "theorem checked (rows : RowCount) : rows = rows := rfl\n"
        "end Binders\n"
        "namespace Outer\n"
        "def rows : Nat := 1\n"
        "namespace Inner\n"
        "def rows : Nat := 2\n"
        "end Inner\n"
        "def Inner.guarded : Nat := by\n"
        "  guard_expr rows =~ 2\n"
        "  exact 0\n"
        "end Outer\n"
        "namespace Available\n"
        "def rows : Nat := 3\n"
        "end Available\n"
        "namespace Later\n"
        "open Available\n"
        "theorem beforeShadow : rows = 3 := rfl\n"
        "def rows : Nat := 4\n"
        "end Later\n"
        "namespace Secret\n"
        "private def rows : Nat := 5\n"
        "theorem checked : rows = 5 := rfl\n"
        "end Secret\n",
    )


def test_command_references_ignore_bound_parameter_names(
    scoped_command_references: dict[str, set[str]],
) -> None:
    """A global binder type is a dependency, but the shadowing parameter is local."""
    assert scoped_command_references["Binders.checked"] == {"Binders.RowCount"}


def test_command_references_retain_qualified_namespace_target(
    scoped_command_references: dict[str, set[str]],
) -> None:
    """A qualified declaration's tactic resolves names inside its own namespace."""
    assert "Outer.Inner.rows" in scoped_command_references["Outer.Inner.guarded"]


def test_command_references_exclude_later_declarations(
    scoped_command_references: dict[str, set[str]],
) -> None:
    """A name declared later cannot shadow the open declaration at this command."""
    dependencies = scoped_command_references["Later.beforeShadow"]
    assert "Available.rows" in dependencies
    assert "Later.rows" not in dependencies


def test_command_references_use_private_declaration_name(
    scoped_command_references: dict[str, set[str]],
) -> None:
    """A preceding private constant is resolved to its unique internal name."""
    private = next(
        name
        for name in scoped_command_references
        if name.startswith("_private.") and name.endswith(".Secret.rows")
    )
    assert scoped_command_references["Secret.checked"] == {private}


@pytest.fixture(scope="module")
def imported_command_tables(
    tmp_path_factory: pytest.TempPathFactory,
) -> dict[str, list[dict[str, object]]]:
    """Extract an importer that shares names with imported and sibling modules."""
    if shutil.which("lean") is None:
        pytest.skip("Lean is required")
    certificate = (
        "namespace Certificate.{0}.Slice\n"
        "def rows : Nat := {1}\n"
        "end Certificate.{0}.Slice\n"
    )
    return _command_tables(
        tmp_path_factory.mktemp("imported-command-tables"),
        {
            "Base": certificate.format("Base", 1),
            "Middle": "import LeanPool.Base\n" + certificate.format("Middle", 2),
            "Sibling": certificate.format("Sibling", 3),
            "Reader": "import LeanPool.Middle\n"
            "namespace Certificate\n"
            "def qualified : Nat := Certificate.Base.Slice.rows\n"
            "def partially : Nat := Middle.Slice.rows\n"
            "open Certificate.Base.Slice in\n"
            "def opened : Nat := rows\n"
            "end Certificate\n"
            "section\n"
            "variable (seed : Nat)\n"
            'local notation "doubled" => seed + seed\n'
            "include seed\n"
            "example : seed = seed := rfl\n"
            "omit seed in\n"
            "theorem unrelated : True := trivial\n"
            "theorem parsed : doubled = seed + seed := rfl\n"
            "end\n",
            "All": "import LeanPool.Sibling\nimport LeanPool.Reader\n",
        },
    )


def _reader_commands(
    tables: dict[str, list[dict[str, object]]],
) -> dict[str, dict[str, object]]:
    return {
        name: command
        for command in tables["LeanPool.Reader"]
        if command["t"] == "d"
        for name in command["n"]
    }


def test_command_references_match_the_written_suffix(
    imported_command_tables: dict[str, list[dict[str, object]]],
) -> None:
    """Qualified references ignore other declarations with the same last component."""
    commands = _reader_commands(imported_command_tables)
    assert commands["Certificate.qualified"]["sd"] == ["Certificate.Base.Slice.rows"]
    assert commands["Certificate.partially"]["sd"] == ["Certificate.Middle.Slice.rows"]


def test_command_references_follow_transitive_imports_only(
    imported_command_tables: dict[str, list[dict[str, object]]],
) -> None:
    """A loaded sibling that the module does not import stays invisible to it."""
    opened = _reader_commands(imported_command_tables)["Certificate.opened"]
    assert set(opened["sd"]) >= {
        "Certificate.Base.Slice.rows",
        "Certificate.Middle.Slice.rows",
    }
    assert "Certificate.Sibling.Slice.rows" not in opened["sd"]


def test_section_variables_do_not_affect_later_parsing(
    imported_command_tables: dict[str, list[dict[str, object]]],
) -> None:
    """Notation over a section variable parses although variables are not elaborated."""
    commands = _reader_commands(imported_command_tables)
    assert commands["parsed"]["un"]
    assert "un" not in commands["unrelated"]
    context = [
        command["k"]
        for command in imported_command_tables["LeanPool.Reader"]
        if command["t"] == "c"
    ]
    assert {"var", "nota"} <= set(context)
