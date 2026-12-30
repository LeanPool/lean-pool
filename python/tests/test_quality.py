"""Tests for deterministic repository quality checks."""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest

from lean_pool.quality import (
    FORBIDDEN_TEXT_RULES,
    _audit_axioms,
    _audit_build_messages,
    _card_is_current,
    _check_build_messages,
    _forbidden_text_errors,
    _is_compiler_command,
    _parse_axiom_output,
    _parse_declarations,
    _parse_option_audit_output,
    _project_card,
    _QualityError,
    _scan_source,
    _scan_sources,
    _strip_lean_comments,
    _write_project_card,
    run_checks,
)
from lean_pool.validation_cache import WORKERS_VARIABLE, ValidationCache

HEADER = """/-
Copyright (c) 2026 Test Author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Test Author
-/
"""


def _write_minimal_repo(root: Path, basic_body: str = 'def hello := "world"\n') -> None:
    """Create the smallest LeanPool tree accepted by static checks."""
    (root / "LeanPool").mkdir()
    (root / "LeanPool.lean").write_text("import LeanPool.Basic\n")
    (root / "LeanPool" / "Basic.lean").write_text(f"{HEADER}\n{basic_body}")
    (root / "LeanPool" / "projects.yml").write_text("projects: []\n")
    (root / "lakefile.toml").write_text(
        'name = "lean-pool"\nversion = "0.1.0"\ndefaultTargets = ["LeanPool"]\n'
    )


def _remove_unregistered_module(root: Path) -> None:
    """Drop the fixture's `LeanPool.Basic`, which belongs to no registered project."""
    (root / "LeanPool" / "Basic.lean").unlink()
    (root / "LeanPool.lean").write_text("")


def _write_project_yaml(root: Path, projects: list[dict[str, str | None]]) -> None:
    """Write a `projects.yml` containing the given project entries.

    Each entry uses an `arxiv` source and the `[test]` tag set by default. A
    `github_repo` is emitted unless the entry maps `github_repo` to `None`.
    """
    lines = ["projects:"]
    for project in projects:
        source_lines = [
            "    source:",
            f'      arxiv: "{project.get("arxiv", "1234.5678")}"',
        ]
        github_repo = project.get("github_repo", "test-owner/test-repo")
        if github_repo is not None:
            source_lines.append(f"      github_repo: {github_repo}")
        lines.extend(
            [
                f"  - slug: {project['slug']}",
                f"    title: {project.get('title', 'Test Project')}",
                f"    summary: {project.get('summary', 'A test project.')}",
                f"    branch: {project.get('branch', 'test mathematics')}",
                f"    entry_module: {project['entry_module']}",
                "    authors: [Test Author]",
                *source_lines,
                f"    license: {project.get('license', 'Apache-2.0')}",
                f"    status: {project.get('status', 'verified')}",
                f"    provenance: {project.get('provenance', 'human')}",
                "    main_declarations: [hello]",
                "    main_results:",
                "      - declaration: hello",
                "        informal: A test result.",
                "    tags: [test]",
                "    msc: ['00A35']",
            ]
        )
    (root / "LeanPool" / "projects.yml").write_text("\n".join(lines) + "\n")


def test_strip_lean_comments_preserves_code_not_comments() -> None:
    """Forbidden tokens in comments and strings are ignored."""
    stripped = _strip_lean_comments(
        "-- set_option maxHeartbeats 0\n"
        'def label := "sorry"\n'
        "/- admit -/\n"
        "def safe := 1\n"
    )

    assert "set_option" not in stripped
    assert "sorry" not in stripped
    assert "admit" not in stripped
    assert "def safe := 1" in stripped


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("α /- outer /- sorry -/ end -/ β", "α " + " " * 27 + " β"),
        ('"a\\"sorry" def safe := 1', " " * 10 + " def safe := 1"),
        ('"a\\\\"sorry', " " * 5 + "sorry"),
        ('"α\nβ"\ndef safe := 1', "  \n  \ndef safe := 1"),
        ("-- sorry\r\ndef safe := 1", " " * 9 + "\ndef safe := 1"),
        ("/- α\n/- nested -/", " " * 4 + "\n" + " " * 12),
        ('"unfinished\\', " " * 12),
        ("def safe := 1 -- sorry", "def safe := 1 " + " " * 8),
    ],
)
def test_strip_comments_preserves_offsets_with_nested_and_escaped_tokens(
    text: str, expected: str
) -> None:
    """Nested comments, escapes, and unfinished tokens retain diagnostic locations."""
    assert _strip_lean_comments(text) == expected
    assert len(expected) == len(text)


def test_minimal_repo_passes_static_quality_checks(tmp_path: Path) -> None:
    """A compliant minimal repo passes without invoking Lean."""
    _write_minimal_repo(tmp_path)
    _remove_unregistered_module(tmp_path)

    assert run_checks(tmp_path, skip_lean_axioms=True) == []


def test_every_top_level_module_must_be_registered(tmp_path: Path) -> None:
    """No module name is exempt: an unregistered one has no card to describe it."""
    _write_minimal_repo(tmp_path)

    [error] = run_checks(tmp_path, skip_lean_axioms=True)

    assert error.message == (
        "top-level project module LeanPool.Basic missing from projects.yml"
    )


def test_nested_project_requires_top_level_entry(tmp_path: Path) -> None:
    """A nested entry fails without its wrapper and passes once it is supplied."""
    _write_minimal_repo(tmp_path)
    _remove_unregistered_module(tmp_path)
    project = tmp_path / "LeanPool" / "MyProj"
    project.mkdir()
    (project / "Internal.lean").write_text(
        f"{HEADER}\n{_project_card(_PROJECT_FIXTURE)}\ndef hello := 1\n"
    )
    (tmp_path / "LeanPool.lean").write_text("import LeanPool.MyProj.Internal\n")
    _write_project_yaml(
        tmp_path, [{"slug": "p", "entry_module": "LeanPool.MyProj.Internal"}]
    )
    entry = tmp_path / "LeanPool" / "MyProj.lean"
    errors = run_checks(tmp_path, skip_lean_axioms=True, skip_project_declarations=True)

    assert any(
        error.path == entry and "missing top-level project entry" in error.message
        for error in errors
    )

    entry.write_text(HEADER)
    (tmp_path / "LeanPool.lean").write_text(
        "import LeanPool.MyProj\nimport LeanPool.MyProj.Internal\n"
    )
    errors = run_checks(tmp_path, skip_lean_axioms=True, skip_project_declarations=True)

    assert any(
        error.path == entry and "not reachable" in error.message for error in errors
    )

    entry.write_text(f"{HEADER}\nimport LeanPool.MyProj.Internal\n")
    errors = run_checks(tmp_path, skip_lean_axioms=True, skip_project_declarations=True)

    assert errors == []


def test_nested_project_wrapper_allows_transitive_imports(tmp_path: Path) -> None:
    """A wrapper can export its registered entry through an intermediate module."""
    _write_minimal_repo(tmp_path)
    _remove_unregistered_module(tmp_path)
    project = tmp_path / "LeanPool" / "MyProj"
    project.mkdir()
    (project / "Internal.lean").write_text(
        f"{HEADER}\n{_project_card(_PROJECT_FIXTURE)}\ndef hello := 1\n"
    )
    (project / "Bridge.lean").write_text(f"{HEADER}\nimport LeanPool.MyProj.Internal\n")
    (tmp_path / "LeanPool" / "MyProj.lean").write_text(
        f"{HEADER}\nimport LeanPool.MyProj.Bridge\n"
    )
    (tmp_path / "LeanPool.lean").write_text(
        "import LeanPool.MyProj\nimport LeanPool.MyProj.Internal\n"
    )
    _write_project_yaml(
        tmp_path, [{"slug": "p", "entry_module": "LeanPool.MyProj.Internal"}]
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True, skip_project_declarations=True)

    assert errors == []


def test_quality_check_rejects_set_option(tmp_path: Path) -> None:
    """Lean files may not override options locally."""
    _write_minimal_repo(tmp_path, "set_option maxHeartbeats 0\n\ndef hello := 1\n")

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("set_option is forbidden" in error.message for error in errors)


def _forbidden_lines() -> list[str]:
    """Lines that put every word of every forbidden pattern in many contexts."""
    words = {
        word
        for _, pattern, _ in FORBIDDEN_TEXT_RULES
        # Blank out escapes first: `\bnolint` holds the word `nolint`.
        for word in re.findall(
            r"[A-Za-z_]{4,}", re.sub(r"\\[a-z]", " ", pattern.pattern)
        )
    }
    contexts = (
        "{}",
        "  {} x",
        "a{}b",
        "x.{}.y",
        "{}'",
        "α{}",
        "#{}",
        "  #{} x",
        "x #{}",
        "#{}!",
        "@[{}]",
        "@[ \t{} c]",
        "KVMap.{}",
        "KVMap.set{}",
        "Options.{}",
        "Option.{}",
        "Option.{}IfNotSet",
        "{}.foo",
        "import {}",
        "  public  import  {}  ",
        "import {}.Data",
        "{} set_option sorry",
        "-- {}",
        '"{}"',
    )
    return [
        "Option.set opts name value",
        "Lean.Option.set opts name value",
        *(context.format(word) for word in sorted(words) for context in contexts),
    ]


def test_literal_search_finds_exactly_what_the_patterns_match(tmp_path: Path) -> None:
    """Skipping lines without a rule's literals never changes what is reported."""
    path = tmp_path / "Sample.lean"
    separators = ("\n", "\r\n", "\x0c", "\u2028", "\n\n")
    text = "".join(
        line + separators[index % len(separators)]
        for index, line in enumerate(_forbidden_lines())
    )
    lines = text.splitlines()
    expected = [
        (number, message or "sorry or admit")
        for number, line in enumerate(lines, start=1)
        for _, pattern, message in FORBIDDEN_TEXT_RULES
        if pattern.search(line)
    ]
    found = [
        (
            error.line,
            "sorry or admit"
            if error.message in {"sorry is forbidden", "admit is forbidden"}
            else error.message,
        )
        for error in _forbidden_text_errors(path, text, lines)
    ]
    assert sorted(found) == sorted(expected)
    reported = {message for _, message in expected}
    assert reported == {
        message or "sorry or admit" for _, _, message in FORBIDDEN_TEXT_RULES
    }


def test_parallel_scan_matches_the_sequential_one(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Worker processes report the same errors and imports, in the same order."""
    _write_minimal_repo(tmp_path)
    for index in range(6):
        body = "import LeanPool.Basic\nset_option x 1\n" if index % 2 else "sorry\n"
        header = HEADER if index % 3 else ""
        path = tmp_path / "LeanPool" / f"Part{index}.lean"
        path.write_text(f"{header}{body}")
    monkeypatch.setenv(WORKERS_VARIABLE, "2")
    sequential = _scan_sources(tmp_path)
    monkeypatch.setattr("lean_pool.quality.PARALLEL_SCAN_FILES", 1)
    assert _scan_sources(tmp_path) == sequential
    assert list(_scan_sources(tmp_path)) == list(sequential)
    assert sequential[tmp_path / "LeanPool.lean"].errors == []
    assert sequential[tmp_path / "LeanPool/Part1.lean"].imports == ["LeanPool.Basic"]
    messages = [error.message for error in sequential[path].errors]
    assert messages == ["set_option is forbidden"]


def test_size_limit_counts_code_lines_only(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Comments and blank lines do not count toward the limit."""
    monkeypatch.setattr("lean_pool.quality.POOL_CODE_LINE_LIMIT", 2)
    _write_minimal_repo(tmp_path, "def a := 1\n\n-- comment\ndef b := 1\n")
    path = tmp_path / "LeanPool" / "Basic.lean"
    assert _scan_source(tmp_path, path).errors == []
    path.write_text(f"{path.read_text()}def c := 1\n")
    [error] = _scan_source(tmp_path, path).errors
    assert error.message == "file has 3 code lines; limit is 2"


def _write_build_log(root: Path, module: str, log: object) -> None:
    """Write what Lake keeps beside one compiled module."""
    path = root / ".lake/build/lib/lean" / (module.replace(".", "/") + ".trace")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"schemaVersion": "2025-09-10", "log": log}))


COMPILER_COMMAND = {
    "level": "trace",
    "message": ".> LEAN_PATH=/pool/.lake lean /pool/LeanPool/Basic.lean -o Basic.olean",
}


def test_build_message_audit_reports_the_printed_suggestion(tmp_path: Path) -> None:
    """A fallback or suggestion is an error at the line the compiler named."""
    _write_minimal_repo(tmp_path)
    fallback = {
        "level": "info",
        "message": "LeanPool/Basic.lean:7:4: Try this:\n  [apply] ring_nf\n\n"
        "The `ring` tactic failed to close the goal.",
    }
    _write_build_log(tmp_path, "LeanPool.Basic", [COMPILER_COMMAND, fallback])
    [error] = _audit_build_messages(tmp_path, ["LeanPool.Basic"])
    assert (error.path, error.line) == (tmp_path / "LeanPool/Basic.lean", 7)
    assert error.message.startswith(
        "prints a message on every build (info): Try this: [apply] ring_nf The `ring`"
    )


@pytest.mark.parametrize(
    "command",
    [
        COMPILER_COMMAND["message"],
        ".> lean LeanPool/Basic.lean -o Basic.olean",
        ".> PATH LEAN_PATH=/a:/b ELAN= /bin/lean /pool/LeanPool/Basic.lean -o x",
    ],
)
def test_build_message_audit_accepts_a_silent_module(
    tmp_path: Path, command: str
) -> None:
    """The compiler command that Lake records for itself is not a message."""
    _write_minimal_repo(tmp_path)
    _write_build_log(
        tmp_path, "LeanPool.Basic", [{"level": "trace", "message": command}]
    )
    assert _audit_build_messages(tmp_path, ["LeanPool.Basic"]) == []


def _lake_compiler_record(checkout: str, lean: str) -> dict[str, str]:
    """Render what Lake 4.35 logs for compiling `LeanPool/Basic.lean`.

    `compileLeanModule` runs `lean` with `LEAN_PATH` as its only variable, and
    `mkCmdLog` joins the pieces with single spaces without quoting any.
    """
    build = f"{checkout}/.lake/build"
    search = f"{checkout}/.lake/packages/mathlib/.lake/build/lib/lean:{build}/lib/lean"
    arguments = [
        f"{checkout}/LeanPool/Basic.lean",
        f"-o {build}/lib/lean/LeanPool/Basic.olean",
        f"-i {build}/lib/lean/LeanPool/Basic.ilean",
        f"-c {build}/ir/LeanPool/Basic.c",
        f"--setup {build}/ir/LeanPool/Basic.setup.json",
        "--json",
    ]
    message = f".> LEAN_PATH={search} {lean} {' '.join(arguments)}"
    return {"level": "trace", "message": message}


SPACED_LEAN = "/home/Jane Doe/.elan/toolchains/lean 4/bin/lean"


def test_build_message_audit_reads_a_checkout_and_toolchain_with_spaces(
    tmp_path: Path,
) -> None:
    """Lake quotes nothing, so spaces in its paths must not hide the record."""
    root = tmp_path / "pool with space"
    root.mkdir()
    _write_minimal_repo(root)
    record = _lake_compiler_record(root.as_posix(), SPACED_LEAN)
    _write_build_log(root, "LeanPool.Basic", [record])
    assert _audit_build_messages(root, ["LeanPool.Basic"]) == []
    noise = {"level": "info", "message": "LeanPool/Basic.lean:7:4: Try this: simp"}
    _write_build_log(root, "LeanPool.Basic", [record, noise])
    [error] = _audit_build_messages(root, ["LeanPool.Basic"])
    assert error.message == "prints a message on every build (info): Try this: simp"


def test_build_message_audit_reads_windows_paths_with_spaces() -> None:
    """Backslash separators and a drive letter name the same compiler run."""
    record = _lake_compiler_record(
        "C:/Users/Jane Doe/pool", "C:/Users/Jane Doe/.elan/bin/lean.exe"
    )
    record["message"] = record["message"].replace("/", "\\")
    assert _is_compiler_command(record, "LeanPool/Basic.lean")


@pytest.mark.parametrize(
    "command",
    [
        ".> echo /bin/lean LeanPool/Basic.lean",
        ".> /usr/bin/cp /bin/lean /pool with space/LeanPool/Basic.lean",
        ".> /bin/lean /y/Other.lean -o /pool with space/LeanPool/Basic.lean",
        ".> /bin/lean -o /pool with space/LeanPool/Basic.lean",
        ".> /bin/lean /pool with space/NotLeanPool/Basic.lean",
        ".> echo x > /bin/lean /pool with space/LeanPool/Basic.lean",
        ".> /bin/leanir /pool with space/LeanPool/Basic.lean",
    ],
)
def test_build_message_audit_rejects_other_commands_with_spaced_paths(
    command: str,
) -> None:
    """Allowing spaces in paths must not let another command pass as the compiler."""
    entry = {"level": "trace", "message": command}
    assert not _is_compiler_command(entry, "LeanPool/Basic.lean")


def test_build_message_audit_reports_other_commands_beside_the_compiler(
    tmp_path: Path,
) -> None:
    """A command that only mentions the source is not the compiler's record."""
    _write_minimal_repo(tmp_path)
    other = {"level": "trace", "message": ".> printf %s LeanPool/Basic.lean"}
    _write_build_log(tmp_path, "LeanPool.Basic", [COMPILER_COMMAND, other])
    [error] = _audit_build_messages(tmp_path, ["LeanPool.Basic"])
    assert error.message == (
        "prints a message on every build (trace): .> printf %s LeanPool/Basic.lean"
    )


@pytest.mark.parametrize(
    "log",
    [
        None,
        "not a list",
        ["not an entry"],
        [],
        [{"level": "info", "message": "no compiler command recorded"}],
        [{"level": "trace"}],
        [{"level": "trace", "message": 17}],
        [{"level": "trace", "message": "ordinary non-command trace record"}],
        [
            {
                "level": "trace",
                "message": ".> lean /pool/LeanPool/Other.lean -o Other.olean",
            }
        ],
        [{"level": "trace", "message": ".> echo LeanPool/Basic.lean"}],
        [{"level": "trace", "message": ".> lean Other.lean -o LeanPool/Basic.lean"}],
        [
            {
                "level": "trace",
                "message": "lean /pool/LeanPool/Basic.lean -o Basic.olean",
            }
        ],
        [COMPILER_COMMAND, {"level": "info"}],
        [COMPILER_COMMAND, {"message": "no level"}],
    ],
)
def test_build_message_audit_fails_without_a_recognised_log(
    tmp_path: Path, log: object
) -> None:
    """A missing log or a changed format must not look like a silent build."""
    _write_minimal_repo(tmp_path)
    if log is not None:
        _write_build_log(tmp_path, "LeanPool.Basic", log)
    [error] = _audit_build_messages(tmp_path, ["LeanPool.Basic"])
    assert error.message == "build log is missing or unreadable"
    (tmp_path / ".lake/build/lib/lean/LeanPool").mkdir(parents=True, exist_ok=True)
    (tmp_path / ".lake/build/lib/lean/LeanPool/Basic.trace").write_text("{broken")
    [error] = _audit_build_messages(tmp_path, ["LeanPool.Basic"])
    assert error.message == "build log is missing or unreadable"


@pytest.mark.parametrize("level", ["warning", "error", "unexpected", "trace"])
def test_build_message_audit_rejects_every_other_level(
    tmp_path: Path, level: str
) -> None:
    """Only the record of this module's compiler run is exempt, whatever its level."""
    _write_minimal_repo(tmp_path)
    entry = {"level": level, "message": "printed from a custom elaborator"}
    _write_build_log(tmp_path, "LeanPool.Basic", [COMPILER_COMMAND, entry])
    [error] = _audit_build_messages(tmp_path, ["LeanPool.Basic"])
    assert (error.path, error.line) == (tmp_path / "LeanPool/Basic.lean", 1)
    assert error.message == (
        f"prints a message on every build ({level}): printed from a custom elaborator"
    )


def test_unbuilt_pool_reports_one_missing_build(tmp_path: Path) -> None:
    """Without any build the audit asks for one, not once per module."""
    _write_minimal_repo(tmp_path)
    [error] = _check_build_messages(tmp_path)
    assert "no build logs found" in error.message


def test_quality_check_rejects_programmatic_option_manipulation(
    tmp_path: Path,
) -> None:
    """The PR #278 bypass — `withOptions` in an elaborator — is rejected."""
    _write_minimal_repo(
        tmp_path,
        "elab_rules : command\n"
        "  | `(lrat_semantic) => do\n"
        "      Command.liftTermElabM do\n"
        "        withOptions (fun options => options.set `maxRecDepth"
        " (100000 : Nat)) do\n"
        "          pure ()\n"
        "\n"
        "def hello := 1\n",
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any(
        "programmatic option manipulation is forbidden" in error.message
        for error in errors
    )
    assert any(
        "gated option name in code is forbidden" in error.message for error in errors
    )


def test_quality_check_rejects_gated_option_name_in_code(tmp_path: Path) -> None:
    """Receiver-variable spellings like `opts.set` cannot slip through."""
    _write_minimal_repo(
        tmp_path,
        "def tweak (opts : Lean.Options) : Lean.Options :=\n"
        "  opts.set `maxHeartbeats 400000\n"
        "\n"
        "def hello := 1\n",
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any(
        "gated option name in code is forbidden" in error.message for error in errors
    )


def test_quality_check_rejects_linter_option_name_in_code(tmp_path: Path) -> None:
    """Backtick-quoted linter option names are programmatic waiver material."""
    _write_minimal_repo(
        tmp_path,
        "def waiver := `linter.unusedVariables\n\ndef hello := 1\n",
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any(
        "gated option name in code is forbidden" in error.message for error in errors
    )


def test_quality_check_allows_option_names_in_comments_and_identifiers(
    tmp_path: Path,
) -> None:
    """Option talk in comments and names like `maxRecDepth_bound` are fine."""
    _write_minimal_repo(
        tmp_path,
        "-- a large `decide`; upstream increases `maxHeartbeats` to avoid timeouts\n"
        "/- `withOptions` and `set_option maxRecDepth` are banned here. -/\n"
        "theorem maxRecDepth_bound : 1 = 1 := rfl\n"
        "\n"
        "def hello := 1\n",
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert not any(
        "programmatic option manipulation" in error.message for error in errors
    )
    assert not any("gated option name" in error.message for error in errors)


def test_parse_option_audit_output_reports_findings(tmp_path: Path) -> None:
    """Environment-audit findings map to the module's file with the detail."""
    stdout = (
        "LEANPOOL_OPTION_AUDIT|LeanPool.Evil.Lrat|Evil.elabRule|references "
        "forbidden option-manipulating constants: "
        "Lean.MonadWithOptions.withOptions; embeds forbidden gated option "
        'name "maxRecDepth"\n'
        "LEANPOOL_OPTION_AUDIT_COMPLETE\n"
    )

    errors = _parse_option_audit_output(tmp_path, stdout, "")

    assert len(errors) == 1
    assert errors[0].path == tmp_path / "LeanPool" / "Evil" / "Lrat.lean"
    assert (
        "Evil.elabRule references forbidden option-manipulating constants"
        in errors[0].message
    )


def test_parse_option_audit_output_accepts_clean_run(tmp_path: Path) -> None:
    """A completed audit with no findings yields no errors."""
    assert not _parse_option_audit_output(
        tmp_path, "LEANPOOL_OPTION_AUDIT_COMPLETE\n", ""
    )


def test_parse_option_audit_output_fails_closed_without_marker(tmp_path: Path) -> None:
    """A crashed or non-compiling audit must fail the run, not pass silently."""
    errors = _parse_option_audit_output(tmp_path, "", "error: script broke\nmore")

    assert len(errors) == 1
    assert "option-manipulation audit did not complete" in errors[0].message
    assert "error: script broke" in errors[0].message


def test_quality_check_rejects_nolint_attribute(tmp_path: Path) -> None:
    """Lean files may not waive linters with `@[nolint ...]`."""
    _write_minimal_repo(
        tmp_path,
        "@[nolint unusedArguments]\ndef hello (_n : Nat) := 1\n",
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("nolint waiver is forbidden" in error.message for error in errors)


def test_quality_check_rejects_nolint_command(tmp_path: Path) -> None:
    """Lean files may not waive linters with `attribute [nolint ...]`."""
    _write_minimal_repo(
        tmp_path,
        "def hello := 1\nattribute [nolint docBlame] hello\n",
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("nolint waiver is forbidden" in error.message for error in errors)


def test_quality_check_rejects_style_linter_allowlist_entry(tmp_path: Path) -> None:
    """The style-linter allowlist file may not carry active entries."""
    _write_minimal_repo(tmp_path)
    (tmp_path / "scripts").mkdir()
    (tmp_path / "scripts" / "nolints-style.txt").write_text(
        "-- comments are fine\nLeanPool/Basic.lean:12\n"
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("style linter waiver is forbidden" in error.message for error in errors)


def test_quality_check_rejects_unreachable_lean_file(tmp_path: Path) -> None:
    """Every Lean file under LeanPool must be imported by LeanPool.lean."""
    _write_minimal_repo(tmp_path)
    (tmp_path / "LeanPool" / "Extra.lean").write_text(f"{HEADER}\ndef extra := 1\n")

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("not reachable" in error.message for error in errors)


def test_quality_check_requires_direct_project_entry_import(tmp_path: Path) -> None:
    """Transitive reachability does not replace a root import for each project."""
    _write_minimal_repo(tmp_path, "def baseHello := 1\n")
    wrapper = tmp_path / "LeanPool" / "Wrapper"
    wrapper.mkdir()
    (tmp_path / "LeanPool.lean").write_text(
        "import LeanPool.Basic\nimport LeanPool.Wrapper.Internal\n"
    )
    (wrapper / "Internal.lean").write_text(f"{HEADER}\nimport LeanPool.MyProj\n")
    card = _project_card(_PROJECT_FIXTURE)
    (tmp_path / "LeanPool" / "MyProj.lean").write_text(
        f"{HEADER}\n\n{card}\n\ndef hello := 1\n"
    )
    _write_project_yaml(tmp_path, [{"slug": "p", "entry_module": "LeanPool.MyProj"}])

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert not any("not reachable" in error.message for error in errors)
    assert any(
        "project entry module LeanPool.MyProj is not imported by LeanPool.lean"
        in error.message
        for error in errors
    )


def test_quality_check_rejects_missing_project_metadata(tmp_path: Path) -> None:
    """Project metadata is required even before there are projects."""
    _write_minimal_repo(tmp_path)
    (tmp_path / "LeanPool" / "projects.yml").unlink()

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("missing LeanPool/projects.yml" in error.message for error in errors)


def test_quality_check_rejects_top_level_project_missing_from_metadata(
    tmp_path: Path,
) -> None:
    """Every direct `LeanPool.Foo` project module must be registered."""
    _write_minimal_repo(tmp_path)
    (tmp_path / "LeanPool.lean").write_text(
        "import LeanPool.Basic\nimport LeanPool.MyProj\n"
    )
    (tmp_path / "LeanPool" / "MyProj.lean").write_text(
        f"{HEADER}\nimport LeanPool.Basic\n\ndef project_decl := hello\n"
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("LeanPool.MyProj missing from projects.yml" in e.message for e in errors)


def test_quality_check_allows_extra_documented_main_results(tmp_path: Path) -> None:
    """`main_results` may document more results than the compact card list."""
    _write_minimal_repo(tmp_path)
    (tmp_path / "LeanPool.lean").write_text(
        "import LeanPool.Basic\nimport LeanPool.MyProj\n"
    )
    card = _project_card(_PROJECT_FIXTURE)
    (tmp_path / "LeanPool" / "MyProj.lean").write_text(
        f"{HEADER}\nimport LeanPool.Basic\n\n{card}\n"
        "def hello : Nat := 1\n"
        "def extra : Nat := 2\n"
    )
    _write_project_yaml(tmp_path, [{"slug": "p", "entry_module": "LeanPool.MyProj"}])
    projects = tmp_path / "LeanPool" / "projects.yml"
    projects.write_text(
        projects.read_text().replace(
            "    tags: [test]\n",
            "      - declaration: extra\n"
            "        informal: Another documented result.\n"
            "    tags: [test]\n",
        )
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert not any(
        "main_results missing main declarations" in e.message for e in errors
    )


def test_quality_check_finds_prefixed_declarations(tmp_path: Path) -> None:
    """The axiom audit declaration parser handles common Lean prefixes."""
    _write_minimal_repo(
        tmp_path,
        "@[simp] theorem decorated_identity (n : Nat) : n = n := rfl\n",
    )

    declarations = _parse_declarations(tmp_path)

    assert any(declaration.name == "decorated_identity" for declaration in declarations)


def test_quality_check_parses_declaration_with_prime_suffix(tmp_path: Path) -> None:
    r"""Trailing primes must survive declaration parsing.

    Regression: the original regex used `\b` after `[A-Za-z_][A-Za-z0-9_'.]*`,
    but `\b` does not treat `'` as a word character, so `lemma foo'` was
    parsed as `foo` and the subsequent `#print axioms` audit failed with
    `unknown constant`.
    """
    _write_minimal_repo(tmp_path, "theorem foo' (n : Nat) : n = n := rfl\n")

    declarations = _parse_declarations(tmp_path)

    assert any(declaration.name == "foo'" for declaration in declarations)
    assert not any(declaration.name == "foo" for declaration in declarations)


def test_quality_check_parses_unicode_declaration_name(tmp_path: Path) -> None:
    """Unicode in declaration names (subscripts, Greek) must not be truncated.

    Regression: an ASCII-only `[A-Za-z0-9_'.]` name pattern parsed `c₀_pos`
    as `c`, so the `#print axioms` audit then failed with `unknown constant`.
    """
    _write_minimal_repo(tmp_path, "theorem c₀_pos (n : Nat) : n = n := rfl\n")

    declarations = _parse_declarations(tmp_path)

    assert any(declaration.name == "c₀_pos" for declaration in declarations)
    assert not any(declaration.name == "c" for declaration in declarations)


def test_quality_check_strips_root_escape_from_declaration_name(tmp_path: Path) -> None:
    """`theorem _root_.Foo.bar` is recorded as `Foo.bar`, not the escaped form.

    Regression: the escape prefix was kept, so the audit emitted
    `#print axioms _root_._root_.Foo.bar` and failed.
    """
    _write_minimal_repo(
        tmp_path,
        "namespace Ns\ntheorem _root_.Foo.bar : True := trivial\nend Ns\n",
    )

    names = {declaration.name for declaration in _parse_declarations(tmp_path)}

    assert "Foo.bar" in names
    assert "_root_.Foo.bar" not in names
    assert "Ns.Foo.bar" not in names


def test_quality_check_section_inside_namespace_keeps_namespace(
    tmp_path: Path,
) -> None:
    """A `section ... end` nested in a `namespace` must not pop the namespace.

    Regression: `end <section>` popped the enclosing namespace, so every
    declaration after the first nested section was recorded unqualified and the
    `#print axioms` audit then failed with `unknown constant`.
    """
    _write_minimal_repo(
        tmp_path,
        "namespace Ns\n"
        "section A\n"
        "theorem before : True := trivial\n"
        "end A\n"
        "section B\n"
        "theorem after : True := trivial\n"
        "end B\n"
        "end Ns\n",
    )

    names = {declaration.name for declaration in _parse_declarations(tmp_path)}

    assert "Ns.before" in names
    assert "Ns.after" in names
    assert "before" not in names
    assert "after" not in names


def test_quality_check_dotted_name_inside_namespace_is_qualified(
    tmp_path: Path,
) -> None:
    """`theorem Foo.bar` inside `namespace Ns` is recorded as `Ns.Foo.bar`.

    Regression: dotted declaration names skipped namespace qualification, so the
    audit emitted `#print axioms _root_.Foo.bar` (the unqualified name) and
    failed even though the real declaration is `Ns.Foo.bar`.
    """
    _write_minimal_repo(
        tmp_path,
        "namespace Ns\ntheorem Foo.bar : True := trivial\nend Ns\n",
    )

    names = {declaration.name for declaration in _parse_declarations(tmp_path)}

    assert "Ns.Foo.bar" in names
    assert "Foo.bar" not in names


def test_quality_check_rejects_oversized_file(tmp_path: Path) -> None:
    """Files over the 10000-line cap fail; there is no waiver."""
    _write_minimal_repo(tmp_path)
    body = "def x := 0\n" * 10001
    (tmp_path / "LeanPool" / "Basic.lean").write_text(f"{HEADER}\n{body}")

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("limit is 10000" in error.message for error in errors)


def test_quality_check_does_not_honor_size_marker(tmp_path: Path) -> None:
    """The old `-- size-limit-ok:` waiver is gone: the marker has no effect."""
    _write_minimal_repo(tmp_path)
    body = "-- size-limit-ok: should be ignored\n" + "def x := 0\n" * 10001
    (tmp_path / "LeanPool" / "Basic.lean").write_text(f"{HEADER}\n{body}")

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("limit is 10000" in error.message for error in errors)


_PROJECT_FIXTURE = {
    "slug": "p",
    "title": "Test Project",
    "summary": "A test project.",
    "branch": "test mathematics",
    "entry_module": "LeanPool.MyProj",
    "authors": ["Test Author"],
    "source": {"arxiv": "1234.5678"},
    "license": "Apache-2.0",
    "status": "verified",
    "provenance": "human",
    "main_declarations": ["hello"],
    "main_results": [{"declaration": "hello", "informal": "A test result."}],
    "tags": ["test"],
    "msc": ["00A35"],
}


def test_project_card_keeps_short_declarations_on_one_line() -> None:
    """Short headline lists retain their existing generated representation."""
    assert "\nMain declarations: `hello`\n" in _project_card(_PROJECT_FIXTURE)


def test_project_card_wraps_main_declarations(tmp_path: Path) -> None:
    """Long headline lists wrap intact identifiers and remain current on rewrite."""
    declarations = [f"Example.result_{index}_" + "x" * 60 for index in range(3)]
    project = {**_PROJECT_FIXTURE, "main_declarations": declarations}
    card = _project_card(project)
    lines = card.splitlines()
    start = next(
        i for i, line in enumerate(lines) if line.startswith("Main declarations:")
    )
    end = next(i for i, line in enumerate(lines) if line.startswith("Tags:"))
    headlines = lines[start:end]
    assert len(headlines) > 1
    assert all(len(line) <= 100 for line in headlines)
    assert all(line.startswith("  ") for line in headlines[1:])
    assert " ".join(line.strip() for line in headlines) == (
        "Main declarations: " + ", ".join(f"`{name}`" for name in declarations)
    )

    entry = tmp_path / "MyProj.lean"
    attribution = "/-!\n## Attribution\nRetain this separate docstring.\n-/\n"
    entry.write_text(f"{HEADER}\nimport LeanPool.Basic\n\n{attribution}")
    _write_project_card(entry, card)
    generated = entry.read_text()
    assert _card_is_current(generated, card)
    assert attribution in generated
    assert not _card_is_current(generated.replace(declarations[0], "different"), card)
    _write_project_card(entry, card)
    assert entry.read_text() == generated


def test_project_card_does_not_split_overlong_identifiers() -> None:
    """An unsplittable identifier is preserved rather than producing a broken link."""
    declaration = "Example." + "x" * 110
    card = _project_card({**_PROJECT_FIXTURE, "main_declarations": [declaration]})
    assert f"`{declaration}`" in card


def test_write_project_card_inserts_card_after_imports(tmp_path: Path) -> None:
    """The card writer must place the card after imports, not before them.

    Regression: the previous implementation inserted the card right after
    the copyright header — Lean then rejected the file with "invalid
    'import' command, it must be used in the beginning of the file" because
    the imports came after a non-import block.
    """
    entry = tmp_path / "MyProj.lean"
    entry.write_text(
        f"{HEADER}\nimport Mathlib.Tactic\nimport Mathlib.Data.Nat.Basic\n\n"
        "def hello : Nat := 1\n"
    )
    _write_project_card(entry, _project_card(_PROJECT_FIXTURE))
    text = entry.read_text()
    header_end = text.find("-/") + 2
    body = text[header_end:].lstrip("\n")
    assert body.startswith("import "), (
        "imports must come immediately after the copyright header; got:\n" + body[:200]
    )
    assert "/-!\n# Test Project" in text
    assert text.index("import ") < text.index("/-!\n# Test Project"), (
        "the project card must come AFTER the import block"
    )


def test_write_project_card_replaces_existing_card(tmp_path: Path) -> None:
    """Running the writer again with a changed source must not double the card.

    Regression: the previous implementation only stripped a card sitting
    immediately after the copyright header. A card living in the canonical
    post-imports location was left alone, so a writer run after a source
    edit produced two cards in the same file.
    """
    entry = tmp_path / "MyProj.lean"
    initial = _project_card(_PROJECT_FIXTURE)
    entry.write_text(
        f"{HEADER}\nimport Mathlib.Tactic\n\n{initial}\n\ndef hello : Nat := 1\n"
    )
    updated_fixture = {**_PROJECT_FIXTURE, "source": {"doi": "10.0/x.y"}}
    _write_project_card(entry, _project_card(updated_fixture))
    text = entry.read_text()
    assert text.count("/-!\n# Test Project") == 1, (
        "there should be exactly one project card; got:\n" + text
    )
    assert "Source: doi:10.0/x.y" in text
    assert "Source: arxiv:1234.5678" not in text


def test_project_card_lists_all_source_identifiers() -> None:
    """A project with several source keys renders them all, in arxiv/doi/url order."""
    project = {**_PROJECT_FIXTURE, "source": {"doi": "10.0/x.y", "arxiv": "1234.5678"}}
    assert "Source: arxiv:1234.5678, doi:10.0/x.y" in _project_card(project)


def test_write_project_card_moves_misplaced_card(tmp_path: Path) -> None:
    """A file written by the old buggy writer (card before imports) is repaired.

    Regression: when bumping/repairing files left by the previous writer,
    the current writer must produce a Lean-valid file (imports first) even
    when it finds the card in the wrong place.
    """
    entry = tmp_path / "MyProj.lean"
    card = _project_card(_PROJECT_FIXTURE)
    # buggy old layout: card BEFORE imports (Lean rejects this)
    entry.write_text(
        f"{HEADER}\n{card}\n\nimport Mathlib.Tactic\n\ndef hello : Nat := 1\n"
    )
    _write_project_card(entry, _project_card(_PROJECT_FIXTURE))
    text = entry.read_text()
    assert text.index("import Mathlib.Tactic") < text.index("/-!\n# Test Project"), (
        "after rewriting, imports must precede the project card; got:\n" + text
    )
    assert text.count("/-!\n# Test Project") == 1


def test_quality_check_accepts_project_card_after_imports(tmp_path: Path) -> None:
    """Regression test for e161b8c: project card may follow imports.

    Mathlib convention places imports between the file header and the module
    docstring. The earlier check required the docstring at byte offset 0 of the
    body and rejected this layout.
    """
    _write_minimal_repo(tmp_path)
    (tmp_path / "LeanPool.lean").write_text(
        "import LeanPool.Basic\nimport LeanPool.MyProj\n"
    )
    card = _project_card(_PROJECT_FIXTURE)
    (tmp_path / "LeanPool" / "MyProj.lean").write_text(
        f"{HEADER}\nimport LeanPool.Basic\n\n{card}\ndef hello : Nat := 1\n"
    )
    _write_project_yaml(tmp_path, [{"slug": "p", "entry_module": "LeanPool.MyProj"}])

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    # The project-card position check must accept this layout. (lake env lean
    # for the declarations check fails in the test sandbox; that's unrelated.)
    assert not any("project card for p is out of date" in e.message for e in errors)


def test_project_declarations_are_queued_once_with_and_without_cache(
    tmp_path: Path,
) -> None:
    """Queued declaration checks still run per project and only passes are reused."""
    _write_minimal_repo(tmp_path)
    _remove_unregistered_module(tmp_path)
    (tmp_path / "LeanPool.lean").write_text("import LeanPool.MyProj\n")
    card = _project_card(_PROJECT_FIXTURE)
    (tmp_path / "LeanPool" / "MyProj.lean").write_text(
        f"{HEADER}\n{card}\ndef hello : Nat := 1\n"
    )
    _write_project_yaml(tmp_path, [{"slug": "p", "entry_module": "LeanPool.MyProj"}])
    failure = _QualityError(tmp_path / "card.yaml", 1, "declarations do not check")
    directory = tmp_path / ".lake/validation-cache/v1"
    with patch(
        "lean_pool.quality._check_project_declarations", return_value=[failure]
    ) as declarations:
        assert run_checks(tmp_path, skip_lean_axioms=True) == [failure]
        cache = ValidationCache(tmp_path, directory)
        assert run_checks(tmp_path, skip_lean_axioms=True, validation_cache=cache) == [
            failure
        ]
        assert "declarations:LeanPool.MyProj" not in cache.used
        assert declarations.call_count == 2
        assert {call.args[2]["slug"] for call in declarations.call_args_list} == {"p"}
        declarations.return_value = []
        cache = ValidationCache(tmp_path, directory)
        assert run_checks(tmp_path, skip_lean_axioms=True, validation_cache=cache) == []
        cache.save()
        cache = ValidationCache(tmp_path, directory)
        assert run_checks(tmp_path, skip_lean_axioms=True, validation_cache=cache) == []
        assert declarations.call_count == 3
        assert cache.hits == 1


def test_quality_check_falls_back_when_lake_missing(tmp_path: Path) -> None:
    """A missing `lake` binary yields a single advisory error, not a crash.

    The python_ci job runs without a Lean toolchain, so the subprocess
    that invokes ``lake env lean`` raises ``FileNotFoundError``. The
    quality module must catch that and emit a clear "skipped" message
    rather than aborting the whole run.
    """
    _write_minimal_repo(tmp_path)
    (tmp_path / "LeanPool.lean").write_text(
        "import LeanPool.Basic\nimport LeanPool.MyProj\n"
    )
    card = _project_card(_PROJECT_FIXTURE)
    (tmp_path / "LeanPool" / "MyProj.lean").write_text(
        f"{HEADER}\nimport LeanPool.Basic\n\n{card}\ndef hello : Nat := 1\n"
    )
    _write_project_yaml(tmp_path, [{"slug": "p", "entry_module": "LeanPool.MyProj"}])

    with patch(
        "lean_pool.quality.subprocess.run",
        side_effect=FileNotFoundError("[Errno 2] No such file or directory: 'lake'"),
    ):
        errors = run_checks(tmp_path)

    messages = [error.message for error in errors]
    assert any("`lake` not found" in message for message in messages)


def test_quality_check_rejects_non_verified_status(tmp_path: Path) -> None:
    """Only `status: verified` projects may merge; `draft` is not accepted."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [{"slug": "p", "entry_module": "LeanPool.Basic", "status": "draft"}],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("invalid status" in error.message for error in errors)


def test_quality_check_requires_license(tmp_path: Path) -> None:
    """Every project entry must declare a `license` field."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(tmp_path, [{"slug": "p", "entry_module": "LeanPool.Basic"}])
    projects = tmp_path / "LeanPool" / "projects.yml"
    projects.write_text(projects.read_text().replace("    license: Apache-2.0\n", ""))

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any(
        "missing fields" in error.message and "license" in error.message
        for error in errors
    )


def test_quality_check_rejects_non_permissive_license(tmp_path: Path) -> None:
    """Only permissive SPDX licenses (Apache-2.0 or MIT) are accepted."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [{"slug": "p", "entry_module": "LeanPool.Basic", "license": "GPL-3.0"}],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("invalid license" in error.message for error in errors)


def test_quality_check_requires_provenance(tmp_path: Path) -> None:
    """Every project entry must declare a `provenance` field."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(tmp_path, [{"slug": "p", "entry_module": "LeanPool.Basic"}])
    projects = tmp_path / "LeanPool" / "projects.yml"
    projects.write_text(projects.read_text().replace("    provenance: human\n", ""))

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any(
        "missing fields" in error.message and "provenance" in error.message
        for error in errors
    )


def test_quality_check_rejects_invalid_provenance(tmp_path: Path) -> None:
    """Provenance must be one of `human`, `AI`, or `mix`."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [{"slug": "p", "entry_module": "LeanPool.Basic", "provenance": "robot"}],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("invalid provenance" in error.message for error in errors)


def _axiom_output(
    declarations: list[dict],
    modules: list[str] | None = None,
) -> str:
    """Encode the environment audit's line-oriented JSON protocol."""
    modules = modules if modules is not None else ["LeanPool.Basic"]
    complete = {
        "kind": "complete",
        "modules": modules,
        "declarations": len(declarations),
    }
    return "".join(
        "LEANPOOL_AXIOM_AUDIT|" + json.dumps(record) + "\n"
        for record in [*declarations, complete]
    )


def _axiom_record(name: str = "foo", axioms: list[str] | None = None) -> dict:
    """Construct a declaration record with a compiler-provided source location."""
    return {
        "kind": "declaration",
        "module": "LeanPool.Basic",
        "name": name,
        "line": 12,
        "axioms": axioms if axioms is not None else [],
    }


@pytest.mark.parametrize("name", ["foo", "Ns.foo'", "Ns.odd name|with punctuation"])
@pytest.mark.parametrize("axioms", [[], ["propext", "Classical.choice", "Quot.sound"]])
def test_axiom_audit_accepts_allowed_results(
    tmp_path: Path, name: str, axioms: list[str]
) -> None:
    """JSON records need no Lean-name or pretty-printer parsing."""
    output = _axiom_output([_axiom_record(name, axioms)])
    assert _parse_axiom_output(tmp_path, ["LeanPool.Basic"], output) == []


def test_axiom_audit_accepts_empty_module(tmp_path: Path) -> None:
    """An explicitly completed module with no public declarations is valid."""
    assert _parse_axiom_output(tmp_path, ["LeanPool.Basic"], _axiom_output([])) == []


@pytest.mark.parametrize(
    "output",
    [
        "",
        "LEANPOOL_AXIOM_AUDIT|{broken JSON\n",
        "LEANPOOL_AXIOM_AUDIT|[]\n",
        _axiom_output([_axiom_record()]).splitlines()[0] + "\n",
        _axiom_output([]).replace('"declarations": 0', '"declarations": 1'),
        _axiom_output([], ["LeanPool.Other"]),
        _axiom_output([_axiom_record(), _axiom_record()]),
        _axiom_output([{**_axiom_record(), "module": "Mathlib.Other"}]),
        _axiom_output([{**_axiom_record(), "line": -1}]),
        _axiom_output([{**_axiom_record(), "axioms": "sorryAx"}]),
        _axiom_output([{**_axiom_record(), "axioms": [None]}]),
    ],
)
def test_axiom_audit_rejects_incomplete_or_invalid_output(
    tmp_path: Path, output: str
) -> None:
    """Malformed, partial, duplicate, or out-of-scope results fail closed."""
    errors = _parse_axiom_output(tmp_path, ["LeanPool.Basic"], output)
    assert errors
    assert "did not complete" in errors[0].message


def test_axiom_audit_rejects_nonzero_exit_with_completion(tmp_path: Path) -> None:
    """A completion marker cannot conceal a subprocess failure."""
    errors = _parse_axiom_output(
        tmp_path, ["LeanPool.Basic"], _axiom_output([]), "import failed", 1
    )
    assert len(errors) == 1
    assert "import failed" in errors[0].message


def test_axiom_audit_uses_environment_not_source_parser(tmp_path: Path) -> None:
    """Only module names are passed to Lean; source declaration parsing is unused."""
    with (
        patch("lean_pool.quality._declarations_in", side_effect=AssertionError),
        patch(
            "lean_pool.quality.subprocess.run",
            return_value=subprocess.CompletedProcess(
                [], 0, _axiom_output([_axiom_record()]), ""
            ),
        ) as run,
    ):
        assert _audit_axioms(tmp_path, ["LeanPool.Basic"]) == []
    command = run.call_args.args[0]
    assert command[:4] == ["lake", "env", "lean", "--run"]
    assert json.loads(run.call_args.kwargs["input"]) == ["LeanPool.Basic"]
    assert len(command) == 5
    assert not Path(command[4]).exists()


def test_axiom_audit_missing_lake_fails_closed(tmp_path: Path) -> None:
    """A missing toolchain is an audit failure, not an implicit pass."""
    with patch("lean_pool.quality.subprocess.run", side_effect=FileNotFoundError):
        errors = _audit_axioms(tmp_path, ["LeanPool.Basic"])
    assert len(errors) == 1
    assert "failed" in errors[0].message


def test_quality_check_rejects_duplicate_slug(tmp_path: Path) -> None:
    """Two projects sharing a slug must be rejected."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [
            {"slug": "p", "entry_module": "LeanPool.Basic"},
            {"slug": "p", "entry_module": "LeanPool.Other"},
        ],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any(
        "duplicate `slug`" in error.message and "'p'" in error.message
        for error in errors
    )


def test_quality_check_rejects_duplicate_entry_module(tmp_path: Path) -> None:
    """Two projects sharing an entry_module must be rejected."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [
            {"slug": "a", "entry_module": "LeanPool.Basic"},
            {"slug": "b", "entry_module": "LeanPool.Basic"},
        ],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("duplicate `entry_module`" in error.message for error in errors)


def test_quality_check_rejects_out_of_order_header(tmp_path: Path) -> None:
    """The Copyright/License/Authors lines must appear in the documented order."""
    _write_minimal_repo(tmp_path)
    out_of_order = (
        "/-\n"
        "Authors: Test Author\n"
        "Copyright (c) 2026 Test Author. All rights reserved.\n"
        "Released under Apache 2.0 license as described in the file LICENSE.\n"
        "-/\n"
    )
    (tmp_path / "LeanPool" / "Basic.lean").write_text(
        f"{out_of_order}\ndef hello := 1\n"
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("malformed file header" in error.message for error in errors)


def test_quality_check_rejects_adhoc_metadata_in_header(tmp_path: Path) -> None:
    """Source/MSC/Tags/Status belong in projects.yml, not in file headers."""
    _write_minimal_repo(tmp_path)
    bad_header = (
        "/-\n"
        "Copyright (c) 2026 Test Author. All rights reserved.\n"
        "Released under Apache 2.0 license as described in the file LICENSE.\n"
        "Authors: Test Author\n"
        "Source: arxiv:1234.5678\n"
        "-/\n"
    )
    (tmp_path / "LeanPool" / "Basic.lean").write_text(f"{bad_header}\ndef hello := 1\n")

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("malformed file header" in error.message for error in errors)


def test_quality_check_rejects_extra_axiom_status(tmp_path: Path) -> None:
    """`extra-axiom` status was previously valid; only `verified` is now accepted."""
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [{"slug": "p", "entry_module": "LeanPool.Basic", "status": "extra-axiom"}],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("invalid status" in error.message for error in errors)


def test_quality_check_rejects_source_without_github_repo(tmp_path: Path) -> None:
    """Every project source must name its upstream GitHub repo.

    Without `source.github_repo` the partial-port audit silently skips the
    project, so the quality check has to reject the omission instead.
    """
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [{"slug": "p", "entry_module": "LeanPool.Basic", "github_repo": None}],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("github_repo" in error.message for error in errors)


def test_quality_check_rejects_malformed_github_repo(tmp_path: Path) -> None:
    """A `github_repo` that is not an `owner/name` slug is rejected too.

    The partial-port audit's repo regex would reject the value and skip the
    project, so the quality check must reject the same shapes.
    """
    _write_minimal_repo(tmp_path)
    _write_project_yaml(
        tmp_path,
        [{"slug": "p", "entry_module": "LeanPool.Basic", "github_repo": "not-a-slug"}],
    )

    errors = run_checks(tmp_path, skip_lean_axioms=True)

    assert any("github_repo" in error.message for error in errors)


@pytest.mark.parametrize("proof", ["sorry", "by sorry", "by admit", "⟨sorry, trivial⟩"])
def test_quality_check_rejects_unproved_terms(tmp_path: Path, proof: str) -> None:
    """Completed projects reject proof holes in every source form."""
    _write_minimal_repo(tmp_path, f"theorem unfinished : True := {proof}\n")
    errors = run_checks(tmp_path, skip_lean_axioms=True)
    assert any(
        error.message in {"sorry is forbidden", "admit is forbidden"}
        for error in errors
    )


def test_axiom_audit_rejects_sorry_axiom(tmp_path: Path) -> None:
    """A compiled proof hole fails even when textual checks cannot see it."""
    errors = _parse_axiom_output(
        tmp_path,
        ["LeanPool.Basic"],
        _axiom_output([_axiom_record("unfinished", ["propext", "sorryAx"])]),
    )
    assert len(errors) == 1
    assert "unallowlisted axioms: sorryAx" in errors[0].message
    assert errors[0].path == tmp_path / "LeanPool/Basic.lean"
    assert errors[0].line == 12


@pytest.mark.parametrize("name", ["unfinished", "unfinished.eq_def"])
def test_environment_audit_rejects_proof_holes(tmp_path: Path, name: str) -> None:
    """Generated companions cannot hide a compiled proof hole."""
    errors = _parse_option_audit_output(
        tmp_path,
        f"LEANPOOL_OPTION_AUDIT|LeanPool.Basic|{name}|references "
        "forbidden axiom-injecting constants: sorryAx\n"
        "LEANPOOL_OPTION_AUDIT_COMPLETE\n",
        "",
    )
    assert len(errors) == 1
    assert "sorryAx" in errors[0].message


@pytest.mark.parametrize("extra", [[], ["sorryAx"], ["customAxiom"]])
def test_axiom_audit_reads_axiom_arrays(tmp_path: Path, extra: list[str]) -> None:
    """Structured axiom arrays preserve both safe and forbidden findings."""
    errors = _parse_axiom_output(
        tmp_path,
        ["LeanPool.Basic"],
        _axiom_output(
            [
                _axiom_record(
                    "Widget.long_theorem_name",
                    ["propext", "Classical.choice", "Quot.sound", *extra],
                )
            ]
        ),
    )
    assert bool(errors) == bool(extra)
    if extra:
        assert extra[0] in errors[0].message
