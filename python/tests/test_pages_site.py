"""Check what is left out of the published site, its size check and its upload."""

from __future__ import annotations

import copy
import json
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

import pytest
import yaml

from lean_pool import pages_site
from lean_pool.exposition import generate

REPOSITORY = Path(__file__).resolve().parents[2]
BUILDER = generate.DEFAULT_STATIC_DIRECTORY / "assets" / "minimal.js"
# Prints the dependency cone of every declaration of the project file on stdin.
CONES = """
const fs = require("fs");
globalThis.window = globalThis;
(0, eval)(fs.readFileSync(process.argv[1], "utf8"));
const shard = JSON.parse(fs.readFileSync(0, "utf8"));
console.log(JSON.stringify(
  shard.decls.map((_, id) => window.ExpoMinimal.coneIds(shard, id))));
"""


def declaration(name: str, kind: str, module: int, deps: list[int], **fields) -> dict:
    """Return one declaration of a project file."""
    return {"name": name, "kind": kind, "module": module, "deps": deps, **fields}


def project() -> dict:
    """Return a project with every kind of reference its pages can follow."""
    return {
        "modules": ["LeanPool.Demo.A", "LeanPool.Demo.B"],
        "decls": [
            declaration("Demo.base", "def", 0, []),
            declaration("Demo.simp", "theorem", 0, [], tdeps=[]),
            declaration("Demo.far", "def", 0, []),
            declaration("Demo.both", "def", 1, [0]),
            declaration("Demo.proof", "theorem", 1, [0, 2], tdeps=[0]),
            declaration("Demo.same", "lemma", 1, [0, 3], tdeps=[0, 3]),
            declaration("Demo.name", "theorem", 1, [4], tdeps=[0], alias=True),
            declaration("Demo.first", "def", 1, [0]),
            declaration("Demo.second", "def", 1, [2]),
        ],
        "moduleData": [
            {
                "imports": ["Mathlib"],
                "uses": [],
                "commands": [
                    {"t": "c", "k": "ns", "s": 0, "e": 9, "ns": "Demo", "q": "Demo"},
                    {"t": "d", "s": 10, "e": 20, "d": [0]},
                    {"t": "d", "s": 20, "e": 30, "d": [1]},
                    {"t": "d", "s": 30, "e": 40, "d": [2]},
                ],
            },
            {
                "imports": [],
                "uses": [0],
                "commands": [
                    {"t": "d", "s": 0, "e": 10, "d": [3], "sd": [0, 1]},
                    {"t": "d", "s": 10, "e": 20, "d": [4], "sd": [0, 1, 2]},
                    {"t": "d", "s": 20, "e": 30, "d": [5], "sd": [1]},
                    {"t": "d", "s": 30, "e": 40, "d": [6], "sd": [4, 1]},
                    {"t": "d", "s": 40, "e": 50, "d": [7, 8], "sd": [0, 2]},
                ],
            },
        ],
    }


def write_project(site: Path, name: str, shard: dict) -> Path:
    """Write a project file as the exposition generator does."""
    path = site / pages_site.PROJECT_DATA / f"{name}.json"
    generate._write_json(path, shard)
    return path


def test_only_references_no_page_reads_are_left_out() -> None:
    """A theorem's source references, repeated ones and default `tdeps` go."""
    shard = project()
    expected = copy.deepcopy(shard)
    commands = expected["moduleData"][1]["commands"]
    commands[0]["sd"] = [1]
    del commands[1]["sd"], commands[2]["sd"]
    commands[3]["sd"] = [1]
    # Each declaration of a shared command follows the list on its own.
    commands[4]["sd"] = [0, 2]
    del expected["decls"][1]["tdeps"], expected["decls"][5]["tdeps"]
    pages_site.drop_unread_references(shard)
    assert shard == expected


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node.js")
def test_exposition_builds_the_same_minimal_files() -> None:
    """The exposition's own script finds the same declarations and modules."""

    def cones(shard: dict) -> list:
        result = subprocess.run(
            ["node", "-e", CONES, str(BUILDER)],
            input=json.dumps(shard),
            capture_output=True,
            text=True,
            check=True,
        )
        return json.loads(result.stdout)

    before = project()
    after = copy.deepcopy(before)
    pages_site.drop_unread_references(after)
    assert after != before
    assert cones(after) == cones(before)
    # The comparison can fail: one more missing reference changes the answer.
    after["moduleData"][1]["commands"][0]["sd"] = []
    assert cones(after) != cones(before)


def test_proof_kinds_match_the_exposition_script() -> None:
    """What may be left out follows from which proofs the script drops."""
    (line,) = [
        line for line in BUILDER.read_text().splitlines() if "var PROOF_KINDS" in line
    ]
    kinds = ", ".join(f"{kind}: true" for kind in sorted(pages_site.PROOF_KINDS)[::-1])
    assert line.strip() == f"var PROOF_KINDS = {{ {kinds} }};"


def test_project_files_are_shortened_in_place(tmp_path: Path) -> None:
    """A file with nothing to leave out keeps its bytes, and a second run too."""
    large = write_project(tmp_path, "Demo", project())
    plain = write_project(tmp_path, "Plain", {"decls": [], "title": "ℝ ≤ 𝕜"})
    old, unchanged = large.read_bytes(), plain.read_bytes()
    before, after = pages_site.shorten_exposition(tmp_path)
    assert before == len(old) + len(unchanged)
    assert after == large.stat().st_size + len(unchanged) < before
    assert plain.read_bytes() == unchanged
    shortened = large.read_bytes()
    assert pages_site.shorten_exposition(tmp_path) == (after, after)
    assert large.read_bytes() == shortened


def test_missing_project_files_are_an_error(tmp_path: Path) -> None:
    """A moved directory must not look like a site with nothing to shorten."""
    with pytest.raises(ValueError, match="no project files"):
        pages_site.shorten_exposition(tmp_path)


def write_site(site: Path) -> None:
    """Write a small site with short and long names, and empty and full files."""
    files = {
        "index.html": 511,
        "SOURCE_SHA": 0,
        "LeanPool/Demo.html": 512,
        f"LeanPool/Demo/{'a' * 90}/{'b' * 90}.html": 513,
        "LeanPool/Other/A.html": 20_000,
        "exposition/data/projects/Demo.json": 70_000,
        "exposition/p/Demo/index.html": 100,
    }
    for name, size in files.items():
        (site / name).parent.mkdir(parents=True, exist_ok=True)
        (site / name).write_bytes(b"x" * size)


def test_measured_size_is_the_size_of_the_uploaded_archive(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """GitHub Pages limits the tar file, which is larger than its contents."""
    site = tmp_path / "site"
    write_site(site)
    archive = tmp_path / "artifact.tar"
    with tarfile.open(archive, "w", format=tarfile.GNU_FORMAT) as stream:
        stream.add(site, arcname=".")
    measured = sum(
        pages_site.stored_bytes(name, size)
        for name, size in pages_site.site_members(site)
    )
    closing = archive.stat().st_size - measured
    assert 2 * 512 <= closing < 2 * 512 + 10_240
    assert pages_site.check_size(site)
    assert "::" not in capsys.readouterr().out


@pytest.mark.parametrize(
    ("limit", "accepted", "level"),
    [(100_000, False, "::error "), (125_000, True, "::warning "), (10**6, True, "The")],
)
def test_size_is_reported_against_the_limit(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    limit: int,
    accepted: bool,
    level: str,
) -> None:
    """The message names the size, the limit and the largest projects."""
    write_site(tmp_path)
    monkeypatch.setattr(pages_site, "LIMIT_BYTES", limit)
    assert pages_site.check_size(tmp_path) is accepted
    output = capsys.readouterr().out
    assert output.startswith(level)
    assert output.count("\n") == 1
    assert "GitHub Pages accepts" in output
    assert "Largest projects: Demo 0.00 GB, Other 0.00 GB." in output


def test_oversized_site_fails_the_step(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The deployment job stops before it uploads a site Pages would refuse."""
    write_site(tmp_path)
    monkeypatch.setattr(sys, "argv", ["pages_site", "check-size", "--site", "."])
    monkeypatch.chdir(tmp_path)
    pages_site.main()
    monkeypatch.setattr(pages_site, "LIMIT_BYTES", 1)
    with pytest.raises(SystemExit) as error:
        pages_site.main()
    assert error.value.code == 1


def deployment_steps() -> list[dict]:
    """Return the steps of the job that publishes the site."""
    workflow = REPOSITORY / ".github/workflows/docs-publish.yml"
    return yaml.safe_load(workflow.read_text())["jobs"]["deploy"]["steps"]


def test_site_is_prepared_and_measured_before_the_upload() -> None:
    """What is validated and measured is exactly what is uploaded."""
    names = [step["name"] for step in deployment_steps()]
    order = [
        # A checkout empties the workspace, so it cannot follow a download.
        "Checkout publication tools",
        "Download documentation artifact",
        "Download exposition artifact",
        "Shorten exposition data",
        "Validate assembled Pages tree",
        "Check site size",
        "Upload Pages artifact",
        "Deploy Pages",
    ]
    assert [name for name in names if name in order] == order


def test_each_attempt_deploys_its_own_artifact() -> None:
    """A re-run finds the artifacts of earlier attempts beside its own.

    Attempt 2 of run 52518393203 stopped because two were named `github-pages`.
    """
    steps = {step["name"]: step for step in deployment_steps()}
    name = steps["Upload Pages artifact"]["with"]["name"]
    assert name == "github-pages-${{ github.run_attempt }}"
    assert steps["Deploy Pages"]["with"]["artifact_name"] == name
