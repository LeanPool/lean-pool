"""Check how the published site is measured and how each attempt uploads it."""

from __future__ import annotations

import json
import os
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


def write_site(site: Path) -> None:
    """Write a small site with short and long names, and empty and full files."""
    files = {
        "index.html": 511,
        "SOURCE_SHA": 0,
        "LeanPool/Demo.html": 512,
        f"LeanPool/Demo/{'a' * 90}/{'b' * 90}.html": 513,
        "LeanPool/Other/A.html": 20_000,
        "exposition/data/projects/Demo.json.gz": 70_000,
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
    monkeypatch.setattr(sys, "argv", ["pages_site", "--site", "."])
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


def test_site_is_measured_before_the_upload() -> None:
    """What is validated and measured is exactly what is uploaded."""
    names = [step["name"] for step in deployment_steps()]
    order = [
        # A checkout empties the workspace, so it cannot follow a download.
        "Checkout the size check",
        "Download documentation artifact",
        "Download exposition artifact",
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


@pytest.mark.skipif(shutil.which("jq") is None, reason="the step needs jq")
def test_every_part_of_the_declaration_index_must_arrive(tmp_path: Path) -> None:
    """The publish job stops at a missing part, and at one cut short."""
    steps = {step["name"]: step for step in deployment_steps()}
    commit = "a" * 40
    index = {
        "commit": commit,
        "projects": [{"slug": "Demo"}],
        "totals": {"projects": 1, "decls": 1, "kinds": {"theorem": 1}},
    }
    files = {
        "SOURCE_SHA": commit,
        "index.html": "x",
        "exposition/index.html": "x",
        "exposition/decls/index.html": "x",
        "exposition/assets/landing.js": "x",
        "exposition/p/Demo/index.html": "x",
        "exposition/data/index.json": json.dumps(index),
    }
    for name, content in files.items():
        path = tmp_path / "site" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
    rows = {"Demo": [["Demo.a", "theorem", 0, 0, 0, 0, 0, 0]]}
    payload = generate.build_declaration_index(rows, index)
    generate.write_declaration_index(tmp_path / "site/exposition", payload)

    def validates() -> bool:
        """Run the step of the publish job on the site."""
        command = ["bash", "-c", steps["Validate assembled Pages tree"]["run"]]
        environment = os.environ | {"GITHUB_SHA": commit}
        run = subprocess.run(command, cwd=tmp_path, env=environment, check=False)
        return run.returncode == 0

    assert validates()
    for part in range(generate.DECLARATION_PARTS):
        path = tmp_path / f"site/exposition/data/decls-{part}.json.gz"
        content = path.read_bytes()
        path.write_bytes(content[:-9])
        assert not validates()
        path.unlink()
        assert not validates()
        path.write_bytes(content)
    assert validates()
