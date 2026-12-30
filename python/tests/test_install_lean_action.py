"""Check that CI installs Lean through one action that retries its downloads."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest
import yaml

REPOSITORY = Path(__file__).resolve().parents[2]
WORKFLOWS = REPOSITORY / ".github/workflows"
ACTION = ".github/actions/install-lean"
UPSTREAM = "leanprover/lean-action@"
# These jobs check out the pull request's head, which may predate the action.
HEAD_CHECKOUT_WORKFLOWS = {"proof-profile.yml"}

FAKE_CURL = """#!/bin/sh
# Fails while curl_failures is positive, then prints an installer whose `lean`
# fails while lean_failures is positive: elan fetches the toolchain on first use.
remaining=$(cat "$STATE/curl_failures")
if [ "$remaining" -gt 0 ]; then
  echo $((remaining - 1)) > "$STATE/curl_failures"
  exit 22
fi
cat <<'INSTALLER'
mkdir -p "$HOME/.elan/bin"
cat > "$HOME/.elan/bin/lean" <<'LEAN'
#!/bin/sh
remaining=$(cat "$STATE/lean_failures")
if [ "$remaining" -gt 0 ]; then
  echo $((remaining - 1)) > "$STATE/lean_failures"
  exit 1
fi
echo "Lean (fake)"
LEAN
printf '#!/bin/sh\\necho "Lake (fake)"\\n' > "$HOME/.elan/bin/lake"
chmod +x "$HOME/.elan/bin/lean" "$HOME/.elan/bin/lake"
INSTALLER
"""
FAKE_SLEEP = '#!/bin/sh\necho "$1" >> "$STATE/sleeps"\n'


def _script() -> str:
    """Return the action's only step."""
    (step,) = yaml.safe_load((REPOSITORY / ACTION / "action.yml").read_text())["runs"][
        "steps"
    ]
    assert step["shell"] == "bash"
    return step["run"]


def _run(
    tmp_path: Path,
    curl_failures: int = 0,
    lean_failures: int = 0,
    *,
    manifest: bool = True,
) -> tuple[int, str, str, list[str]]:
    """Run the action's script with fake downloads.

    Args:
        tmp_path: Directory for the checkout, the fake home, tools and state.
        curl_failures: How many installer downloads fail before one succeeds.
        lean_failures: How many toolchain downloads fail before one succeeds.
        manifest: Whether the checkout has a ``lake-manifest.json``.

    Returns:
        The exit status, the output, the content of ``GITHUB_PATH`` and the
        waits between attempts.
    """
    binaries = tmp_path / "bin"
    binaries.mkdir()
    for name, text in (("curl", FAKE_CURL), ("sleep", FAKE_SLEEP)):
        (binaries / name).write_text(text)
        (binaries / name).chmod(0o755)
    (tmp_path / "curl_failures").write_text(str(curl_failures))
    (tmp_path / "lean_failures").write_text(str(lean_failures))
    if manifest:
        (tmp_path / "lake-manifest.json").write_text("{}")
    home = tmp_path / "home"
    home.mkdir()
    github_path = tmp_path / "github_path"
    github_path.touch()
    result = subprocess.run(
        ["bash", "-c", _script()],
        cwd=tmp_path,
        env=os.environ
        | {
            "PATH": f"{binaries}:{os.environ['PATH']}",
            "HOME": str(home),
            "STATE": str(tmp_path),
            "GITHUB_PATH": str(github_path),
        },
        capture_output=True,
        text=True,
        check=False,
    )
    sleeps = tmp_path / "sleeps"
    return (
        result.returncode,
        result.stdout,
        github_path.read_text(),
        sleeps.read_text().split() if sleeps.exists() else [],
    )


def test_a_clean_install_adds_lean_to_the_path_once(tmp_path: Path) -> None:
    """The first attempt succeeds without a wait or a warning."""
    status, output, path, sleeps = _run(tmp_path)
    assert status == 0
    assert path == f"{tmp_path}/home/.elan/bin\n"
    assert sleeps == []
    assert "::warning::" not in output


@pytest.mark.parametrize(
    ("curl_failures", "lean_failures", "sleeps"),
    [
        (1, 0, ["30"]),
        (0, 1, ["30"]),
        (1, 1, ["30", "60"]),
        (0, 2, ["30", "60"]),
    ],
)
def test_a_failed_download_is_tried_again(
    tmp_path: Path, curl_failures: int, lean_failures: int, sleeps: list[str]
) -> None:
    """Neither the installer nor the toolchain download fails the job at once."""
    status, output, path, waited = _run(tmp_path, curl_failures, lean_failures)
    assert status == 0
    assert path == f"{tmp_path}/home/.elan/bin\n"
    assert waited == sleeps
    assert output.count("::warning::") == len(sleeps)


@pytest.mark.parametrize(("curl_failures", "lean_failures"), [(3, 0), (0, 3), (2, 1)])
def test_three_failures_fail_the_step(
    tmp_path: Path, curl_failures: int, lean_failures: int
) -> None:
    """A job without Lean must stop here, not at its first `lake` command."""
    status, output, path, waited = _run(tmp_path, curl_failures, lean_failures)
    assert status != 0
    assert path == ""
    assert waited == ["30", "60"]
    assert "::error::" in output


def test_a_checkout_without_a_manifest_installs_nothing(tmp_path: Path) -> None:
    """Lake would resolve the dependencies afresh and build against other pins."""
    status, output, path, waited = _run(tmp_path, manifest=False)
    assert status != 0
    assert "lake-manifest.json" in output
    assert path == ""
    assert waited == []
    assert not (tmp_path / "home/.elan").exists()


def _jobs() -> list[tuple[str, str, list[dict]]]:
    """List every workflow job as its file name, job name and steps."""
    jobs = []
    for path in sorted(WORKFLOWS.glob("*.yml")):
        workflow = yaml.safe_load(path.read_text())
        for name, job in (workflow.get("jobs") or {}).items():
            jobs.append((path.name, name, job.get("steps") or []))
    return jobs


def test_workflows_install_lean_through_the_retrying_action() -> None:
    """A direct use of the upstream action brings back the single attempt."""
    users = []
    for workflow, job, steps in _jobs():
        for index, step in enumerate(steps):
            uses = str(step.get("uses", ""))
            if workflow in HEAD_CHECKOUT_WORKFLOWS:
                assert uses != f"./{ACTION}", (workflow, job)
                continue
            assert not uses.startswith(UPSTREAM), (workflow, job)
            if uses != f"./{ACTION}":
                continue
            users.append((workflow, job))
            # A local action exists only after the repository is checked out,
            # at the root and at the commit the workflow itself runs on.
            checkouts = [
                earlier
                for earlier in steps[:index]
                if str(earlier.get("uses", "")).startswith("actions/checkout@")
            ]
            assert checkouts, (workflow, job)
            for checkout in checkouts:
                settings = checkout.get("with") or {}
                assert "ref" not in settings, (workflow, job)
                assert "path" not in settings, (workflow, job)
    assert len(users) == 15
    assert ("lean_action_ci.yml", "plan") in users
    assert {workflow for workflow, _ in users} == {
        "docs-build.yml",
        "docs-publish.yml",
        "docs.yml",
        "exposition-verify.yml",
        "lake-cache.yml",
        "lean_action_ci.yml",
        "source-profile.yml",
    }
