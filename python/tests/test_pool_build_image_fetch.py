"""Check the downloader of the pool build image against a local GitHub stand-in."""

from __future__ import annotations

import importlib.util
import io
import json
import os
import random
import subprocess
import sys
import threading
import zipfile
from collections.abc import Iterator
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

SCRIPT = (
    Path(__file__).resolve().parents[2] / ".github/actions/restore-pool-build/fetch.py"
)
SPECIFICATION = importlib.util.spec_from_file_location("fetch_pool_build", SCRIPT)
fetch_pool_build = importlib.util.module_from_spec(SPECIFICATION)
SPECIFICATION.loader.exec_module(fetch_pool_build)
CONTENT = random.Random(7).randbytes(1_000_003)
TOKEN = "test-token"


def archive(compression: int = zipfile.ZIP_STORED, files: int = 1) -> bytes:
    """An artifact as GitHub serves it."""
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", compression) as target:
        for index in range(files):
            target.writestr(f"image-{index}", CONTENT)
    return buffer.getvalue()


class GitHub:
    """Serve one artifact, and make chosen requests fail."""

    def __init__(self) -> None:
        """Start with a healthy server."""
        self.archive = archive()
        self.expired = False
        self.links = 0
        self.valid_links: set[str] | None = None
        self.cut_after: int | None = None
        self.cuts = 1_000_000
        self.unanswered = 0
        self.leaked = False
        self.url = ""

    def link(self) -> str:
        """Issue the next signed link."""
        self.links += 1
        return f"/signed/{self.links}"


def _handler(github: GitHub) -> type[BaseHTTPRequestHandler]:
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *_: object) -> None:
            """Keep the test output clean."""

        def answer(self, status: int, body: bytes = b"", **headers: str) -> None:
            self.send_response(status)
            for name, value in headers.items():
                self.send_header(name.replace("_", "-"), value)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:
            if self.path.startswith("/signed/"):
                github.leaked |= "Authorization" in self.headers
                self.serve_range()
            elif github.unanswered:
                github.unanswered -= 1
                self.answer(502)
            elif self.headers["Authorization"] != f"Bearer {TOKEN}":
                self.answer(401)
            elif self.path == "/repos/owner/repo/actions/artifacts/7":
                self.answer(200, json.dumps({"expired": github.expired}).encode())
            elif self.path == "/repos/owner/repo/actions/artifacts/7/zip":
                self.answer(302, Location=github.url + github.link())
            else:
                self.answer(404)

        def serve_range(self) -> None:
            if github.valid_links is not None and self.path not in github.valid_links:
                self.answer(403)
                return
            first, last = self.headers["Range"].removeprefix("bytes=").split("-")
            start, end = int(first), int(last) + 1
            body = github.archive[start:end]
            cuts = github.cut_after is not None and len(body) > github.cut_after
            if cuts and github.cuts > 0:
                github.cuts -= 1
                # A connection that drops in the middle of a range.
                self.send_response(206)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body[: github.cut_after])
                self.close_connection = True
                return
            size = len(github.archive)
            self.answer(206, body, Content_Range=f"bytes {start}-{end - 1}/{size}")

    return Handler


@pytest.fixture
def github(monkeypatch: pytest.MonkeyPatch) -> Iterator[GitHub]:
    """A server that the downloader takes for GitHub, without waiting to retry."""
    state = GitHub()
    server = ThreadingHTTPServer(("127.0.0.1", 0), _handler(state))
    state.url = f"http://127.0.0.1:{server.server_port}"
    monkeypatch.setenv("GITHUB_API_URL", state.url)
    monkeypatch.setattr(fetch_pool_build, "CHUNK_BYTES", 64 * 1024)
    monkeypatch.setattr(fetch_pool_build.time, "sleep", lambda _: None)
    thread = threading.Thread(target=server.serve_forever, args=(0.01,), daemon=True)
    thread.start()
    yield state
    server.shutdown()
    server.server_close()


def artifact(identifier: int = 7) -> fetch_pool_build.Artifact:
    """The artifact that the server holds."""
    return fetch_pool_build.Artifact("owner/repo", identifier, TOKEN)


def test_the_file_arrives_unchanged_without_leaking_the_token(
    github: GitHub, tmp_path: Path
) -> None:
    """The storage behind the signed link must not see the GitHub token."""
    image = tmp_path / "image"
    image.write_bytes(b"x" * (len(CONTENT) + 5))
    assert fetch_pool_build.fetch(artifact(), image, 4) == len(CONTENT)
    assert image.read_bytes() == CONTENT
    assert github.links == 1
    assert not github.leaked


def test_a_link_is_renewed_before_it_expires(
    github: GitHub, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A slow download outlives the ten minutes that a link lasts."""
    monkeypatch.setattr(fetch_pool_build, "LINK_SECONDS", -1)
    fetch_pool_build.fetch(artifact(), tmp_path / "image", 2)
    assert (tmp_path / "image").read_bytes() == CONTENT
    assert github.links > len(CONTENT) // (64 * 1024)


def test_a_refused_link_is_replaced(github: GitHub, tmp_path: Path) -> None:
    """Requests that were refused together share one new link."""
    target = artifact()
    _, length = fetch_pool_build.stored_member(target)
    github.valid_links = {"/signed/2"}
    assert fetch_pool_build.fetch(target, tmp_path / "image", 4) == length
    assert (tmp_path / "image").read_bytes() == CONTENT
    assert github.links == 2


def test_a_dropped_connection_continues_where_it_stopped(
    github: GitHub, tmp_path: Path
) -> None:
    """Four of the six attempts deliver a part of the range each."""
    github.cut_after = 20_000
    fetch_pool_build.fetch(artifact(), tmp_path / "image", 4)
    assert (tmp_path / "image").read_bytes() == CONTENT


def test_the_archive_directory_is_read_again_after_a_short_answer(
    github: GitHub, tmp_path: Path
) -> None:
    """Its few bytes come from the same servers as the image."""
    github.cut_after, github.cuts = 10, 3
    fetch_pool_build.fetch(artifact(), tmp_path / "image", 4)
    assert github.cuts == 0
    assert (tmp_path / "image").read_bytes() == CONTENT


def test_a_range_that_never_completes_fails_the_job(
    github: GitHub, tmp_path: Path
) -> None:
    """A hole in the image would surface as damaged files much later."""
    github.cut_after = 1_000
    with pytest.raises(OSError, match="no answer"):
        fetch_pool_build.fetch(artifact(), tmp_path / "image", 4)


@pytest.mark.parametrize("content", [archive(zipfile.ZIP_DEFLATED), archive(files=2)])
def test_only_one_uncompressed_file_can_be_read_in_place(
    github: GitHub, tmp_path: Path, content: bytes
) -> None:
    """Ranges of anything else are not ranges of the image."""
    github.archive = content
    with pytest.raises(ValueError, match="not one uncompressed file"):
        fetch_pool_build.fetch(artifact(), tmp_path / "image", 1)


def test_a_missing_or_expired_image_is_not_found(
    github: GitHub, capsys: pytest.CaptureFixture[str]
) -> None:
    """The job then builds from an older build instead of failing."""
    assert fetch_pool_build.find(artifact())
    assert not fetch_pool_build.find(artifact(8))
    github.expired = True
    assert not fetch_pool_build.find(artifact())
    streams = capsys.readouterr()
    assert streams.out == ""
    assert streams.err.count("::warning title=Pool build image is gone::") == 2


def test_an_unanswered_question_is_not_a_missing_image(github: GitHub) -> None:
    """Rebuilding the pool because GitHub hiccuped would take hours."""
    github.unanswered = 2
    assert fetch_pool_build.find(artifact())
    github.unanswered = 100
    with pytest.raises(OSError, match="502"):
        fetch_pool_build.find(artifact())


def test_the_command_prints_only_a_step_output(github: GitHub, tmp_path: Path) -> None:
    """The action appends what `find` prints to its step outputs."""
    name = tmp_path / "pool-build-image"
    name.write_text("7\n")
    environment = {
        **os.environ,
        "GH_TOKEN": TOKEN,
        "GITHUB_REPOSITORY": "owner/repo",
        "GITHUB_API_URL": github.url,
    }
    for expired, printed in ((False, "artifact=7\n"), (True, "artifact=\n")):
        github.expired = expired
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "find", str(name)],
            env=environment,
            capture_output=True,
            text=True,
            check=True,
        )
        assert result.stdout == printed
    subprocess.run(
        [sys.executable, str(SCRIPT), "fetch", "7", str(tmp_path / "image")],
        env=environment,
        capture_output=True,
        check=True,
    )
    assert (tmp_path / "image").read_bytes() == CONTENT
