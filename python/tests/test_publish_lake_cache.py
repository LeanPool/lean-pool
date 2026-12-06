"""Publishing the Lake cache to Azure Blob Storage (`scripts/ci/publish-lake-cache.py`).

Runs the script against an in-process imitation of the Blob service's REST
API: list (with paging), put, get and delete, with injectable failures.
"""

from __future__ import annotations

import email.utils
import importlib.util
import json
import threading
import urllib.parse
from collections.abc import Iterator
from dataclasses import dataclass, field
from datetime import UTC, datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from types import ModuleType
from xml.sax.saxutils import escape

import pytest

ROOT = Path(__file__).resolve().parents[2]
TOKEN = "test-token"
NOW = datetime(2026, 12, 3, tzinfo=UTC)
SCOPE = "LeanPool/lean-pool"
VERSION = json.dumps("2026-03-17")


def load_publisher() -> ModuleType:
    """Import the script as a module, so tests can adjust its settings."""
    path = ROOT / "scripts/ci/publish-lake-cache.py"
    spec = importlib.util.spec_from_file_location("publish_lake_cache", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@dataclass
class Blob:
    """A stored blob."""

    data: bytes
    content_type: str = ""
    modified: datetime = NOW


@dataclass
class FakeContainer:
    """The state behind the imitation container."""

    blobs: dict[str, Blob] = field(default_factory=dict)
    requests: list[tuple[str, str]] = field(default_factory=list)
    failures: dict[tuple[str, str], list[int]] = field(default_factory=dict)
    page_size: int = 2
    # Requests carried out whose reply is lost: the client sees a 503.
    lost_replies: set[tuple[str, str]] = field(default_factory=set)


def make_handler(state: FakeContainer) -> type[BaseHTTPRequestHandler]:
    """Build a request handler that serves `state` under `/lake`."""

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *_: object) -> None:
            """Keep test output quiet."""

        def reply(self, status: int, body: bytes = b"") -> None:
            self.send_response(status)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def blob_name(self) -> tuple[str, dict[str, str]]:
            url = urllib.parse.urlsplit(self.path)
            name = urllib.parse.unquote(url.path.removeprefix("/lake").lstrip("/"))
            return name, dict(urllib.parse.parse_qsl(url.query))

        def admit(self, method: str, name: str) -> bool:
            state.requests.append((method, name))
            if self.headers["Authorization"] != f"Bearer {TOKEN}":
                self.reply(403)
                return False
            pending = state.failures.get((method, name))
            if pending:
                self.reply(pending.pop(0))
                return False
            return True

        def do_GET(self) -> None:
            name, query = self.blob_name()
            if not self.admit("GET", name or "?" + query.get("prefix", "")):
                return
            if query.get("comp") == "list":
                self.reply(200, listing(state, query))
            elif name in state.blobs:
                self.reply(200, state.blobs[name].data)
            else:
                self.reply(404)

        def do_PUT(self) -> None:
            name, _ = self.blob_name()
            data = self.rfile.read(int(self.headers["Content-Length"]))
            if not self.admit("PUT", name):
                return
            assert self.headers["x-ms-blob-type"] == "BlockBlob"
            state.blobs[name] = Blob(data, self.headers["Content-Type"])
            self.reply(201)

        def do_DELETE(self) -> None:
            name, _ = self.blob_name()
            if not self.admit("DELETE", name):
                return
            deleted = state.blobs.pop(name, None)
            if ("DELETE", name) in state.lost_replies:
                state.lost_replies.discard(("DELETE", name))
                self.reply(503)
            else:
                self.reply(202 if deleted else 404)

    return Handler


def listing(state: FakeContainer, query: dict[str, str]) -> bytes:
    """Return one page of a List Blobs response."""
    names = sorted(name for name in state.blobs if name.startswith(query["prefix"]))
    start = int(query.get("marker", "0"))
    page = names[start : start + state.page_size]
    entries = "".join(
        f"<Blob><Name>{escape(name)}</Name><Properties><Last-Modified>"
        f"{email.utils.format_datetime(state.blobs[name].modified, usegmt=True)}"
        "</Last-Modified></Properties></Blob>"
        for name in page
    )
    following = start + state.page_size
    marker = str(following) if following < len(names) else ""
    return (
        '<?xml version="1.0" encoding="utf-8"?><EnumerationResults>'
        f"<Blobs>{entries}</Blobs><NextMarker>{marker}</NextMarker></EnumerationResults>"
    ).encode()


@pytest.fixture
def publisher() -> ModuleType:
    """The script, retrying without delay."""
    module = load_publisher()
    module.RETRY_DELAY_SECONDS = 0
    return module


@pytest.fixture
def served() -> Iterator[tuple[FakeContainer, str]]:
    """An imitation container and its URL."""
    state = FakeContainer()
    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(state))
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    yield state, f"http://127.0.0.1:{server.server_port}/lake"
    server.shutdown()
    server.server_close()


def artifact(index: int) -> str:
    """Return a distinct artifact file name."""
    return f"{index + 0xA000:016x}.ltar"


def map_text(*artifacts: str) -> str:
    """Return a map naming `artifacts`."""
    rows = [json.dumps([f"{index:016x}", name]) for index, name in enumerate(artifacts)]
    return "\n".join([VERSION, *rows]) + "\n"


def write_publication(directory: Path, *artifacts: str) -> Path:
    """Write a merged publication naming `artifacts`."""
    directory.mkdir()
    (directory / "outputs.jsonl").write_text(map_text(*artifacts))
    for name in artifacts:
        (directory / name).write_bytes(name.encode())
    return directory


def blob(name: str) -> str:
    """Return the blob name Lake requests for an artifact file."""
    return f"artifacts/{SCOPE}/{name.split('.')[0]}.art"


def test_uploads_new_artifacts_before_the_map(
    publisher: ModuleType, served: tuple[FakeContainer, str], tmp_path: Path
) -> None:
    """Published artifacts are skipped, and the map is the last upload."""
    state, url = served
    files = [artifact(index) for index in range(5)]
    publication = write_publication(tmp_path / "publication", *files)
    state.blobs[blob(files[0])] = Blob(b"published earlier")
    map_blob = publisher.map_name(
        SCOPE, "x86_64-unknown-linux-gnu", "leanprover/lean4:v4.36.0", "a" * 40
    )

    publisher.publish(publisher.Container(url, TOKEN), publication, SCOPE, map_blob)

    puts = [name for method, name in state.requests if method == "PUT"]
    assert sorted(puts[:-1]) == sorted(blob(name) for name in files[1:])
    assert puts[-1] == map_blob
    assert state.blobs[blob(files[1])].data == files[1].encode()
    assert state.blobs[blob(files[1])].content_type == publisher.ARTIFACT_TYPE
    assert state.blobs[map_blob].data == (publication / "outputs.jsonl").read_bytes()
    assert state.blobs[map_blob].content_type == publisher.MAP_TYPE
    assert state.blobs[blob(files[0])].data == b"published earlier"


def test_map_names_follow_lake(publisher: ModuleType) -> None:
    """The map's blob name is the path Lake's `cache get` requests."""
    assert publisher.map_name(
        SCOPE, "x86_64-unknown-linux-gnu", "leanprover/lean4:v4.36.0", "0" * 40
    ) == (
        "revisions/LeanPool/lean-pool/pt/x86_64-unknown-linux-gnu/"
        f"tc/leanprover--lean4---v4.36.0/{'0' * 40}.jsonl"
    )
    for toolchain, revision in [("leanprover/lean4:v4 rc", "0" * 40), ("x", "HEAD")]:
        with pytest.raises(publisher.PublishError):
            publisher.map_name(SCOPE, "x86_64-unknown-linux-gnu", toolchain, revision)


def test_retries_throttling_but_not_refusal(
    publisher: ModuleType, served: tuple[FakeContainer, str], tmp_path: Path
) -> None:
    """A 503 is retried; a 403 stops the upload before the map goes up."""
    state, url = served
    files = [artifact(1), artifact(2)]
    publication = write_publication(tmp_path / "publication", *files)
    container = publisher.Container(url, TOKEN)
    state.failures[("PUT", blob(files[0]))] = [503, 503]

    publisher.publish(container, publication, SCOPE, "revisions/map.jsonl")
    assert state.requests.count(("PUT", blob(files[0]))) == 3

    state.blobs.clear()
    state.failures[("PUT", blob(files[1]))] = [403]
    with pytest.raises(publisher.PublishError, match="HTTP 403"):
        publisher.publish(container, publication, SCOPE, "revisions/other.jsonl")
    assert "revisions/other.jsonl" not in state.blobs


def put_map(state: FakeContainer, name: str, age_days: int, *artifacts: str) -> None:
    """Store a map of the given age naming `artifacts`."""
    path = f"revisions/{SCOPE}/pt/p/tc/t/{name}.jsonl"
    state.blobs[path] = Blob(
        map_text(*artifacts).encode(), modified=NOW - timedelta(days=age_days)
    )


def put_artifacts(state: FakeContainer, age: timedelta, *artifacts: str) -> None:
    """Store artifacts of the given age."""
    for name in artifacts:
        state.blobs[blob(name)] = Blob(name.encode(), modified=NOW - age)


def test_collects_expired_maps_and_unused_artifacts(
    publisher: ModuleType, served: tuple[FakeContainer, str]
) -> None:
    """Old maps go, then old artifacts that no remaining map names."""
    state, url = served
    old, shared, current, orphan, fresh = (artifact(index) for index in range(5))
    put_map(state, "old", 40, old, shared)
    put_map(state, "recent", 5, shared, current)
    put_map(state, "newest", 0, current)
    put_artifacts(state, timedelta(days=40), old, shared, current, orphan)
    put_artifacts(state, timedelta(hours=1), fresh)

    publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)

    remaining = sorted(name.split("/")[-1] for name in state.blobs)
    assert remaining == sorted(
        ["recent.jsonl", "newest.jsonl"]
        + [blob(name).split("/")[-1] for name in (shared, current, fresh)]
    )


def test_a_deletion_whose_reply_was_lost_succeeds(
    publisher: ModuleType, served: tuple[FakeContainer, str]
) -> None:
    """The retry finds the blob already gone, which is what was asked."""
    state, url = served
    put_map(state, "newest", 0, artifact(1))
    put_artifacts(state, timedelta(days=40), artifact(1), artifact(2))
    state.lost_replies.add(("DELETE", blob(artifact(2))))

    publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)

    assert state.requests.count(("DELETE", blob(artifact(2)))) == 2
    assert blob(artifact(2)) not in state.blobs
    assert blob(artifact(1)) in state.blobs


def test_keeps_the_newest_map_however_old(
    publisher: ModuleType, served: tuple[FakeContainer, str]
) -> None:
    """A long pause in publishing does not empty the cache."""
    state, url = served
    put_map(state, "older", 90, artifact(1))
    put_map(state, "last", 60, artifact(2))
    put_artifacts(state, timedelta(days=90), artifact(1), artifact(2))

    publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)

    assert sorted(state.blobs) == sorted(
        [f"revisions/{SCOPE}/pt/p/tc/t/last.jsonl", blob(artifact(2))]
    )


def test_an_unreadable_map_deletes_no_artifacts(
    publisher: ModuleType, served: tuple[FakeContainer, str]
) -> None:
    """Garbage collection stops if it cannot tell which artifacts are in use."""
    state, url = served
    put_map(state, "newest", 0, artifact(1))
    state.blobs[f"revisions/{SCOPE}/pt/p/tc/t/odd.jsonl"] = Blob(
        f'{VERSION}\n["{0:016x}", {{"o": "x"}}]\n'.encode()
    )
    put_artifacts(state, timedelta(days=90), artifact(1), artifact(2))

    with pytest.raises(publisher.PublishError, match="unexpected map row"):
        publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)
    assert blob(artifact(2)) in state.blobs
