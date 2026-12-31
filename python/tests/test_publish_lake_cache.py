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
PLATFORM = "x86_64-unknown-linux-gnu"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
REVISION = "a" * 40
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
    public_reads: bool = False
    public_requests: list[tuple[str, str | None]] = field(default_factory=list)
    failures: dict[tuple[str, str], list[int]] = field(default_factory=dict)
    page_size: int = 2
    # Requests carried out whose reply is lost: the client sees a 503.
    lost_replies: set[tuple[str, str]] = field(default_factory=set)
    connections: int = 0
    # Requests served on a connection before the server drops it unannounced.
    requests_per_connection: int | None = None


def make_handler(state: FakeContainer) -> type[BaseHTTPRequestHandler]:
    """Build a request handler that serves `state` under `/lake`."""

    class Handler(BaseHTTPRequestHandler):
        # Keep connections open between requests, as Blob Storage does.
        protocol_version = "HTTP/1.1"

        def setup(self) -> None:
            state.connections += 1
            self.served = 0
            super().setup()

        def log_message(self, *_: object) -> None:
            """Keep test output quiet."""

        def reply(self, status: int, body: bytes = b"") -> None:
            self.send_response(status)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            self.served += 1
            if self.served == state.requests_per_connection:
                self.close_connection = True

        def blob_name(self) -> tuple[str, dict[str, str]]:
            url = urllib.parse.urlsplit(self.path)
            name = urllib.parse.unquote(url.path.removeprefix("/lake").lstrip("/"))
            return name, dict(urllib.parse.parse_qsl(url.query))

        def admit(self, method: str, name: str) -> bool:
            state.requests.append((method, name))
            if (
                method == "GET"
                and not name.startswith("?")
                and self.headers["Authorization"] is None
            ):
                state.public_requests.append((name, self.headers["Range"]))
                if not state.public_reads:
                    self.reply(403)
                    return False
            elif self.headers["Authorization"] != f"Bearer {TOKEN}":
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
                data = state.blobs[name].data
                if self.headers["Range"] == "bytes=0-0":
                    self.reply(206 if data else 416, data[:1])
                else:
                    self.reply(200, data)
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
        f"</Last-Modified><Content-Length>{len(state.blobs[name].data)}</Content-Length>"
        "</Properties></Blob>"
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


def test_workers_reuse_their_connections(
    publisher: ModuleType, served: tuple[FakeContainer, str], tmp_path: Path
) -> None:
    """A runner may open only a few thousand connections in four minutes."""
    state, url = served
    state.public_reads = True
    files = [artifact(index) for index in range(200)]
    publication = write_publication(tmp_path / "publication", *files)
    map_blob = publisher.map_name(SCOPE, PLATFORM, TOOLCHAIN, REVISION)

    publisher.publish(publisher.Container(url, TOKEN), publication, SCOPE, map_blob)
    assert publisher.verify_public(url, SCOPE, map_blob) == len(files)

    assert len(state.requests) > 2 * len(files)
    # The main thread and the workers, once for uploading and once for reading.
    assert state.connections <= 2 * (publisher.WORKERS + 1)


def test_reconnects_when_the_server_drops_an_idle_connection(
    publisher: ModuleType, served: tuple[FakeContainer, str], tmp_path: Path
) -> None:
    """A connection closed between two requests costs a retry, not the upload."""
    state, url = served
    state.requests_per_connection = 1
    files = [artifact(index) for index in range(40)]
    publication = write_publication(tmp_path / "publication", *files)
    map_blob = publisher.map_name(SCOPE, PLATFORM, TOOLCHAIN, REVISION)

    publisher.publish(publisher.Container(url, TOKEN), publication, SCOPE, map_blob)

    assert state.blobs.keys() == {map_blob, *map(blob, files)}


def test_uploads_new_artifacts_before_the_map(
    publisher: ModuleType, served: tuple[FakeContainer, str], tmp_path: Path
) -> None:
    """Published artifacts are skipped, and the map is the last upload."""
    state, url = served
    files = [artifact(index) for index in range(5)]
    publication = write_publication(tmp_path / "publication", *files)
    state.blobs[blob(files[0])] = Blob(files[0].encode())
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
    assert state.blobs[blob(files[0])].data == files[0].encode()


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


def test_publication_repairs_missing_and_truncated_artifacts(
    publisher: ModuleType, served: tuple[FakeContainer, str], tmp_path: Path
) -> None:
    """An existing map can be repaired by uploading the unavailable blobs."""
    state, url = served
    state.public_reads = True
    names = [artifact(index) for index in range(3)]
    publication = write_publication(tmp_path / "publication", *names)
    map_blob = publisher.map_name(SCOPE, PLATFORM, TOOLCHAIN, REVISION)
    contents = map_text(*names).encode()
    state.blobs[map_blob] = Blob(contents)
    state.blobs[blob(names[1])] = Blob(b"")
    state.blobs[blob(names[2])] = Blob(names[2].encode())

    with pytest.raises(publisher.IncompletePublication, match="HTTP 404"):
        publisher.verify_public(url, SCOPE, map_blob)
    publisher.publish(publisher.Container(url, TOKEN), publication, SCOPE, map_blob)

    puts = [name for method, name in state.requests if method == "PUT"]
    assert sorted(puts[:-1]) == sorted(blob(name) for name in names[:2])
    assert puts[-1] == map_blob
    assert publisher.verify_public(url, SCOPE, map_blob, contents) == len(names)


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
    put_artifacts(state, timedelta(hours=12), fresh)

    publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)

    remaining = sorted(
        name.split("/")[-1]
        for name in state.blobs
        if not name.startswith("retired-revisions/")
    )
    assert remaining == sorted(
        ["recent.jsonl", "newest.jsonl"]
        + [blob(name).split("/")[-1] for name in (old, shared, current, fresh)]
    )
    retired = f"retired-revisions/{SCOPE}/pt/p/tc/t/old.jsonl"
    assert state.blobs[retired].data == map_text(old, shared).encode()
    assert state.requests.index(("PUT", retired)) < state.requests.index(
        ("DELETE", f"revisions/{SCOPE}/pt/p/tc/t/old.jsonl")
    )
    # An immediate rerun still honors the retirement grace period.
    publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)
    assert blob(old) in state.blobs
    publisher.collect_garbage(
        publisher.Container(url, TOKEN), SCOPE, 30, NOW + timedelta(days=2)
    )
    assert retired not in state.blobs
    assert blob(old) not in state.blobs
    assert blob(shared) in state.blobs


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
        [
            f"revisions/{SCOPE}/pt/p/tc/t/last.jsonl",
            f"retired-revisions/{SCOPE}/pt/p/tc/t/older.jsonl",
            blob(artifact(1)),
            blob(artifact(2)),
        ]
    )


def test_retirement_record_must_be_written_before_deleting_a_map(
    publisher: ModuleType, served: tuple[FakeContainer, str]
) -> None:
    """A refused write leaves the old map and blobs untouched."""
    state, url = served
    put_map(state, "older", 90, artifact(1))
    put_map(state, "last", 60, artifact(2))
    put_artifacts(state, timedelta(days=90), artifact(1), artifact(2), artifact(3))
    retired = f"retired-revisions/{SCOPE}/pt/p/tc/t/older.jsonl"
    state.failures[("PUT", retired)] = [403]

    with pytest.raises(publisher.PublishError, match="HTTP 403"):
        publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)
    assert f"revisions/{SCOPE}/pt/p/tc/t/older.jsonl" in state.blobs
    assert all(method != "DELETE" for method, _ in state.requests)


@pytest.mark.parametrize(
    ("contents", "message"),
    [
        (b"", "no artifact mappings"),
        (map_text().encode(), "no artifact mappings"),
        (
            map_text(artifact(1)).replace(VERSION, '"2025-03-13"').encode(),
            "schema version",
        ),
        (
            map_text(artifact(1)).replace("0000000000000000", "oops").encode(),
            "unexpected map row",
        ),
        (f'{VERSION}\n["{0:016x}", {{"o": "x"}}]\n'.encode(), "unexpected map row"),
        (f"{VERSION}\n[\n".encode(), "invalid map JSON"),
        (b"\xff", "invalid UTF-8"),
    ],
)
def test_an_invalid_map_stops_collection_before_any_deletion(
    publisher: ModuleType,
    served: tuple[FakeContainer, str],
    contents: bytes,
    message: str,
) -> None:
    """Garbage collection checks retained maps before deleting any blob."""
    state, url = served
    put_map(state, "newest", 0, artifact(1))
    put_map(state, "expired", 60, artifact(1))
    state.blobs[f"revisions/{SCOPE}/pt/p/tc/t/odd.jsonl"] = Blob(contents)
    put_artifacts(state, timedelta(days=90), artifact(1), artifact(2))

    with pytest.raises(publisher.PublishError, match=message):
        publisher.collect_garbage(publisher.Container(url, TOKEN), SCOPE, 30, NOW)
    assert all(method != "DELETE" for method, _ in state.requests)


def test_readback_fetches_each_distinct_blob_anonymously(
    publisher: ModuleType, served: tuple[FakeContainer, str]
) -> None:
    """Range requests sample revision artifacts via Lake's anonymous URLs."""
    state, url = served
    state.public_reads = True
    names = [artifact(1), artifact(2), artifact(1).replace(".ltar", ".so")]
    map_blob = publisher.map_name(SCOPE, PLATFORM, TOOLCHAIN, REVISION)
    contents = map_text(*names).encode()
    state.blobs[map_blob] = Blob(contents)
    put_artifacts(state, timedelta(), *names)

    assert publisher.verify_public(url, SCOPE, map_blob, contents) == 2
    assert state.public_requests[0] == (map_blob, None)
    assert sorted(state.public_requests[1:]) == sorted(
        (blob(name), "bytes=0-0") for name in names[:2]
    )


@pytest.mark.parametrize(
    ("defect", "diagnostic"),
    [
        ("missing map", "HTTP 404"),
        ("header-only map", "no artifact mappings"),
        ("different map", "does not match"),
        ("missing artifact", "HTTP 404"),
        ("empty artifact", "HTTP 416"),
    ],
)
def test_public_failures_identify_an_incomplete_revision(
    publisher: ModuleType,
    served: tuple[FakeContainer, str],
    defect: str,
    diagnostic: str,
) -> None:
    """Missing blobs and malformed or mismatched maps are repairable."""
    state, url = served
    state.public_reads = True
    map_blob = publisher.map_name(SCOPE, PLATFORM, TOOLCHAIN, REVISION)
    name = artifact(1)
    contents = map_text(name).encode()
    if defect != "missing map":
        state.blobs[map_blob] = Blob(
            map_text().encode() if defect == "header-only map" else contents
        )
    if defect != "missing artifact":
        state.blobs[blob(name)] = Blob(
            b"" if defect == "empty artifact" else b"artifact"
        )
    expected = map_text(artifact(2)).encode() if defect == "different map" else None

    with pytest.raises(publisher.IncompletePublication, match=diagnostic):
        publisher.verify_public(url, SCOPE, map_blob, expected)


def cli_options(url: str) -> list[str]:
    """Use one revision identity across CLI tests."""
    return [
        "--container",
        url,
        "--scope",
        SCOPE,
        "--platform",
        PLATFORM,
        "--toolchain",
        TOOLCHAIN,
        "--revision",
        REVISION,
    ]


@pytest.mark.parametrize(
    ("statuses", "exit_code"), [([404], 1), ([503] * 4, 2), ([403], 2)]
)
def test_planning_can_distinguish_absence_from_an_unavailable_container(
    publisher: ModuleType,
    served: tuple[FakeContainer, str],
    monkeypatch: pytest.MonkeyPatch,
    statuses: list[int],
    exit_code: int,
) -> None:
    """A failed health check distinguishes repairs from transient outages."""
    state, url = served
    state.public_reads = True
    map_blob = publisher.map_name(SCOPE, PLATFORM, TOOLCHAIN, REVISION)
    state.failures[("GET", map_blob)] = statuses.copy()
    monkeypatch.setattr(
        publisher.sys, "argv", ["publisher", "verify-public", *cli_options(url)]
    )

    with pytest.raises(SystemExit) as error:
        publisher.main()
    assert error.value.code == exit_code
    assert state.requests.count(("GET", map_blob)) == len(statuses)


def test_public_readback_must_pass_before_the_publisher_deletes_blobs(
    publisher: ModuleType,
    served: tuple[FakeContainer, str],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A failed anonymous artifact read leaves older publications intact."""
    state, url = served
    state.public_reads = True
    old, departing, current = (artifact(index) for index in range(3))
    put_map(state, "old", 30, old)
    put_map(state, "departing", 60, departing)
    put_artifacts(state, timedelta(days=60), old, departing)
    publication = write_publication(tmp_path / "publication", current)
    state.failures[("GET", blob(current))] = [404]
    monkeypatch.setenv("AZURE_STORAGE_TOKEN", TOKEN)
    monkeypatch.setattr(
        publisher.sys, "argv", ["publisher", str(publication), *cli_options(url)]
    )

    with pytest.raises(SystemExit) as error:
        publisher.main()
    assert error.value.code == 1
    assert state.requests[-1] == ("GET", blob(current))
    assert all(method != "DELETE" for method, _ in state.requests)
