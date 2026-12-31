"""Publish a merged Lake cache stage to an Azure Blob Storage container.

Used by the `Lake cache` workflow after `merge-lake-cache-stages.py`. Lake
reads a remote cache with plain HTTPS GETs, so a container that allows
anonymous blob reads serves it as is. Lake uploads only with S3 request
signing, which Azure does not accept, so this script writes Lake's layout
itself, as `lake cache put-staged` would:

    artifacts/<scope>/<content hash>.art
    revisions/<scope>/pt/<platform>/tc/<toolchain directory>/<revision>.jsonl

Artifacts already in the container at their expected sizes are reused by
content hash (Lake verifies the hash on download). The map goes up last.
Anonymous readback checks the map and every artifact it names before
retention runs. A map's artifacts survive at least a day after the map
expires. Its last references are recorded under `retired-revisions/` during
this grace period.

Requests carry the OAuth token in AZURE_STORAGE_TOKEN, issued for
https://storage.azure.com/ to an identity that may write the container.

Usage:
    publish-lake-cache.py PUBLICATION_DIR --container URL --scope OWNER/REPO
        --platform TRIPLE --toolchain TOOLCHAIN --revision SHA [--keep-days N]
    publish-lake-cache.py verify-public --container URL --scope OWNER/REPO
        --platform TRIPLE --toolchain TOOLCHAIN --revision SHA [--expect-map PATH]
"""

import argparse
import concurrent.futures
import email.utils
import http.client
import json
import os
import re
import sys
import threading
import time
import urllib.parse
import xml.etree.ElementTree as ElementTree
from collections.abc import Callable, Iterable
from contextlib import nullcontext
from datetime import UTC, datetime, timedelta
from pathlib import Path
from typing import NamedTuple

MAP_NAME = "outputs.jsonl"
# Lake.CacheMap.schemaVersion in the pinned toolchain.
MAP_SCHEMA_VERSION = "2026-03-17"
API_VERSION = "2023-11-03"
ARTIFACT_TYPE = "application/vnd.reservoir.artifact"
MAP_TYPE = "application/vnd.reservoir.outputs+json-lines"
ARTIFACT_FILE = re.compile(r"([0-9a-f]{16})\.[a-z]{1,8}")
INPUT_HASH = re.compile(r"[0-9a-f]{16}")
PATH_COMPONENT = re.compile(r"[A-Za-z0-9._-]+")
REVISION = re.compile(r"[0-9a-f]{40}")
RETRIED_STATUSES = {408, 429, 500, 502, 503, 504}
ATTEMPTS = 4
RETRY_DELAY_SECONDS = 2.0
TIMEOUT_SECONDS = 300
WORKERS = 32
# Keep artifacts accessible to readers of recently retired maps.
GRACE_PERIOD = timedelta(days=1)


class PublishError(Exception):
    """The container refused a request, or holds something unexpected."""


class IncompletePublication(PublishError):
    """The revision has a missing, mismatched or malformed public output."""


class BlobRequestError(PublishError):
    """A Blob Storage request returned an unsuccessful HTTP status."""

    def __init__(self, status: int, message: str) -> None:
        """Keep the HTTP status available to the anonymous reader."""
        super().__init__(message)
        self.status = status


class BlobProperties(NamedTuple):
    """Storage metadata used for artifact reuse and retention."""

    modified: datetime
    size: int


class Container:
    """An Azure Blob Storage container, read anonymously or with OAuth."""

    def __init__(self, url: str, token: str | None = None) -> None:
        """Address the container at `url`."""
        self.url = url.rstrip("/")
        self.token = token
        self.local = threading.local()

    def connection(self) -> http.client.HTTPConnection:
        """Return the calling thread's connection, which its requests share.

        The pool has over 100,000 artifacts. A GitHub runner can open about 4,000
        connections to one address in four minutes, then waits for old ones to
        expire, so a connection for each artifact takes hours.
        """
        if not hasattr(self.local, "connection"):
            address = urllib.parse.urlsplit(self.url)
            secure = address.scheme == "https"
            kind = http.client.HTTPSConnection if secure else http.client.HTTPConnection
            self.local.connection = kind(address.netloc, timeout=TIMEOUT_SECONDS)
        return self.local.connection

    def send(
        self,
        method: str,
        name: str = "",
        query: dict[str, str] | None = None,
        upload: tuple[Path | bytes, str] | None = None,
        missing_ok: bool = False,
        sample: bool = False,
    ) -> bytes:
        """Send one request, retrying throttling, server errors and lost connections.

        With `missing_ok`, a 404 counts as success: a retried deletion finds
        the blob gone when the first attempt's reply was lost.
        """
        for attempt in range(1, ATTEMPTS + 1):
            try:
                return self.attempt(method, name, query, upload, sample)
            except BlobRequestError as error:
                if error.status == 404 and missing_ok:
                    return b""
                if error.status not in RETRIED_STATUSES or attempt == ATTEMPTS:
                    raise
            except (OSError, http.client.HTTPException) as error:
                if attempt == ATTEMPTS:
                    raise PublishError(
                        f"{method} {name or '(container)'}: {error}"
                    ) from error
            time.sleep(RETRY_DELAY_SECONDS * 2 ** (attempt - 1))
        raise AssertionError("unreachable")

    def attempt(
        self,
        method: str,
        name: str,
        query: dict[str, str] | None,
        upload: tuple[Path | bytes, str] | None,
        sample: bool,
    ) -> bytes:
        """Send a request once; an upload streams its file as a block blob."""
        target = urllib.parse.urlsplit(self.url).path
        if name:
            target += f"/{urllib.parse.quote(name)}"
        if query:
            target += "?" + urllib.parse.urlencode(query)
        headers = {}
        if self.token is not None:
            headers = {
                "Authorization": f"Bearer {self.token}",
                "x-ms-version": API_VERSION,
                "x-ms-date": email.utils.formatdate(usegmt=True),
            }
        if sample:
            headers["Range"] = "bytes=0-0"
        data = None
        if upload is not None:
            data, content_type = upload
            size = data.stat().st_size if isinstance(data, Path) else len(data)
            headers |= {
                "x-ms-blob-type": "BlockBlob",
                "Content-Type": content_type,
                "Content-Length": str(size),
            }
        opened = data.open("rb") if isinstance(data, Path) else nullcontext(data)
        connection = self.connection()
        try:
            with opened as body:
                connection.request(method, target, body, headers)
                response = connection.getresponse()
            if response.status >= 300:
                detail = response.read(500).decode(errors="replace")
                message = f"{method} {name or '(container)'}: HTTP {response.status}"
                raise BlobRequestError(response.status, f"{message}\n{detail}")
            contents = response.read(1) if sample else response.read()
        except BaseException:
            # The next request reconnects.
            connection.close()
            raise
        if not response.isclosed():
            # Unread bytes would be taken for the next response.
            connection.close()
        return contents

    def list(self, prefix: str) -> dict[str, BlobProperties]:
        """Return the blobs under `prefix`, with their modification times and sizes."""
        blobs: dict[str, BlobProperties] = {}
        query = {"restype": "container", "comp": "list", "prefix": prefix}
        while True:
            listing = ElementTree.fromstring(self.send("GET", query=query))
            for blob in listing.iter("Blob"):
                modified = blob.findtext("Properties/Last-Modified") or ""
                blobs[blob.findtext("Name") or ""] = BlobProperties(
                    email.utils.parsedate_to_datetime(modified),
                    int(blob.findtext("Properties/Content-Length") or ""),
                )
            marker = listing.findtext("NextMarker")
            if not marker:
                return blobs
            query["marker"] = marker

    def put(self, name: str, data: Path | bytes, content_type: str) -> None:
        """Upload data as the blob `name`, replacing any blob of that name."""
        self.send("PUT", name, upload=(data, content_type))

    def get(self, name: str) -> bytes:
        """Download the blob `name`."""
        return self.send("GET", name)

    def delete(self, name: str) -> None:
        """Delete the blob `name`, if it still exists."""
        self.send("DELETE", name, missing_ok=True)


def run_parallel(action: Callable[..., object], items: Iterable[object]) -> None:
    """Apply `action` to every item on a thread pool, raising the first failure."""
    with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
        try:
            for _ in pool.map(action, items):
                pass
        except Exception:
            pool.shutdown(cancel_futures=True)
            raise


def map_artifact_files(contents: bytes, name: str) -> set[str]:
    """Validate a full revision map and return its staged artifact filenames."""
    try:
        lines = contents.decode().removesuffix("\n").split("\n")
    except UnicodeDecodeError as error:
        raise IncompletePublication(f"{name}: invalid UTF-8") from error
    if len(lines) < 2:
        raise IncompletePublication(f"{name}: revision map has no artifact mappings")
    files: dict[str, str] = {}
    try:
        if json.loads(lines[0]) != MAP_SCHEMA_VERSION:
            raise IncompletePublication(f"{name}: unsupported map schema version")
        for number, line in enumerate(lines[1:], start=2):
            row = json.loads(line)
            if (
                not isinstance(row, list)
                or len(row) != 2
                or not all(isinstance(value, str) for value in row)
                or not INPUT_HASH.fullmatch(row[0])
                or not ARTIFACT_FILE.fullmatch(row[1])
                or row[0] in files
            ):
                raise IncompletePublication(
                    f"{name}:{number}: unexpected map row {line!r}"
                )
            files[row[0]] = row[1]
    except (json.JSONDecodeError, RecursionError) as error:
        raise IncompletePublication(f"{name}: invalid map JSON: {error}") from error
    return set(files.values())


def blob_hash(artifact_file: str) -> str:
    """Return the content hash an artifact file or blob is named after."""
    return artifact_file.rsplit("/", 1)[-1].split(".")[0]


def artifact_blob(scope: str, file: str) -> str:
    """Return the artifact blob path, which uses Lake's wire extension."""
    return f"artifacts/{scope}/{blob_hash(file)}.art"


def map_name(scope: str, platform: str, toolchain: str, revision: str) -> str:
    """Return the blob name of a revision's map, as Lake spells its URL."""
    # Lake's spelling of a toolchain in paths, as in elan's toolchain directories.
    directory = toolchain.replace("/", "--").replace(":", "---")
    components = [*scope.split("/"), platform, directory]
    # Lake percent-encodes each component; these need no encoding, so the
    # blob names equal the paths Lake requests.
    if not all(PATH_COMPONENT.fullmatch(component) for component in components):
        raise PublishError(f"unsupported scope, platform or toolchain: {components}")
    if not REVISION.fullmatch(revision):
        raise PublishError(f"not a full commit hash: {revision!r}")
    return f"revisions/{scope}/pt/{platform}/tc/{directory}/{revision}.jsonl"


def publish(container: Container, publication: Path, scope: str, map_blob: str) -> None:
    """Upload missing or truncated artifacts, then the publication's map."""
    prefix = f"artifacts/{scope}/"
    map_path = publication / MAP_NAME
    files = map_artifact_files(map_path.read_bytes(), str(map_path))
    staged = {artifact_blob(scope, file): publication / file for file in files}
    present = container.list(prefix)
    new = sorted(
        (name, path)
        for name, path in staged.items()
        if name not in present or present[name].size != path.stat().st_size
    )
    print(
        f"Uploading {len(new)} of {len(staged)} artifacts; the rest are published.",
        flush=True,
    )
    run_parallel(lambda item: container.put(*item, ARTIFACT_TYPE), new)
    container.put(map_blob, publication / MAP_NAME, MAP_TYPE)
    print(f"Uploaded {map_blob}", flush=True)


def verify_public(
    container_url: str, scope: str, map_blob: str, expected_map: bytes | None = None
) -> int:
    """Verify the anonymous map and read one byte from each referenced blob."""
    public = Container(container_url)

    def read_artifact(name: str) -> None:
        # A range GET checks the same public operation Lake uses without
        # downloading the entire pool to the publisher or planner.
        if not public.send("GET", name, sample=True):
            raise IncompletePublication(f"{name}: no public artifact bytes")

    try:
        contents = public.get(map_blob)
        files = map_artifact_files(contents, map_blob)
        if expected_map is not None and contents != expected_map:
            raise IncompletePublication(
                f"{map_blob}: public map does not match the uploaded map"
            )
        artifacts = {artifact_blob(scope, file) for file in files}
        run_parallel(read_artifact, sorted(artifacts))
    except BlobRequestError as error:
        if error.status in {404, 410, 416}:
            raise IncompletePublication(str(error)) from error
        raise
    return len(artifacts)


def collect_garbage(
    container: Container, scope: str, keep_days: int, now: datetime
) -> None:
    """Retire expired maps before pruning artifacts past their grace period."""
    maps = container.list(f"revisions/{scope}/")
    if not maps:
        return
    newest = max(maps, key=lambda name: maps[name].modified)
    cutoff = now - timedelta(days=keep_days)
    expired = {
        name
        for name, properties in maps.items()
        if properties.modified < cutoff and name != newest
    }
    retirement_prefix = f"retired-revisions/{scope}/"
    retirements = container.list(retirement_prefix)
    retirement_cutoff = now - GRACE_PERIOD
    referenced: set[str] = set()
    retiring: dict[str, bytes] = {}
    # Snapshot and validate every live map before removing any blobs.
    for name in sorted(maps):
        data = container.get(name)
        referenced.update(blob_hash(file) for file in map_artifact_files(data, name))
        if name in expired:
            retiring[f"retired-{name}"] = data
    expired_retirements = []
    for name, properties in retirements.items():
        if name in retiring:
            continue
        if properties.modified < retirement_cutoff:
            expired_retirements.append(name)
            continue
        referenced |= {
            blob_hash(file) for file in map_artifact_files(container.get(name), name)
        }
    unused = [
        name
        for name, properties in container.list(f"artifacts/{scope}/").items()
        if blob_hash(name) not in referenced and properties.modified < retirement_cutoff
    ]
    # Write the grace-period records before removing the public map URLs.
    for name, data in retiring.items():
        container.put(name, data, MAP_TYPE)
    run_parallel(container.delete, expired)
    run_parallel(container.delete, expired_retirements)
    run_parallel(container.delete, unused)
    print(f"Deleted {len(expired)} expired maps and {len(unused)} unused artifacts.")


def main() -> None:
    """Verify a public revision, or publish and prune the container."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    verify_only = sys.argv[1:2] == ["verify-public"]
    if verify_only:
        parser.prog += " verify-public"
        parser.add_argument("--expect-map", type=Path)
    else:
        parser.add_argument("publication", type=Path)
        parser.add_argument("--keep-days", type=int, default=30, help="map retention")
    parser.add_argument("--container", required=True, help="the container's URL")
    parser.add_argument("--scope", required=True, help="Lake's repository scope")
    parser.add_argument("--platform", required=True)
    parser.add_argument("--toolchain", required=True)
    parser.add_argument("--revision", required=True)
    arguments = parser.parse_args(sys.argv[2:] if verify_only else None)
    try:
        map_blob = map_name(
            arguments.scope, arguments.platform, arguments.toolchain, arguments.revision
        )
        if verify_only:
            expected = (
                arguments.expect_map.read_bytes() if arguments.expect_map else None
            )
            count = verify_public(
                arguments.container, arguments.scope, map_blob, expected
            )
            print(f"Public readback verified {map_blob} and {count} artifacts.")
            return
        token = os.environ.get("AZURE_STORAGE_TOKEN", "")
        if not token:
            raise PublishError("AZURE_STORAGE_TOKEN is not set.")
        container = Container(arguments.container, token)
        publish(container, arguments.publication, arguments.scope, map_blob)
        expected = (arguments.publication / MAP_NAME).read_bytes()
        count = verify_public(arguments.container, arguments.scope, map_blob, expected)
        print(f"Public readback verified {map_blob} and {count} artifacts.")
        collect_garbage(
            container, arguments.scope, arguments.keep_days, datetime.now(UTC)
        )
    except (PublishError, OSError, ValueError, ElementTree.ParseError) as error:
        if verify_only and isinstance(error, IncompletePublication):
            print(f"::notice::{error}", file=sys.stderr)
            sys.exit(1)
        print(f"::error::{error}", file=sys.stderr)
        sys.exit(2 if verify_only else 1)


if __name__ == "__main__":
    main()
