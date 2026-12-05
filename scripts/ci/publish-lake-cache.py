"""Publish a merged Lake cache stage to an Azure Blob Storage container.

Used by the `Lake cache` workflow after `merge-lake-cache-stages.py`. Lake
reads a remote cache with plain HTTPS GETs, so a container that allows
anonymous blob reads serves it as is. Lake uploads only with S3 request
signing, which Azure does not accept, so this script writes Lake's layout
itself, as `lake cache put-staged` would:

    artifacts/<scope>/<content hash>.art
    revisions/<scope>/pt/<platform>/tc/<toolchain directory>/<revision>.jsonl

Artifacts already in the container are not sent again, since their names are
their content hashes (and Lake checks each download against its hash). The
map goes up last, so a published map never names a missing artifact. Then
maps older than the retention period are deleted, except the newest, and so
are artifacts that no remaining map names.

Requests carry the OAuth token in AZURE_STORAGE_TOKEN, issued for
https://storage.azure.com/ to an identity that may write the container.

Usage:
    publish-lake-cache.py PUBLICATION_DIR --container URL --scope OWNER/REPO
        --platform TRIPLE --toolchain TOOLCHAIN --revision SHA [--keep-days N]
"""

import argparse
import concurrent.futures
import email.utils
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ElementTree
from collections.abc import Callable, Iterable
from datetime import UTC, datetime, timedelta
from pathlib import Path

MAP_NAME = "outputs.jsonl"
API_VERSION = "2023-11-03"
ARTIFACT_TYPE = "application/vnd.reservoir.artifact"
MAP_TYPE = "application/vnd.reservoir.outputs+json-lines"
ARTIFACT_FILE = re.compile(r"([0-9a-f]{16})\.[a-z]{1,8}")
PATH_COMPONENT = re.compile(r"[A-Za-z0-9._-]+")
REVISION = re.compile(r"[0-9a-f]{40}")
RETRIED_STATUSES = {408, 429, 500, 502, 503, 504}
ATTEMPTS = 4
RETRY_DELAY_SECONDS = 2.0
WORKERS = 32
# Artifacts this young are kept even when no map names them yet.
GRACE_PERIOD = timedelta(days=1)


class PublishError(Exception):
    """The container refused a request, or holds something unexpected."""


class Container:
    """An Azure Blob Storage container, reached with an OAuth bearer token."""

    def __init__(self, url: str, token: str) -> None:
        """Address the container at `url` with `token`."""
        self.url = url.rstrip("/")
        self.token = token

    def send(
        self,
        method: str,
        name: str = "",
        query: dict[str, str] | None = None,
        upload: tuple[Path, str] | None = None,
        missing_ok: bool = False,
    ) -> bytes:
        """Send one request, retrying throttling, server errors and lost connections.

        With `missing_ok`, a 404 counts as success: a retried deletion finds
        the blob gone when the first attempt's reply was lost.
        """
        url = f"{self.url}/{urllib.parse.quote(name)}" if name else self.url
        if query:
            url += "?" + urllib.parse.urlencode(query)
        for attempt in range(1, ATTEMPTS + 1):
            try:
                return self.attempt(method, url, upload)
            except urllib.error.HTTPError as error:
                if error.code == 404 and missing_ok:
                    return b""
                if error.code not in RETRIED_STATUSES or attempt == ATTEMPTS:
                    detail = error.read()[:500].decode(errors="replace")
                    message = f"{method} {name or '(container)'}: HTTP {error.code}"
                    raise PublishError(f"{message}\n{detail}") from error
            except (urllib.error.URLError, TimeoutError, ConnectionError):
                if attempt == ATTEMPTS:
                    raise
            time.sleep(RETRY_DELAY_SECONDS * 2 ** (attempt - 1))
        raise AssertionError("unreachable")

    def attempt(self, method: str, url: str, upload: tuple[Path, str] | None) -> bytes:
        """Send a request once; an upload streams its file as a block blob."""
        headers = {
            "Authorization": f"Bearer {self.token}",
            "x-ms-version": API_VERSION,
            "x-ms-date": email.utils.formatdate(usegmt=True),
        }
        if upload is None:
            request = urllib.request.Request(url, headers=headers, method=method)
            with urllib.request.urlopen(request, timeout=300) as response:
                return response.read()
        path, content_type = upload
        headers |= {
            "x-ms-blob-type": "BlockBlob",
            "Content-Type": content_type,
            "Content-Length": str(path.stat().st_size),
        }
        with path.open("rb") as body:
            request = urllib.request.Request(url, body, headers, method=method)
            with urllib.request.urlopen(request, timeout=300) as response:
                return response.read()

    def list(self, prefix: str) -> dict[str, datetime]:
        """Return the blobs under `prefix`, with their modification times."""
        blobs: dict[str, datetime] = {}
        query = {"restype": "container", "comp": "list", "prefix": prefix}
        while True:
            listing = ElementTree.fromstring(self.send("GET", query=query))
            for blob in listing.iter("Blob"):
                modified = blob.findtext("Properties/Last-Modified") or ""
                blobs[blob.findtext("Name") or ""] = email.utils.parsedate_to_datetime(
                    modified
                )
            marker = listing.findtext("NextMarker")
            if not marker:
                return blobs
            query["marker"] = marker

    def put(self, name: str, path: Path, content_type: str) -> None:
        """Upload a file as the blob `name`, replacing any blob of that name."""
        self.send("PUT", name, upload=(path, content_type))

    def get(self, name: str) -> bytes:
        """Download the blob `name`."""
        return self.send("GET", name)

    def delete(self, name: str) -> None:
        """Delete the blob `name`, if it still exists."""
        self.send("DELETE", name, missing_ok=True)


def run_parallel(action: Callable[..., object], items: Iterable[object]) -> None:
    """Apply `action` to every item on a thread pool, raising the first failure."""
    with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
        for _ in pool.map(action, items):
            pass


def map_artifact_files(text: str) -> set[str]:
    """Return the artifact files a map names, as `<content hash>.<ext>`."""
    files = set()
    for line in text.splitlines()[1:]:
        row = json.loads(line)
        output = row[1] if isinstance(row, list) and len(row) == 2 else None
        if not isinstance(output, str) or not ARTIFACT_FILE.fullmatch(output):
            raise PublishError(f"unexpected map row {line!r}")
        files.add(output)
    return files


def blob_hash(artifact_file: str) -> str:
    """Return the content hash an artifact file or blob is named after."""
    return artifact_file.rsplit("/", 1)[-1].split(".")[0]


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
    """Upload the publication's new artifacts, then its map."""
    prefix = f"artifacts/{scope}/"
    files = map_artifact_files((publication / MAP_NAME).read_text())
    staged = {f"{prefix}{blob_hash(file)}.art": publication / file for file in files}
    present = container.list(prefix)
    new = sorted((name, path) for name, path in staged.items() if name not in present)
    print(f"Uploading {len(new)} of {len(staged)} artifacts; the rest are published.")
    run_parallel(lambda item: container.put(*item, ARTIFACT_TYPE), new)
    container.put(map_blob, publication / MAP_NAME, MAP_TYPE)
    print(f"Published {map_blob}")


def collect_garbage(
    container: Container, scope: str, keep_days: int, now: datetime
) -> None:
    """Delete expired maps but the newest, then artifacts no remaining map names."""
    maps = container.list(f"revisions/{scope}/")
    if not maps:
        return
    newest = max(maps, key=lambda name: maps[name])
    cutoff = now - timedelta(days=keep_days)
    expired = [
        name for name, modified in maps.items() if modified < cutoff and name != newest
    ]
    run_parallel(container.delete, expired)
    referenced: set[str] = set()
    for name in sorted(set(maps) - set(expired)):
        referenced |= {
            blob_hash(file) for file in map_artifact_files(container.get(name).decode())
        }
    unused = [
        name
        for name, modified in container.list(f"artifacts/{scope}/").items()
        if blob_hash(name) not in referenced and modified < now - GRACE_PERIOD
    ]
    run_parallel(container.delete, unused)
    print(f"Deleted {len(expired)} expired maps and {len(unused)} unused artifacts.")


def main() -> None:
    """Publish the merged stage and prune the container."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("publication", type=Path)
    parser.add_argument("--container", required=True, help="the container's URL")
    parser.add_argument("--scope", required=True, help="Lake's repository scope")
    parser.add_argument("--platform", required=True)
    parser.add_argument("--toolchain", required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--keep-days", type=int, default=30, help="map retention")
    arguments = parser.parse_args()
    token = os.environ.get("AZURE_STORAGE_TOKEN", "")
    if not token:
        sys.exit("::error::AZURE_STORAGE_TOKEN is not set.")
    container = Container(arguments.container, token)
    try:
        map_blob = map_name(
            arguments.scope, arguments.platform, arguments.toolchain, arguments.revision
        )
        publish(container, arguments.publication, arguments.scope, map_blob)
        collect_garbage(
            container, arguments.scope, arguments.keep_days, datetime.now(UTC)
        )
    except PublishError as error:
        sys.exit(f"::error::{error}")


if __name__ == "__main__":
    main()
