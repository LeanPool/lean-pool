"""Find and download the pool build image, one large file in an artifact.

``actions/cache`` stores what it downloads and then unpacks it, so a 34 GB file
is written twice, and all its requests use one link that expires after ten
minutes. This asks for ranges of the artifact in parallel, writes each where it
belongs, and takes a new link when the old one ages.

It works because ``upload-artifact`` with compression level 0 stores the file
unchanged inside its zip archive. It uses only the standard library: the proof
profile runs it on its own, next to revisions that may predate it.
"""

import argparse
import json
import os
import sys
import threading
import time
import urllib.error
import urllib.request
import zipfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPException
from io import RawIOBase
from pathlib import Path

CHUNK_BYTES = 32 * 1024 * 1024
BUFFER_BYTES = 1024 * 1024
ATTEMPTS = 6
# GitHub's links last ten minutes.
LINK_SECONDS = 480
TIMEOUT_SECONDS = 60
# An answer that ends early raises an exception that is no ``OSError``.
UNANSWERED = (OSError, HTTPException)


class _KeepRedirect(urllib.request.HTTPRedirectHandler):
    """Hand the redirect back: its target must not receive the GitHub token."""

    def redirect_request(self, *_: object) -> None:
        """Follow nothing."""


class Artifact:
    """Byte ranges of an artifact's zip archive."""

    def __init__(self, repository: str, identifier: int, token: str) -> None:
        """Name the artifact; nothing is requested yet."""
        server = os.environ.get("GITHUB_API_URL", "https://api.github.com")
        self.endpoint = f"{server}/repos/{repository}/actions/artifacts/{identifier}"
        self.token = token
        self.lock = threading.Lock()
        self.link = ""
        self.link_time = 0.0

    def signed_link(self) -> str:
        """The current download link, renewed when it is old or was refused."""
        with self.lock:
            aged = time.monotonic() - self.link_time > LINK_SECONDS
            if not self.link or aged:
                self.link = self._request_link()
                self.link_time = time.monotonic()
            return self.link

    def exists(self) -> bool:
        """Whether GitHub still holds the archive."""
        try:
            with self._ask_github("") as response:
                return not json.load(response)["expired"]
        except urllib.error.HTTPError as response:
            if response.code in (404, 410):
                return False
            raise

    def _ask_github(self, path: str):
        """Send the token to GitHub's API, and to nobody it redirects to."""
        request = urllib.request.Request(
            self.endpoint + path,
            headers={
                "Authorization": f"Bearer {self.token}",
                "Accept": "application/vnd.github+json",
            },
        )
        opener = urllib.request.build_opener(_KeepRedirect)
        return opener.open(request, timeout=TIMEOUT_SECONDS)

    def _request_link(self) -> str:
        try:
            self._ask_github("/zip").close()
        except urllib.error.HTTPError as response:
            if response.code == 302:
                return response.headers["Location"]
            raise
        raise OSError("GitHub returned no download link")

    def open_range(self, start: int, end: int):
        """Request the bytes from ``start`` up to but not including ``end``."""
        link = self.signed_link()
        request = urllib.request.Request(
            link, headers={"Range": f"bytes={start}-{end - 1}"}
        )
        try:
            response = urllib.request.urlopen(request, timeout=TIMEOUT_SECONDS)
        except urllib.error.HTTPError:
            self._discard(link)
            raise
        if response.status != 206:
            response.close()
            raise OSError(f"expected a partial response, got {response.status}")
        return response

    def _discard(self, link: str) -> None:
        """Drop a refused link, unless another request has replaced it already."""
        with self.lock:
            if self.link == link:
                self.link = ""

    def size(self) -> int:
        """The length of the whole archive."""
        with self.open_range(0, 1) as response:
            return int(response.headers["Content-Range"].rpartition("/")[2])


class _RemoteFile(RawIOBase):
    """Let ``zipfile`` read the archive's directory without downloading it."""

    def __init__(self, artifact: Artifact) -> None:
        self.artifact = artifact
        self.length = artifact.size()
        self.position = 0

    def seekable(self) -> bool:
        """Ranges can start anywhere."""
        return True

    def readable(self) -> bool:
        """The archive is only read."""
        return True

    def tell(self) -> int:
        """The current offset."""
        return self.position

    def seek(self, offset: int, whence: int = os.SEEK_SET) -> int:
        """Move without requesting anything."""
        origin = {
            os.SEEK_SET: 0,
            os.SEEK_CUR: self.position,
            os.SEEK_END: self.length,
        }[whence]
        self.position = max(0, origin + offset)
        return self.position

    def read(self, count: int = -1) -> bytes:
        """Request exactly the bytes asked for."""
        end = self.length if count < 0 else min(self.length, self.position + count)
        if end <= self.position:
            return b""
        with self.artifact.open_range(self.position, end) as response:
            data = response.read()
        self.position += len(data)
        return data


def stored_member(artifact: Artifact) -> tuple[int, int]:
    """Offset and length of the archive's only file, which must be uncompressed."""
    remote = _RemoteFile(artifact)
    with zipfile.ZipFile(remote) as archive:
        members = archive.infolist()
        if len(members) != 1 or members[0].compress_type != zipfile.ZIP_STORED:
            raise ValueError("the artifact is not one uncompressed file")
        member = members[0]
    remote.seek(member.header_offset)
    header = remote.read(30)
    if header[:4] != b"PK\x03\x04":
        raise ValueError("the artifact has no file header where it should")
    names = int.from_bytes(header[26:28], "little") + int.from_bytes(
        header[28:30], "little"
    )
    return member.header_offset + len(header) + names, member.file_size


def persistent[T](request: Callable[[], T]) -> T:
    """Repeat a small request that a busy or restarting server did not answer."""
    for attempt in range(ATTEMPTS - 1):
        try:
            return request()
        except UNANSWERED as error:
            print(f"{error}; retrying", file=sys.stderr, flush=True)
            time.sleep(2**attempt)
    return request()


def _copy_range(
    artifact: Artifact, descriptor: int, source: int, target: int, count: int
) -> int:
    """Copy one range; return the bytes that arrived before it ended or failed."""
    done = 0
    buffer = memoryview(bytearray(BUFFER_BYTES))
    try:
        with artifact.open_range(source, source + count) as response:
            while read := response.readinto(buffer):
                os.pwrite(descriptor, buffer[:read], target + done)
                done += read
    except UNANSWERED as error:
        print(f"range at {source}: {error}; retrying", file=sys.stderr, flush=True)
    return done


def fetch(artifact: Artifact, destination: Path, workers: int) -> int:
    """Download the artifact's file with parallel requests; return its length."""
    offset, length = persistent(lambda: stored_member(artifact))

    def copy(start: int) -> None:
        end = min(start + CHUNK_BYTES, length)
        for attempt in range(ATTEMPTS):
            start += _copy_range(
                artifact, descriptor, offset + start, start, end - start
            )
            if start == end:
                return
            time.sleep(2**attempt)
        raise OSError(f"no answer for the bytes before {end}")

    descriptor = os.open(destination, os.O_CREAT | os.O_WRONLY | os.O_TRUNC, 0o644)
    try:
        os.truncate(descriptor, length)
        with ThreadPoolExecutor(workers) as pool:
            for _ in pool.map(copy, range(0, length, CHUNK_BYTES)):
                pass
    finally:
        os.close(descriptor)
    return length


def find(artifact: Artifact) -> bool:
    """Whether the image is still there; a job without it builds from an older one."""
    if persistent(artifact.exists):
        return True
    print(
        f"::warning title=Pool build image is gone::{artifact.endpoint}",
        file=sys.stderr,
    )
    return False


def main() -> None:
    """Print a step output that names the image, or download it."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    finding = commands.add_parser("find")
    finding.add_argument("name", type=Path, help="file that holds the number")
    fetching = commands.add_parser("fetch")
    fetching.add_argument("artifact", type=int)
    fetching.add_argument("destination", type=Path)
    fetching.add_argument("--workers", type=int, default=16)
    arguments = parser.parse_args()
    finds = arguments.command == "find"
    identifier = int(arguments.name.read_text()) if finds else arguments.artifact
    artifact = Artifact(
        os.environ["GITHUB_REPOSITORY"], identifier, os.environ["GH_TOKEN"]
    )
    if finds:
        print(f"artifact={identifier if find(artifact) else ''}")
        return
    began = time.monotonic()
    length = fetch(artifact, arguments.destination, arguments.workers)
    seconds = time.monotonic() - began
    print(
        f"{length / 1e9:.1f} GB in {seconds:.0f} s, {length / 1e6 / seconds:.0f} MB/s"
    )


if __name__ == "__main__":
    main()
