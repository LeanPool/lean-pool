"""Shorten doc-gen's module pages without changing what a browser makes of them.

doc-gen spells every local link from the site's root, even one to the page it is
on, quotes every attribute value and closes elements that have no end tag. Those
spellings are an eighth of the pages, and GitHub Pages refuses a site over its size
limit. Each page is rewritten to the same document: the same elements, text and
attributes in the same order, with every link and script leading to the same
address. Only these spellings change:

- a link to the page itself keeps its fragment alone (`#Nat.foo`);
- any other local link takes the shortest path from the page's own directory;
- an `https:` link leaves out the scheme, which is the site's own;
- quotes go where HTML does not need them;
- `</meta>`, `</link>` and `</input>` go: HTML ignores them;
- the slash that closes an element without an end tag in its start tag
  (`<meta charset="UTF-8"/>`) goes: HTML ignores it on those elements. A page with
  SVG or MathML keeps it, because there the slash does close the element.

Since Lean 4.37 doc-gen renders through Lean's own HTML printer, which writes that
slash; before, it wrote the end tags. That printer also leaves `<` as it is in a
quoted value, as in the address of a notation (`id="Demo.«term_<_»"`), where doc-gen
wrote `&lt;`. Both spellings are read.

doc-gen's scripts do not depend on them. They build links from the `SITE_ROOT`
constant, which stays, and otherwise read resolved addresses or follow a link.

One element goes: the `<link>` that asks the browser for the search data ahead of
the script that needs it. `documentation_search` moves that data.

Pages outside `LeanPool/` keep doc-gen's spelling. They are few, and `404.html` is
served at every missing address, so it has no address of its own to shorten from.
"""

from __future__ import annotations

import logging
import re
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from lean_pool.documentation_search import SEARCH_DATA

LOGGER = logging.getLogger(__name__)
SPACE = rb"[ \t\n\f\r]"
ATTRIBUTE = (
    rb"([^\x00-\x20\"'<>/=]++)"
    rb"(?:=(?:\"([^\"]*+)\"|'([^']*+)'|([^\x00-\x20\"'<>=`]++)))?+"
)
ATTRIBUTES = re.compile(SPACE + rb"++" + ATTRIBUTE)
ATTRIBUTE_LIST = rb"(?:" + SPACE + rb"++" + ATTRIBUTE + rb")*+"
# The elements that have no content, so that HTML ignores a slash at the end of
# their start tag. On any other element that slash closes nothing, and the tag
# is not read. This is the list of `Lean.Html.isVoidElement`, whose printer
# writes the slash on exactly these.
VOID = rb"(?i:area|base|br|col|embed|hr|img|input|link|meta|param|source|track|wbr)"
END_TAG = rb"</(?P<end>[a-zA-Z][a-zA-Z0-9-]*+)>"
START_TAG = (
    rb"<(?P<name>[a-zA-Z][a-zA-Z0-9-]*+)(?P<attributes>" + ATTRIBUTE_LIST + rb")>"
)
VOID_ATTRIBUTES = rb"(?P<void_attributes>" + ATTRIBUTE_LIST + rb")"
SELF_CLOSED_TAG = rb"<(?P<void>" + VOID + rb")" + VOID_ATTRIBUTES + SPACE + rb"*+/>"
# A match starts with `<` and can hold more of them only in quoted values. Any
# other `<` of a page is markup this module does not know (`unread_markup`).
TAG = re.compile(END_TAG + rb"|" + START_TAG + rb"|" + SELF_CLOSED_TAG)
# Inside these elements a start tag's slash closes any element, a void one too.
FOREIGN_CONTENT = re.compile(rb"<(?i:svg|math)(?:" + SPACE + rb"|[/>])")
# What follows these start tags is text up to their end tag, whatever it looks like.
UNREADABLE_TEXT = re.compile(
    rb"<(?P<element>script|style|title|textarea|iframe|xmp|"
    rb"noembed|noframes|noscript|plaintext)"
    + ATTRIBUTE_LIST
    + rb">[^<]*+(?!</(?P=element)>)"
)
NO_END_TAG = frozenset({b"meta", b"link", b"input"})
ADDRESSES = frozenset({b"href", b"src"})
# A path with an escape or a backslash can mean another one; it stays as it is.
LOCAL_ADDRESS = re.compile(rb"((?:\.\.?/)[^?#&%\\\x00-\x20]*+)((?:[?#].*)?)", re.S)
NEEDS_QUOTES = re.compile(rb"[\x00-\x20\"'<>=`]|/\Z|\A\Z")
SEARCH_DATA_LINK = re.compile(rb"<link\b.*/" + re.escape(SEARCH_DATA.encode()), re.S)
PAGES_PER_TASK = 64


class PageError(ValueError):
    """A page holds markup that cannot be rewritten safely."""


def resolve_path(directory: list[bytes], path: bytes) -> list[bytes] | None:
    """Return the site path a relative one names, or None if it leaves the site."""
    target = list(directory)
    *parents, name = path.split(b"/")
    for part in parents:
        if part == b"..":
            if not target:
                return None
            target.pop()
        elif part != b".":
            target.append(part)
    return None if name in (b".", b"..") else [*target, name]


def relative_path(directory: list[bytes], target: list[bytes]) -> bytes:
    """Return the shortest relative path from a directory to a file of the site."""
    shared = 0
    while (
        shared < min(len(directory), len(target) - 1)
        and directory[shared] == target[shared]
    ):
        shared += 1
    parts = [b".."] * (len(directory) - shared) + target[shared:]
    # An empty first part would read as the server's root, a colon as a scheme.
    if not parts[0] or b":" in parts[0]:
        parts.insert(0, b".")
    return b"/".join(parts)


class Tags(dict[bytes, bytes]):
    """The short form of each tag of one page, worked out when first met."""

    def __init__(self, page: bytes, keep_slash: bool = False) -> None:
        """Take the page's path in the site, from which its links are resolved.

        Args:
            page: The page's path in the site, with forward slashes.
            keep_slash: Whether a start tag's closing slash may mean something.
        """
        super().__init__()
        self.page = page.split(b"/")
        self.directory = self.page[:-1]
        self.keep_slash = keep_slash

    def __missing__(self, tag: bytes) -> bytes:
        """Shorten one tag and remember it."""
        match = TAG.fullmatch(tag)
        if closing := match["end"]:
            short = b"" if closing.lower() in NO_END_TAG else tag
        elif SEARCH_DATA_LINK.match(tag):
            short = b""
        elif match["void"] is None:
            attributes = ATTRIBUTES.sub(self.attribute, match["attributes"])
            short = b"<" + match["name"] + attributes + b">"
        else:
            attributes = ATTRIBUTES.sub(self.attribute, match["void_attributes"])
            # The space keeps the slash out of an attribute value without quotes.
            end = b" />" if self.keep_slash else b">"
            short = b"<" + match["void"] + attributes + end
        self[tag] = short
        return short

    def attribute(self, match: re.Match[bytes]) -> bytes:
        """Spell one attribute as briefly as HTML allows."""
        name, *values = match.groups()
        value = next((item for item in values if item is not None), None)
        if value is None:
            return b" " + name
        if name.lower() in ADDRESSES:
            value = self.address(value)
        if not NEEDS_QUOTES.search(value):
            return b" " + name + b"=" + value
        quote = b"'" if b'"' in value else b'"'
        return b" " + name + b"=" + quote + value + quote

    def address(self, address: bytes) -> bytes:
        """Shorten a local or `https:` address; leave any other as it is."""
        if address.startswith(b"https://"):
            return address.removeprefix(b"https:")
        match = LOCAL_ADDRESS.fullmatch(address)
        target = resolve_path(self.directory, match[1]) if match else None
        if target is None:
            return address
        suffix = match[2]
        if target == self.page and suffix.startswith(b"#"):
            return suffix
        return relative_path(self.directory, target) + suffix


def unread_markup(content: bytes) -> int | None:
    """Return the position of the first `<` outside every known tag, if any."""
    end = 0
    for tag in TAG.finditer(content):
        if (position := content.find(b"<", end, tag.start())) >= 0:
            return position
        end = tag.end()
    position = content.find(b"<", end)
    return position if position >= 0 else None


def compact_page(page: str, content: bytes) -> bytes:
    """Return the shortest spelling of one page.

    Args:
        page: The page's path in the site, with forward slashes.
        content: The page as doc-gen wrote it, or as this function returned it.

    Raises:
        PageError: The page has markup this module does not know, or is cut short.
    """
    tags = Tags(page.encode(), bool(FOREIGN_CONTENT.search(content)))
    short, count = TAG.subn(lambda match: tags[match[0]], content)
    # As many tags as brackets is a page read in full. Only the few pages with a
    # bracket in a quoted value need the second look.
    unread = None if count == content.count(b"<") else unread_markup(content)
    if unread is not None:
        excerpt = content[unread : unread + 80].decode(errors="replace")
        raise PageError(f"{page}: unknown markup at byte {unread}: {excerpt!r}")
    if suspect := UNREADABLE_TEXT.search(content):
        # A tag spelling inside a quoted attribute does not start a text element.
        for tag in TAG.finditer(content):
            if tag.start() >= suspect.start() and (
                text := UNREADABLE_TEXT.match(content, tag.start())
            ):
                raise PageError(f"{page}: unknown text in <{text['element'].decode()}>")
    if not content.startswith(b"<html") or not content.rstrip().endswith(b"</html>"):
        raise PageError(f"{page}: not a complete page")
    return short


def compact_file(site: Path, page: str) -> tuple[int, int]:
    """Rewrite one page in place and return its size before and after."""
    path = site / page
    content = path.read_bytes()
    short = compact_page(page, content)
    if short != content:
        path.write_bytes(short)
    return len(content), len(short)


def compact_pages(site: Path, workers: int | None = None) -> tuple[int, int]:
    """Rewrite every module page of a rendered site in place.

    Args:
        site: The directory doc-gen rendered into.
        workers: Processes to use; by default one for each processor.

    Returns:
        The size of all module pages before and after, in bytes.
    """
    started = time.monotonic()
    paths = (site / "LeanPool").rglob("*.html")
    pages = sorted(path.relative_to(site).as_posix() for path in paths)
    before = after = 0
    with ProcessPoolExecutor(workers) as pool:
        sizes = pool.map(
            compact_file, [site] * len(pages), pages, chunksize=PAGES_PER_TASK
        )
        for old, new in sizes:
            before += old
            after += new
    LOGGER.info(
        "Shortened %s documentation pages from %.2f GB to %.2f GB in %.0f seconds",
        len(pages),
        before / 1e9,
        after / 1e9,
        time.monotonic() - started,
    )
    return before, after
