"""Read Lean sources for the site generator, whose slowest step this was.

``SourceFile.from_text`` walks a source one character at a time, which took
more than half of the time to generate the site. This module builds the same
object with regular expressions that skip to the next comment or string. It is
a separate module because ``source_text.py`` is part of the fingerprint of
every project's extraction: an edit there extracts the whole pool again, for
about three hours. Move it there with the next change that does so anyway.
"""

from __future__ import annotations

import re

from lean_pool.exposition.source_text import SourceFile

_OPENING = re.compile(r'--|/-|"')
_COMMENT_EDGE = re.compile(r"/-|-/")
_STRING_END = re.compile(r'(?:[^"\\]++|\\.)*+(?:"|\\?\Z)', re.DOTALL)
_ESCAPE = re.compile(r"\\.", re.DOTALL)
_VISIBLE = re.compile(r"[^\n]+")
_NEWLINE = re.compile(r"\n")


def _blank(text: str) -> str:
    """Replace everything but the newlines with spaces."""
    return _VISIBLE.sub(lambda match: " " * len(match.group()), text)


def _comment_end(text: str, start: int) -> int:
    """Return where the block comment that opens at ``start`` ends, nested ones too."""
    depth = 0
    for edge in _COMMENT_EDGE.finditer(text, start):
        depth += 1 if edge.group() == "/-" else -1
        if depth == 0:
            return edge.end()
    return len(text)


def blanked_code(text: str) -> str:
    """Return what ``source_text.code_view`` returns for ``text``."""
    pieces: list[str] = []
    position = 0
    while opening := _OPENING.search(text, position):
        start = opening.start()
        pieces.append(text[position:start])
        if opening.group() == "--":
            newline = text.find("\n", start)
            position = len(text) if newline < 0 else newline
            pieces.append(" " * (position - start))
        elif opening.group() == "/-":
            position = _comment_end(text, start)
            pieces.append(_blank(text[start:position]))
        else:
            position = _STRING_END.match(text, start + 1).end()
            # An escaped newline is blanked with its backslash.
            string = _ESCAPE.sub("  ", text[start:position])
            pieces.append(_blank(string))
    pieces.append(text[position:])
    return "".join(pieces)


def read_source(text: str) -> SourceFile:
    """Return what ``SourceFile.from_text`` returns for ``text``."""
    offsets = [0]
    offsets.extend(newline.end() for newline in _NEWLINE.finditer(text))
    return SourceFile(text=text, code=blanked_code(text), line_offsets=offsets)
