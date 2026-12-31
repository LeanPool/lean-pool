"""Read Lean sources for the site generator, whose slowest step this was.

``SourceFile.from_text`` walks a source one character at a time, and
``source_text.statement_slice`` a declaration, also past the end of its statement
and through its proof. The functions here return the same with regular expressions
that skip to the next place that matters, and stop where the statement ends. It is
a separate module because ``source_text.py`` is part of the fingerprint of
every project's extraction: an edit there extracts the whole pool again, for
about three hours. Move it there with the next change that does so anyway.
"""

from __future__ import annotations

import re
from collections.abc import Sequence

from lean_pool.exposition import source_text
from lean_pool.exposition.source_text import SourceFile

_OPENING = re.compile(r'--|/-|"')
_COMMENT_EDGE = re.compile(r"/-|-/")
_STRING_END = re.compile(r'(?:[^"\\]++|\\.)*+(?:"|\\?\Z)', re.DOTALL)
_ESCAPE = re.compile(r"\\.", re.DOTALL)
_VISIBLE = re.compile(r"[^\n]+")
_NEWLINE = re.compile(r"\n")
# Each match is one character of a token that can be followed by the next token.
_BOUNDARY_TOKEN = re.compile(
    r"let(?=[ \n\t])|have(?=[ \n\t])|:(?==)|=(?=>)|where|["
    + re.escape("".join(source_text.OPEN_BRACKETS))
    + re.escape("".join(source_text.CLOSE_BRACKETS))
    + "|]"
)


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


def _body_start(code: str, start: int, end: int, bar_always_ends: bool) -> int:
    """Return what ``source_text._find_boundary`` returns.

    The first boundary in the text is the result: a later one is never before it.
    """
    first_bar: int | None = None
    depth = 0
    pending_binders = 0  # top-level `let`/`have` in the type own the next `:=`
    for match in _BOUNDARY_TOKEN.finditer(code, start):
        position, token = match.start(), match.group()
        if position >= end:
            break
        if token in source_text.OPEN_BRACKETS:
            depth += 1
        elif token in source_text.CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth:
            continue
        elif token in ("let", "have"):
            before = code[position - 1] if position > start else " "
            pending_binders += not source_text._ident_char(before)
        elif token == ":":
            if not pending_binders:
                return position
            pending_binders -= 1
        elif token == "=":
            if first_bar is not None:
                return first_bar
        elif token == "where":
            if source_text._WHERE_RE.match(code, position):
                return position
        elif not source_text._line_prefix(code, position).strip():
            if bar_always_ends:
                return position
            first_bar = position if first_bar is None else first_bar
    return end


def statement_slice(
    source: SourceFile,
    declaration_range: Sequence[int],
    selection: Sequence[int],
    fallback_kind: str,
) -> tuple[str, str]:
    """Return the kind and statement that ``source_text.statement_slice`` returns."""
    start = source.offset(declaration_range[0], declaration_range[1])
    end = source.offset(declaration_range[2], declaration_range[3])
    if end <= start:
        return fallback_kind, ""
    code = source.code
    keyword_position = source_text._strip_prefixes(code, start, end)
    keyword = source_text._read_token(code, keyword_position, end)
    if keyword not in source_text.DECLARATION_KEYWORDS:
        line_start = source.line_offsets[declaration_range[0] - 1]
        if source.text[line_start:start].strip():
            return fallback_kind, ""
    after_keyword = keyword_position + len(keyword)
    inductive_like = keyword == "inductive" or (
        keyword == "class"
        and source_text._next_token(code, after_keyword, end) == "inductive"
    )
    scan_start = source_text._boundary_scan_start(
        source, keyword_position, len(keyword), selection, end
    )
    boundary = _body_start(code, scan_start, end, inductive_like)
    statement = source.text[keyword_position:boundary].strip()
    limit = source_text.STATEMENT_CHARACTER_LIMIT
    if len(statement) > limit:
        statement = statement[: limit - 1].rstrip() + "…"
    kind = keyword if keyword in source_text.DECLARATION_KEYWORDS else fallback_kind
    return kind, statement
