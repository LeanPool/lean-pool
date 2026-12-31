"""The fast source reader agrees with the reader that it stands in for."""

from __future__ import annotations

import itertools
import random

import pytest

from lean_pool.exposition import source_text
from lean_pool.exposition.source_reader import read_source, statement_slice
from lean_pool.exposition.source_text import SourceFile

# Everything that opens, closes or escapes, and one ordinary character.
SYNTAX = '-/"\\\na'


def test_reader_agrees_on_every_short_text() -> None:
    """No order of up to six syntax characters is read differently."""
    for length in range(7):
        for characters in itertools.product(SYNTAX, repeat=length):
            text = "".join(characters)
            assert read_source(text) == SourceFile.from_text(text), repr(text)


def test_reader_agrees_on_long_random_texts() -> None:
    """Nested comments and strings with escapes are read alike."""
    generator = random.Random(1)
    tokens = [*SYNTAX, "/-", "-/", "--", '"', "∀", "\r\n", "\u2028", " "]
    for _ in range(3000):
        text = "".join(generator.choices(tokens, k=60))
        assert read_source(text) == SourceFile.from_text(text), repr(text)


@pytest.mark.parametrize("opening", ["/-", '"', "--"])
def test_reader_handles_long_unfinished_text(opening: str) -> None:
    """A comment or string that never ends is read in one pass."""
    text = opening + 'a\\"' * 100_000
    assert read_source(text) == SourceFile.from_text(text)


PREFIXES = ["", "@[simp] ", "private ", "open A in\n", "-- c\n", "x "]
KEYWORDS = ["theorem", "def", "class", "class inductive", "inductive", "other"]
# Everything that can end a statement, or keep the next token from ending it.
ENDINGS = [":=", "=>", "\n|", " |", "where", " where ", " let ", "\nhave\t", "x.let "]
ENDINGS += [*"([{⟨⦃)]}⟩⦄", ":", "=", "x", "'", " ", "\n", "∀", "-- c\n"]


def test_statements_agree_on_random_declarations() -> None:
    """Binders, arms, brackets and bodies end the statement at the same place."""
    generator = random.Random(2)
    for _ in range(40_000):
        keyword = generator.choice(PREFIXES) + generator.choice(KEYWORDS)
        endings = generator.choices(ENDINGS, k=generator.randint(0, 12))
        text = f"{keyword} name{''.join(endings)}"
        source = SourceFile.from_text(text)
        start = generator.choice([0, 0, 0, generator.randint(0, len(text))])
        end = generator.choice([len(text), generator.randint(start, len(text))])
        whole = [*source.position(start), *source.position(end)]
        name = [*source.position(text.index("name"))]
        expected = source_text.statement_slice(source, whole, name, "theorem")
        found = statement_slice(source, whole, name, "theorem")
        assert found == expected[:2], repr(text)
