"""The fast source reader agrees with the reader that it stands in for."""

from __future__ import annotations

import itertools
import random

import pytest

from lean_pool.exposition.source_reader import read_source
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
