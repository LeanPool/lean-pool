"""Check how project cards seed mathematical and formalization citations."""

import pytest

from lean_pool.formalization import (
    _formalization_url,
    _related_formalizations,
    _sources,
)


@pytest.mark.parametrize(
    "location",
    [
        "https://github.com/Example/repo/blob/0123456/paper/main.pdf",
        "https://raw.githubusercontent.com/example/repo/0123456/main.TeX?raw=1",
    ],
)
def test_manuscript_in_repository_is_a_mathematical_source(location: str) -> None:
    """Honor manuscript file types on repository URLs."""
    card = {
        "title": "Example",
        "source": {"github_repo": "example/repo", "url": location},
    }
    upstream = _formalization_url(card)

    assert upstream == "https://github.com/example/repo"
    assert _sources(card, upstream)[0] == {
        "title": "Example",
        "id": location,
        "relationship": "formalizes",
        "note": "The manuscript is hosted in the upstream repository.",
    }


def test_explicit_problem_citation_preserves_pinned_lean_file() -> None:
    """Keep a mathematical problem citation and the imported Lean permalink."""
    location = "https://github.com/example/repo/blob/0123456/Proof.lean"
    problem = "https://example.org/problem/111"
    source = {
        "github_repo": "example/repo",
        "url": location,
        "problem_url": problem,
        "authors": ["Lean Proof Author"],
    }
    card = {"title": "Example theorem", "source": source}
    upstream = _formalization_url(card)

    assert _related_formalizations(source, upstream)[0]["id"] == location
    assert _sources(card, upstream) == [
        {
            "title": "Problem addressed by Example theorem",
            "id": problem,
            "relationship": "formalizes",
        }
    ]

    source["proof_url"] = proof = "https://example.org/proof/111"
    sources = _sources(card, upstream)
    assert [value["id"] for value in sources] == [proof, problem]
    assert sources[0]["authors"] == ["Lean Proof Author"]
    assert "authors" not in sources[1]


def test_mathematical_citation_and_separately_credited_developments() -> None:
    """Retain bibliographic citations and preserve uncertainty about earlier work."""
    source = {
        "github_repo": "example/repo",
        "url": "https://github.com/example/repo/tree/0123456",
        "mathematical_source": "A. Author, Example, doi:10.1000/example.",
        "upstream_url": "https://github.com/upstream/repo/tree/1234567/lean",
        "upstream_commit": "1234567",
        "earlier_formalization_url": "https://github.com/earlier/repo/pull/1",
        "earlier_formalization_note": "A. Author’s version. Independence unknown.",
        "shorter_earlier_formalization_url": "https://github.com/earlier/repo/pull/2",
        "shorter_earlier_formalization_note": "Shorter version by B. Author.",
    }
    card = {"title": "Example", "source": source}
    upstream = _formalization_url(card)
    [citation] = _sources(card, upstream)
    related = _related_formalizations(source, upstream)
    imported, prior_upstream, earlier, shorter = related

    assert citation["id"] == "https://doi.org/10.1000/example"
    assert citation["note"] == source["mathematical_source"]
    assert imported["id"] == source["url"]
    assert prior_upstream["id"] == source["upstream_url"]
    assert earlier["id"] == source["earlier_formalization_url"]
    assert earlier["relationship"] == "other"
    assert earlier["note"] == source["earlier_formalization_note"]
    assert shorter["id"] == source["shorter_earlier_formalization_url"]
    assert shorter["note"] == source["shorter_earlier_formalization_note"]


def test_structured_prior_formalization_retains_authors_and_revision() -> None:
    """Preserve structured attribution in the related formalization note."""
    source = {
        "github_repo": "example/repo",
        "prior_formalization": {
            "url": "https://github.com/earlier/repo",
            "authors": ["A. Author", "B. Author"],
            "commit": "1234567",
            "note": "Earlier development of the ring construction.",
        },
    }
    _, prior = _related_formalizations(source, "https://github.com/example/repo")
    assert prior == {
        "id": "https://github.com/earlier/repo",
        "relationship": "other",
        "note": (
            "Credits: A. Author, B. Author. Prior revision: 1234567. "
            "Earlier development of the ring construction."
        ),
    }


def test_textual_prior_formalization_retains_link_and_credit() -> None:
    """Use an explicit single link without dropping the attribution prose."""
    location = "https://example.org/prior-proof/"
    note = f"The earlier proof by A. Author ({location}) has priority."
    source = {"github_repo": "example/repo", "prior_formalization": note}

    _, prior = _related_formalizations(source, "https://github.com/example/repo")

    assert prior == {"id": location, "relationship": "other", "note": note}


def test_unlinked_earlier_credits_remain_in_import_note() -> None:
    """Attach prose to the imported development when a citation ID is unavailable."""
    source = {
        "github_repo": "example/repo",
        "commit": "1234567",
        "earlier_formalization_note": "A. Author proved the key lemma earlier.",
        "prior_formalization": "B. Author formalized the preceding special case.",
    }

    [imported] = _related_formalizations(source, "https://github.com/example/repo")

    assert imported["note"] == (
        "Source revision recorded on import: 1234567. "
        "A. Author proved the key lemma earlier. "
        "B. Author formalized the preceding special case."
    )
