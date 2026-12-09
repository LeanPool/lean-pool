"""Exercise independent project cards, historical reads, and rejected corruption."""

import json
import subprocess
from pathlib import Path

import pytest
import yaml

from lean_pool import registry
from lean_pool.registry import combine, load_document, read_revision


def test_directory_and_legacy_have_identical_cards(tmp_path: Path) -> None:
    """Migration changes storage only, preserving unknown and nested metadata."""
    path = tmp_path / "projects.yml"
    cards = [{"slug": "b", "source": {"url": "https://example.org"}}, {"slug": "a"}]
    path.write_text(yaml.safe_dump({"projects": cards}))
    before = load_document(path)
    path.unlink()
    directory = tmp_path / "projects"
    directory.mkdir()
    for card in cards:
        (directory / f"{card['slug']}.yaml").write_text(yaml.safe_dump(card))
    assert load_document(path) == {
        "projects": sorted(before["projects"], key=lambda c: c["slug"])
    }
    assert load_document(directory) == load_document(path)


def test_explicit_historical_file_ignores_sibling_cards(tmp_path: Path) -> None:
    """Selecting a different registry must not silently select canonical cards."""
    directory = tmp_path / "projects"
    directory.mkdir()
    (directory / "other.yaml").write_text("slug: other\n")
    path = tmp_path / "alternate.yml"
    path.write_text("projects:\n  - slug: selected\n")
    assert load_document(path) == {"projects": [{"slug": "selected"}]}
    with pytest.raises(FileNotFoundError):
        load_document(tmp_path / "missing.yml")


def test_explicit_custom_directory_ignores_unrelated_legacy_file(
    tmp_path: Path,
) -> None:
    """Only the canonical cards and legacy file constitute a mixed layout."""
    directory = tmp_path / "archived-cards"
    directory.mkdir()
    (directory / "selected.yaml").write_text("slug: selected\n")
    (tmp_path / "projects.yml").write_text("projects:\n  - slug: other\n")
    assert load_document(directory) == {"projects": [{"slug": "selected"}]}


@pytest.mark.parametrize(
    "cards",
    [
        {},
        {"a.yaml": "[]"},
        {"a.yaml": "slug: b"},
        {"a.yaml": "slug: a\nslug: a\n"},
        {"a.yml": "slug: a"},
        {"../a.yaml": "slug: a"},
    ],
)
def test_invalid_cards_fail_closed(cards: dict[str, str]) -> None:
    """Empty registries and malformed identities cannot silently hide projects."""
    with pytest.raises(ValueError):
        combine(cards)


def test_mixed_layout_and_nested_directory_rejected(tmp_path: Path) -> None:
    """Ambiguous migrations and ignored nested cards must fail validation."""
    directory = tmp_path / "projects"
    directory.mkdir()
    (directory / "a.yaml").write_text("slug: a\n")
    legacy = tmp_path / "projects.yml"
    legacy.write_text("projects: []")
    with pytest.raises(ValueError, match="both"):
        load_document(directory)
    legacy.unlink()
    (directory / "nested").mkdir()
    with pytest.raises(ValueError, match="ordinary"):
        load_document(directory)


def test_git_reads_each_layout_without_checkout(tmp_path: Path) -> None:
    """Old PR comparisons retain their original cards after the local migration."""

    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=tmp_path, text=True).strip()

    git("init")
    git("config", "user.email", "test@example.org")
    git("config", "user.name", "Test")
    pool = tmp_path / "LeanPool"
    pool.mkdir()
    legacy = pool / "projects.yml"
    legacy.write_text("projects:\n  - slug: a\n")
    git("add", ".")
    git("commit", "-m", "old registry")
    before = git("rev-parse", "HEAD")
    legacy.unlink()
    (pool / "projects").mkdir()
    (pool / "projects/a.yaml").write_text("slug: a\n")
    git("add", ".")
    git("commit", "-m", "new registry")
    assert read_revision(tmp_path, before) == read_revision(tmp_path, "HEAD")


def test_registry_symlinks_rejected_locally_and_in_git(tmp_path: Path) -> None:
    """Card contents cannot come from outside the tracked project registry."""
    directory = tmp_path / "LeanPool/projects"
    directory.mkdir(parents=True)
    target = tmp_path / "outside.yaml"
    target.write_text("slug: a\n")
    (directory / "a.yaml").symlink_to(target)
    with pytest.raises(ValueError, match="ordinary"):
        load_document(directory)
    for arguments in [
        ["init"],
        ["config", "user.email", "test@example.org"],
        ["config", "user.name", "Test"],
        ["add", "."],
        ["commit", "-m", "invalid registry"],
    ]:
        subprocess.run(
            ["git", *arguments], cwd=tmp_path, check=True, capture_output=True
        )
    with pytest.raises(ValueError, match="file type"):
        read_revision(tmp_path, "HEAD")
    (directory / "a.yaml").unlink()
    directory.rmdir()
    directory.symlink_to(tmp_path, target_is_directory=True)
    with pytest.raises(ValueError, match="symbolic link"):
        load_document(directory)


def _object_id(position: int) -> str:
    """A well-formed Git object id that names one card."""
    return f"{position:040x}"


class _FakeGitHub:
    """Answer the index and text queries from one set of cards."""

    def __init__(self, cards: dict[str, str], failures: int = 0) -> None:
        self.cards = cards
        self.identifiers = {
            name: _object_id(position) for position, name in enumerate(sorted(cards))
        }
        self.failures = failures
        self.calls: list[list[str]] = []

    def __call__(self, arguments: list[str], **kwargs: object) -> str:
        self.calls.append(arguments)
        assert kwargs["timeout"] == 60
        if self.failures:
            self.failures -= 1
            raise subprocess.CalledProcessError(1, arguments, stderr="gh: HTTP 502")
        query = next(a for a in arguments if a.startswith("query="))
        if "entries" in query:
            entries = [
                {"name": name, "type": "blob", "mode": 0o100644, "oid": identifier}
                for name, identifier in self.identifiers.items()
            ]
            return json.dumps(
                {"data": {"repository": {"object": {"entries": entries}}}}
            )
        texts = {
            identifier: self.cards[name]
            for name, identifier in self.identifiers.items()
        }
        answer = {}
        for line in query.splitlines():
            if "object(oid:" in line:
                alias = line.split(":")[0].strip()
                identifier = line.split('"')[1]
                answer[alias] = {
                    "text": texts[identifier],
                    "isTruncated": False,
                    "isBinary": False,
                }
        return json.dumps({"data": {"repository": answer}})


def test_remote_cards_are_read_in_a_bounded_number_of_requests(monkeypatch) -> None:
    """Hundreds of cards cost one listing and one request per hundred texts."""
    github = _FakeGitHub({f"p{i}.yaml": f"slug: p{i}\n" for i in range(250)})
    monkeypatch.setattr(registry.subprocess, "check_output", github)
    document = yaml.safe_load(
        registry.remote_text("owner/repo", "head", lambda *a: None)
    )
    assert [card["slug"] for card in document["projects"]] == sorted(
        f"p{i}" for i in range(250)
    )
    assert len(github.calls) == 1 + 3
    assert "expression=head:LeanPool/projects" in github.calls[0]
    # No single answer carries more than a fixed number of card texts.
    assert max(" ".join(call).count("object(oid:") for call in github.calls) == (
        registry.CARDS_PER_REQUEST
    )


def test_identical_cards_are_read_once(monkeypatch) -> None:
    """Two names for one object need one text; neither name is lost."""
    # One object id names one content, so both names carry the same text.
    github = _FakeGitHub({"a.yaml": "tags: []\n", "b.yaml": "tags: []\n"})
    github.identifiers["b.yaml"] = github.identifiers["a.yaml"]
    monkeypatch.setattr(registry.subprocess, "check_output", github)
    assert registry.remote_cards("owner/repo", "head") == {
        "a.yaml": "tags: []\n",
        "b.yaml": "tags: []\n",
    }
    assert " ".join(github.calls[1]).count("object(oid:") == 1


def test_legacy_registry_needs_no_card_requests(monkeypatch) -> None:
    """A revision that still has the single file is read from it alone."""

    def fail(*args: object, **kwargs: object) -> str:
        raise AssertionError("no card request is needed")

    monkeypatch.setattr(registry.subprocess, "check_output", fail)
    assert registry.remote_text("o/r", "old", lambda *a: "projects: []\n") == (
        "projects: []\n"
    )


def test_failed_request_is_asked_again(monkeypatch) -> None:
    """GitHub's occasional 502 must not fail an advisory or empty a prior-art search."""
    github = _FakeGitHub({"a.yaml": "slug: a\n"}, failures=2)
    pauses: list[float] = []
    monkeypatch.setattr(registry.subprocess, "check_output", github)
    monkeypatch.setattr(registry.time, "sleep", pauses.append)
    assert registry.remote_cards("owner/repo", "head") == {"a.yaml": "slug: a\n"}
    assert len(github.calls) == 2 + 2
    assert len(pauses) == 2


def test_answer_that_is_never_json_is_githubs_failure(monkeypatch) -> None:
    """An unreadable answer must not look like an invalid card of the pull request."""
    calls: list[list[str]] = []

    def empty(arguments: list[str], **kwargs: object) -> str:
        calls.append(arguments)
        return ""

    monkeypatch.setattr(registry.subprocess, "check_output", empty)
    monkeypatch.setattr(registry.time, "sleep", lambda seconds: None)
    with pytest.raises(registry.RemoteRegistryError, match="unreadable"):
        registry.remote_cards("owner/repo", "head")
    assert len(calls) == registry.REQUEST_ATTEMPTS


def test_unhashable_field_name_is_a_card_error(tmp_path: Path) -> None:
    """A card whose field name is a list is invalid YAML for a card, not a crash."""
    directory = tmp_path / "projects"
    directory.mkdir()
    (directory / "a.yaml").write_text("slug: a\n[metadata]: present\n")
    with pytest.raises(yaml.YAMLError, match="unhashable key"):
        load_document(directory)
    with pytest.raises(yaml.YAMLError, match="unhashable key"):
        combine({"a.yaml": "slug: a\n? [metadata]\n: present\n"})


def test_request_that_keeps_failing_is_reported(monkeypatch) -> None:
    """The retries are bounded and the last failure reaches the caller."""
    github = _FakeGitHub({"a.yaml": "slug: a\n"}, failures=99)
    monkeypatch.setattr(registry.subprocess, "check_output", github)
    monkeypatch.setattr(registry.time, "sleep", lambda seconds: None)
    with pytest.raises(subprocess.CalledProcessError):
        registry.remote_cards("owner/repo", "head")
    assert len(github.calls) == registry.REQUEST_ATTEMPTS


@pytest.mark.parametrize(
    "change",
    [
        {"mode": 0o120000},
        {"type": "tree"},
        {"name": "nested/a.yaml"},
    ],
)
def test_entries_that_are_not_cards_are_rejected(change) -> None:
    """A link, a directory or another file never counts as a card."""
    entry = {"name": "a.yaml", "type": "blob", "mode": 0o100644, "oid": _object_id(1)}
    entry.update(change)
    with pytest.raises(ValueError, match="remote project card") as raised:
        registry._card_index({"data": {"repository": {"object": {"entries": [entry]}}}})
    # The pull request's own content is at fault, not GitHub's answer.
    assert not isinstance(raised.value, registry.RemoteRegistryError)


def test_repeated_card_name_is_rejected() -> None:
    """A listing that names a card twice is not a registry."""
    entry = {"name": "a.yaml", "type": "blob", "mode": 0o100644, "oid": _object_id(1)}
    with pytest.raises(ValueError, match="remote project card"):
        registry._card_index(
            {"data": {"repository": {"object": {"entries": [entry, dict(entry)]}}}}
        )


@pytest.mark.parametrize("identifier", [None, "", "main", "g" * 40, _object_id(1)[:39]])
def test_listing_without_an_object_id_is_rejected(identifier) -> None:
    """Text is requested by object id only, so nothing else may be put in a query."""
    entry = {"name": "a.yaml", "type": "blob", "mode": 0o100644, "oid": identifier}
    with pytest.raises(registry.RemoteRegistryError):
        registry._card_index({"data": {"repository": {"object": {"entries": [entry]}}}})
    with pytest.raises(registry.RemoteRegistryError):
        registry._text_query([str(identifier)])


_NAMES = {_object_id(1): "a.yaml"}


@pytest.mark.parametrize(
    "blob",
    [
        {"text": "slug: a", "isTruncated": True, "isBinary": False},
        {"text": None, "isTruncated": False, "isBinary": True},
    ],
)
def test_binary_or_truncated_card_is_a_card_error_naming_the_file(blob) -> None:
    """What GitHub says about the card itself is the card's fault, by its name."""
    with pytest.raises(ValueError, match="remote project card: a.yaml") as raised:
        registry._card_texts(
            {"data": {"repository": {"card0": blob}}}, [_object_id(1)], _NAMES
        )
    assert not isinstance(raised.value, registry.RemoteRegistryError)


@pytest.mark.parametrize(
    "answer",
    [
        {},
        {"card0": None},
        {"card0": []},
        {"card0": {"isTruncated": False, "isBinary": False}},
        {"card0": {"text": None, "isTruncated": False, "isBinary": False}},
        {"card0": {"text": "slug: a"}},
        {"card0": {"text": "slug: a", "isTruncated": None, "isBinary": None}},
    ],
)
def test_missing_card_text_is_githubs_failure(answer) -> None:
    """An answer without a requested object or its text is not a shorter registry."""
    with pytest.raises(registry.RemoteRegistryError, match="a.yaml"):
        registry._card_texts({"data": {"repository": answer}}, [_object_id(1)], _NAMES)


@pytest.mark.parametrize(
    "response",
    [
        None,
        [],
        "not found",
        {"data": []},
        {"data": {"repository": []}},
        {"data": {"repository": {"object": []}}},
        {"data": {"repository": {"object": {"entries": {}}}}},
        {"data": {"repository": {"object": {"entries": ["a.yaml"]}}}},
        {"data": {"repository": {"object": {"entries": [{"name": 7}]}}}},
        {"data": {"repository": {"object": {"entries": [{"name": "a.yaml"}]}}}},
    ],
)
def test_malformed_answer_is_githubs_failure(response) -> None:
    """Any shape but the one asked for is reported, never an unhandled error."""
    with pytest.raises(registry.RemoteRegistryError):
        registry._card_index(response)
    with pytest.raises(registry.RemoteRegistryError):
        registry._card_texts(response, [_object_id(1)], _NAMES)


def test_incomplete_answer_is_asked_again(monkeypatch) -> None:
    """A text missing from one answer and present in the next is not a failure."""
    github = _FakeGitHub({"a.yaml": "slug: a\n", "b.yaml": "slug: b\n"})
    incomplete = [True]

    def output(arguments: list[str], **kwargs: object) -> str:
        answer = json.loads(github(arguments, **kwargs))
        if "card0" in answer["data"]["repository"] and incomplete:
            incomplete.clear()
            answer["data"]["repository"]["card1"] = None
        return json.dumps(answer)

    pauses: list[float] = []
    monkeypatch.setattr(registry.subprocess, "check_output", output)
    monkeypatch.setattr(registry.time, "sleep", pauses.append)
    assert registry.remote_cards("owner/repo", "head") == {
        "a.yaml": "slug: a\n",
        "b.yaml": "slug: b\n",
    }
    assert len(github.calls) == 1 + 2
    assert len(pauses) == 1


def test_answer_that_stays_incomplete_is_githubs_failure(monkeypatch) -> None:
    """The retries are bounded for an incomplete answer as for a failed request."""
    github = _FakeGitHub({"a.yaml": "slug: a\n"})

    def output(arguments: list[str], **kwargs: object) -> str:
        answer = json.loads(github(arguments, **kwargs))
        if "card0" in answer["data"]["repository"]:
            answer["data"]["repository"]["card0"] = None
        return json.dumps(answer)

    monkeypatch.setattr(registry.subprocess, "check_output", output)
    monkeypatch.setattr(registry.time, "sleep", lambda seconds: None)
    with pytest.raises(registry.RemoteRegistryError, match="a.yaml"):
        registry.remote_cards("owner/repo", "head")
    assert len(github.calls) == 1 + registry.REQUEST_ATTEMPTS


def test_invalid_card_is_not_asked_again(monkeypatch) -> None:
    """Asking again cannot change what a card contains."""
    github = _FakeGitHub({"a.yaml": "slug: a\n"})

    def output(arguments: list[str], **kwargs: object) -> str:
        answer = json.loads(github(arguments, **kwargs))
        if "card0" in answer["data"]["repository"]:
            answer["data"]["repository"]["card0"]["isBinary"] = True
        return json.dumps(answer)

    def no_pause(seconds: float) -> None:
        raise AssertionError("an invalid card must not be retried")

    monkeypatch.setattr(registry.subprocess, "check_output", output)
    monkeypatch.setattr(registry.time, "sleep", no_pause)
    with pytest.raises(ValueError, match="remote project card: a.yaml"):
        registry.remote_cards("owner/repo", "head")
    assert len(github.calls) == 2


def test_failed_remote_response_is_rejected() -> None:
    """GraphQL failures cannot turn prior-art lookup into an empty project list."""
    failed = {"data": None, "errors": [{"message": "unavailable"}]}
    with pytest.raises(registry.RemoteRegistryError, match="unavailable"):
        registry._card_index(failed)
    with pytest.raises(registry.RemoteRegistryError, match="unavailable"):
        registry._card_texts(failed, [_object_id(1)], _NAMES)
    partial = {
        "data": {"repository": {"object": {"entries": []}}},
        "errors": [{"message": "timeout"}],
    }
    with pytest.raises(registry.RemoteRegistryError, match="unavailable"):
        registry._card_index(partial)
