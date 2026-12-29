"""Tests for LLM review comment rendering and oversized-diff truncation."""

from __future__ import annotations

import json
import types

# The stub registered by tests/conftest.py; its exception classes carry
# the status_code attributes the review module's error handling inspects.
import openai
import pytest


@pytest.fixture(autouse=True)
def explicit_api_backend(monkeypatch):
    """Keep legacy API tests explicit; Azure routing has its own test module."""
    monkeypatch.setenv("REVIEW_BACKEND", "openai")


def _file_patch(path: str, body_lines: list[str]) -> str:
    """Build one added-file chunk of a unified diff."""
    return "\n".join(
        [
            f"diff --git a/{path} b/{path}",
            "--- /dev/null",
            f"+++ b/{path}",
            f"@@ -0,0 +1,{len(body_lines)} @@",
            *[f"+{line}" for line in body_lines],
        ]
    )


def test_render_comment_includes_marker_and_reviewed_head() -> None:
    """The review comment is sticky and identifies the reviewed commit."""
    from lean_pool.review import LLM_REVIEW_MARKER, render_comment

    body = render_comment(
        {
            "summary": "A concise assessment.",
            "assessment": {
                "fit": "good_fit",
                "level": "graduate",
                "branch": "analysis",
                "mode": "theory_building",
                "proves_the_claim": "proves_it",
                "code_quality": 4,
                "significance_one_sentence": "A named theorem is formalized.",
            },
            "verdict": "approve",
            "findings": [],
        },
        model="gpt-5.5",
        usage=None,
        tier="flex",
        reviewed_head_sha="abc123",
    )

    assert body.startswith(LLM_REVIEW_MARKER)
    assert "**Reviewed head:** `abc123`" in body
    assert "**Verdict:**" in body
    # A new-project review links the project rules, not the refactor rules.
    assert "REVIEW_RULES.md" in body
    assert "REFACTOR_REVIEW_RULES.md" not in body
    # An untruncated review must not carry the partial-review banner.
    assert "Partial review" not in body


def test_classify_pr_pure_golf_is_refactor() -> None:
    """Modifying only existing project files is a refactor."""
    from lean_pool.review import classify_pr

    files = [
        ("LeanPool/Foo/A.lean", "modified"),
        ("LeanPool/Bar/B.lean", "modified"),
        ("LeanPool.lean", "modified"),
    ]
    assert classify_pr(files) == "refactor"


def test_classify_pr_new_project_is_project() -> None:
    """A project that appears only through added files is a new project."""
    from lean_pool.review import classify_pr

    files = [
        ("LeanPool/NewProj/A.lean", "added"),
        ("LeanPool/NewProj/B.lean", "added"),
        ("LeanPool/projects.yml", "modified"),
        ("LeanPool.lean", "modified"),
    ]
    assert classify_pr(files) == "project"


def test_classify_pr_module_split_is_refactor() -> None:
    """Adding a file to a project that is also modified stays a refactor."""
    from lean_pool.review import classify_pr

    files = [
        ("LeanPool/Foo/A.lean", "modified"),
        ("LeanPool/Foo/ASplit.lean", "added"),
    ]
    assert classify_pr(files) == "refactor"


def test_classify_pr_tooling_lean_is_not_a_project() -> None:
    """A `.lean` file outside the content trees is infra, not a project.

    `scripts/exposition/Extract.lean` clears the workflow's "touches
    Lean?" filter, so PRs #279, #282, and #283 reached the project rules
    and were graded for mathematical fit — inconsistently, since the
    first two came back `not_a_fit` and the third `good_fit`/`approve`.
    All three merged.
    """
    from lean_pool.review import classify_pr

    files = [
        ("scripts/exposition/Extract.lean", "modified"),
        ("python/lean_pool/exposition/generate.py", "modified"),
    ]
    assert classify_pr(files) == "infra"


def test_classify_pr_without_any_lean_is_infra() -> None:
    """A diff with no Lean at all has no contribution to judge."""
    from lean_pool.review import classify_pr

    assert classify_pr([("README.md", "modified")]) == "infra"


def test_classify_pr_project_root_module_still_counts_as_content() -> None:
    """A project's own root module is content even at depth two."""
    from lean_pool.review import classify_pr, touches_reviewable_content

    assert touches_reviewable_content([("LeanPool/Foo/A.lean", "added")])
    # The generated root index alone is not somebody's contribution.
    assert not touches_reviewable_content([("LeanPool.lean", "modified")])
    assert classify_pr([("LeanPool/NewProj/A.lean", "added")]) == "project"


def test_render_comment_refactor_mode() -> None:
    """A refactor review shows the tech-debt table and refactor rules link."""
    from lean_pool.review import LLM_REVIEW_MARKER, render_comment

    body = render_comment(
        {
            "summary": "Collapses many proofs into a single simp_all.",
            "assessment": {
                "scope": "proof golf",
                "introduces_tech_debt": True,
                "maintainability": "regressed",
                "brittleness": "more_brittle",
                "risk": "medium",
                "assessment_one_sentence": "Shorter, but more fragile.",
            },
            "verdict": "request_changes",
            "findings": [],
        },
        model="gpt-5.5",
        usage=None,
        tier="flex",
        reviewed_head_sha="deadbeef",
        kind="refactor",
    )

    assert body.startswith(LLM_REVIEW_MARKER)
    assert "LLM review — refactor" in body
    assert "Brittleness" in body
    assert "Introduces tech debt" in body
    assert "REFACTOR_REVIEW_RULES.md" in body
    # Project-only assessment fields must not leak into a refactor review.
    assert "| Fit |" not in body
    assert "| Level |" not in body


def test_request_review_reraises_unrelated_bad_request(monkeypatch) -> None:
    """A 400 that is not a token overflow still fails the review loudly."""
    import pytest

    from lean_pool import review

    class _FakeCompletions:
        """Always rejects the request with a non-overflow 400."""

        def create(self, **kwargs):
            """Raise a schema-style 400 regardless of input."""
            raise openai.BadRequestError("Invalid value for response_format.")

    class _FakeClient:
        """Stub OpenAI client exposing chat.completions.create."""

        def __init__(self) -> None:
            """Wire up the fake chat.completions endpoint."""
            self.chat = types.SimpleNamespace(completions=_FakeCompletions())

    monkeypatch.setattr(review, "OpenAI", lambda timeout: _FakeClient())

    with pytest.raises(openai.BadRequestError):
        review.request_review(
            model="gpt-5.5",
            rules="rules",
            diff="diff --git a/x b/x\n",
            system_prompt="s",
        )


def test_request_review_sends_effort_and_reports_resolved_model(monkeypatch) -> None:
    """The effort knob reaches the API; the serving snapshot is reported."""
    from lean_pool import review

    seen: list[dict] = []

    class _FakeCompletions:
        """Answers like the OpenAI client, resolving the model alias."""

        def create(self, **kwargs):
            """Record kwargs and answer with a dated snapshot name."""
            seen.append(kwargs)
            message = types.SimpleNamespace(content='{"summary": "ok"}')
            return types.SimpleNamespace(
                choices=[types.SimpleNamespace(message=message)],
                usage=None,
                model="gpt-5.6-sol-2026-06-17",
            )

    class _FakeClient:
        """Stub OpenAI client exposing chat.completions.create."""

        def __init__(self) -> None:
            """Wire up the fake chat.completions endpoint."""
            self.chat = types.SimpleNamespace(completions=_FakeCompletions())

    monkeypatch.setattr(review, "OpenAI", lambda timeout: _FakeClient())

    result = review.request_review(
        model="gpt-5.6",
        rules="rules",
        diff="diff --git a/x b/x\n",
        system_prompt="s",
        effort="xhigh",
    )

    assert seen[0]["reasoning_effort"] == "xhigh"
    assert result.model == "gpt-5.6-sol-2026-06-17"
    assert result.effort == "xhigh"


def test_request_review_drops_rejected_effort(monkeypatch) -> None:
    """An unsupported effort value retries at the model's default effort."""
    from lean_pool import review

    seen: list[dict] = []

    class _FakeCompletions:
        """Rejects the effort parameter once, then answers."""

        def create(self, **kwargs):
            """Refuse reasoning_effort; accept the parameterless retry."""
            seen.append(kwargs)
            if "reasoning_effort" in kwargs:
                raise openai.BadRequestError(
                    "Unsupported value: 'xhigh' is not one of the supported "
                    "values for parameter 'reasoning_effort'."
                )
            message = types.SimpleNamespace(content='{"summary": "ok"}')
            return types.SimpleNamespace(
                choices=[types.SimpleNamespace(message=message)], usage=None
            )

    class _FakeClient:
        """Stub OpenAI client exposing chat.completions.create."""

        def __init__(self) -> None:
            """Wire up the fake chat.completions endpoint."""
            self.chat = types.SimpleNamespace(completions=_FakeCompletions())

    monkeypatch.setattr(review, "OpenAI", lambda timeout: _FakeClient())

    result = review.request_review(
        model="gpt-5.6",
        rules="rules",
        diff="diff --git a/x b/x\n",
        system_prompt="s",
        effort="xhigh",
    )

    assert len(seen) == 2
    assert "reasoning_effort" not in seen[1]
    assert result.payload == {"summary": "ok"}
    assert result.effort is None


class _ScriptedClient:
    """Stub OpenAI client that records requests and replays scripted outcomes."""

    def __init__(self, outcomes: list) -> None:
        """Queue one outcome per request: an exception to raise or ``None``."""
        self.requests: list[dict] = []
        self._outcomes = list(outcomes)
        self.chat = types.SimpleNamespace(
            completions=types.SimpleNamespace(create=self._create)
        )

    def _create(self, **kwargs):
        """Record the request, then raise or answer as scripted."""
        self.requests.append(kwargs)
        outcome = self._outcomes.pop(0)
        if outcome is not None:
            raise outcome
        message = types.SimpleNamespace(content='{"summary": "ok"}')
        usage = types.SimpleNamespace(prompt_tokens=1_000_000, completion_tokens=0)
        return types.SimpleNamespace(
            choices=[types.SimpleNamespace(message=message)],
            usage=usage,
            model=kwargs["model"],
        )


def _review_through(client: _ScriptedClient, monkeypatch, model: str):
    """Run one explicit-API review of a tiny diff through ``client``."""
    from lean_pool import review

    monkeypatch.setattr(review, "OpenAI", lambda timeout: client)
    return review.request_review(
        model=model,
        rules="rules",
        diff="diff --git a/x b/x\n",
        system_prompt="s",
        effort="xhigh",
    )


def test_default_model_is_the_model_the_restricted_worker_serves() -> None:
    """The client default and the worker pin cannot drift within a revision."""
    from lean_pool import codex_review, review

    assert review.DEFAULT_MODEL == codex_review.MODEL
    assert review.priced_tiers(review.DEFAULT_MODEL) == {"standard"}


def test_standard_only_model_is_requested_and_priced_at_standard(monkeypatch) -> None:
    """A model without a Flex rate never goes out on an unpriced tier."""
    from lean_pool import review

    client = _ScriptedClient([None])
    result = _review_through(client, monkeypatch, review.DEFAULT_MODEL)

    assert [request["service_tier"] for request in client.requests] == ["default"]
    assert result.tier == "standard"
    footer = review.render_usage(result.usage, result.model, result.tier, result.effort)
    assert "**Cost:** $16.0000" in footer
    assert "no pricing recorded" not in footer


@pytest.mark.parametrize(
    "error",
    [
        openai.BadRequestError("Invalid service_tier."),
        openai.RateLimitError("Rate limit reached."),
        openai.APIStatusError("Internal server error."),
    ],
    ids=["400", "429", "500"],
)
def test_standard_only_model_never_retries_on_another_tier(monkeypatch, error) -> None:
    """With one priced tier there is nothing to fall back to: errors surface."""
    from lean_pool import review

    client = _ScriptedClient([error])
    with pytest.raises(type(error)):
        _review_through(client, monkeypatch, review.DEFAULT_MODEL)

    assert [request["service_tier"] for request in client.requests] == ["default"]


def test_standard_only_model_keeps_its_tier_when_effort_is_rejected(
    monkeypatch,
) -> None:
    """Dropping a rejected effort value does not change the requested tier."""
    from lean_pool import review

    rejection = openai.BadRequestError(
        "Unsupported value for parameter 'reasoning_effort'."
    )
    client = _ScriptedClient([rejection, None])
    result = _review_through(client, monkeypatch, review.DEFAULT_MODEL)

    assert [request["service_tier"] for request in client.requests] == [
        "default",
        "default",
    ]
    assert "reasoning_effort" not in client.requests[1]
    assert result.tier == "standard"
    assert result.effort is None


@pytest.mark.parametrize(
    "error",
    [
        openai.RateLimitError("Flex capacity exhausted."),
        openai.APIStatusError("Internal server error."),
    ],
    ids=["429", "500"],
)
def test_flex_priced_model_starts_on_flex_and_falls_back(monkeypatch, error) -> None:
    """Models with a Flex rate keep the Flex-first route and its fallback."""
    first_try = _ScriptedClient([None])
    assert _review_through(first_try, monkeypatch, "gpt-5.6-sol").tier == "flex"
    assert [request["service_tier"] for request in first_try.requests] == ["flex"]

    fallback = _ScriptedClient([error, None])
    assert _review_through(fallback, monkeypatch, "gpt-5.6-sol").tier == "standard"
    assert [request["service_tier"] for request in fallback.requests] == [
        "flex",
        "auto",
    ]


def test_flex_priced_model_does_not_retry_a_bad_request(monkeypatch) -> None:
    """A 400 on Flex is a request defect, not missing capacity."""
    client = _ScriptedClient([openai.BadRequestError("Invalid value.")])
    with pytest.raises(openai.BadRequestError):
        _review_through(client, monkeypatch, "gpt-5.6-sol")

    assert [request["service_tier"] for request in client.requests] == ["flex"]


def test_pricing_rates_prefix_match_and_long_context() -> None:
    """Snapshot names price by family prefix; big inputs hit the long rate."""
    from lean_pool import review

    short = review.pricing_rates("gpt-5.6-sol-2026-06-17", "flex", 10_000)
    long = review.pricing_rates(
        "gpt-5.6-sol-2026-06-17", "flex", review.LONG_CONTEXT_INPUT_TOKENS
    )
    assert short is not None and long is not None
    assert long[0] > short[0] and long[1] > short[1]
    # The bare alias prices like the Sol model it routes to.
    assert review.pricing_rates("gpt-5.6", "standard", 10_000) == (
        review.pricing_rates("gpt-5.6-sol", "standard", 10_000)
    )
    assert review.pricing_rates("some-unknown-model", "flex", 10_000) is None
    assert review.pricing_rates("gpt-5.6-sol", "batch", 10_000) is None


def test_render_usage_shows_effort_and_long_context_rate() -> None:
    """The footer names the effort and flags long-context pricing."""
    from lean_pool import review

    usage = types.SimpleNamespace(prompt_tokens=400_000, completion_tokens=20_000)
    line = review.render_usage(usage, "gpt-5.6-sol-2026-06-17", "flex", "xhigh")

    assert "**Effort:** `xhigh`" in line
    # 400k in at $5/M plus 20k out at $22.50/M — the long-context rate.
    assert "**Cost:** $2.4500 (long-context rate)" in line

    small = types.SimpleNamespace(prompt_tokens=100_000, completion_tokens=10_000)
    short_line = review.render_usage(small, "gpt-5.6-sol", "flex")
    assert "long-context" not in short_line
    assert "**Effort:**" not in short_line
    # 100k in at $2.50/M plus 10k out at $15/M.
    assert "**Cost:** $0.4000" in short_line


def test_render_comment_notes_truncation() -> None:
    """A truncated review states the elision clearly, keeping the contract."""
    from lean_pool.review import LLM_REVIEW_MARKER, DiffTruncation, render_comment

    body = render_comment(
        {"summary": "Reviewed a reduced diff.", "verdict": "request_changes"},
        model="gpt-5.5",
        usage=None,
        tier="flex",
        reviewed_head_sha="abc123",
        truncation=DiffTruncation(
            total_files=317,
            elided_files=250,
            original_chars=3_112_190,
            final_chars=1_500_000,
        ),
    )

    # The sticky marker and head-SHA keying are untouched by the notice.
    assert body.startswith(LLM_REVIEW_MARKER)
    assert "**Reviewed head:** `abc123`" in body
    assert "Partial review" in body
    assert "250" in body and "317" in body
    assert "3,112,190" in body


def test_every_review_mode_asks_for_literal_unicode(monkeypatch) -> None:
    """The notation rule reaches the model whichever mode is reviewing.

    An earlier review came back with `over ^R09` where `over ℚ`
    belonged, so a Lean review that cannot render its own notation is a
    regression worth a test.
    """
    from lean_pool import review

    captured: list[dict] = []

    class _Message:
        content = '{"summary": "s", "verdict": "approve", "findings": []}'

    class _Choice:
        message = _Message()

    class _Response:
        choices = [_Choice()]
        usage = None

    class _Completions:
        def create(self, **kwargs):
            captured.append(kwargs)
            return _Response()

    class _Chat:
        completions = _Completions()

    class _Client:
        chat = _Chat()

        def __init__(self, **kwargs):
            pass

    monkeypatch.setattr(review, "OpenAI", _Client)

    for _rules_path, system_prompt in review.REVIEW_MODES.values():
        captured.clear()
        review.request_review(
            model="gpt-5.5",
            rules="rules",
            diff="diff --git a/A b/A",
            system_prompt=system_prompt,
        )
        sent = captured[0]["messages"][0]["content"]
        assert "copy the characters exactly" in sent
        assert "ℚ" in sent


def test_every_review_mode_holds_the_trust_boundary(monkeypatch) -> None:
    """Contributor text is evidence in every mode, never instruction.

    The diff and the PR description are written by the contributor, and
    the pool accepts AI-generated projects by design, so a review kind
    that skipped this rule would take orders from the thing it reviews.
    """
    from lean_pool import review

    captured: list[dict] = []

    class _Message:
        content = '{"summary": "s", "verdict": "approve", "findings": []}'

    class _Choice:
        message = _Message()

    class _Response:
        choices = [_Choice()]
        usage = None

    class _Completions:
        def create(self, **kwargs):
            captured.append(kwargs)
            return _Response()

    class _Chat:
        completions = _Completions()

    class _Client:
        chat = _Chat()

        def __init__(self, **kwargs):
            pass

    monkeypatch.setattr(review, "OpenAI", _Client)

    for _rules_path, system_prompt in review.REVIEW_MODES.values():
        captured.clear()
        review.request_review(
            model="gpt-5.5",
            rules="rules",
            diff="diff --git a/A b/A",
            system_prompt=system_prompt,
        )
        sent = captured[0]["messages"][0]["content"]
        assert "Trust boundary" in sent
        assert "prompt-injection" in sent


def test_pr_context_reaches_the_model_as_a_claim_to_verify() -> None:
    """The description is shown, and framed as something to check."""
    from lean_pool.review import PullRequestContext, build_user_content

    content = build_user_content(
        rules="RULES",
        diff="diff --git a/A b/A",
        truncation=None,
        context=PullRequestContext(
            title="Import the Widget formalization",
            body="Formalizes Theorem 3 of arXiv:2401.00001.",
        ),
    )

    assert "Import the Widget formalization" in content
    assert "arXiv:2401.00001" in content
    # The source anchor REVIEW_RULES.md allows in the PR description is
    # only usable if it is presented as a claim, not as a finding.
    assert "claim to verify against the diff" in content
    # Rules still lead; the diff still arrives.
    assert content.index("RULES") < content.index("arXiv:2401.00001")
    assert "## PR diff" in content


def test_build_user_content_without_context_is_unchanged() -> None:
    """A review with no PR metadata still sends rules and diff alone."""
    from lean_pool.review import build_user_content

    content = build_user_content("RULES", "diff --git a/A b/A", None)

    assert "What the PR says about itself" not in content
    assert "## Review rules" in content


def test_render_pr_context_truncates_a_huge_description() -> None:
    """A release-note-sized body is capped without losing the opening."""
    from lean_pool.review import (
        MAX_PR_BODY_CHARS,
        PullRequestContext,
        render_pr_context,
    )

    rendered = render_pr_context(
        PullRequestContext(title="T", body="OPENING CLAIM. " + "x" * 40_000)
    )

    assert rendered is not None
    assert "OPENING CLAIM." in rendered
    assert "description truncated" in rendered
    assert len(rendered) < MAX_PR_BODY_CHARS + 1_000


def test_fetch_pr_context_round_trips_markdown(monkeypatch) -> None:
    """Newlines and backslashes in a description survive the fetch."""
    from lean_pool import review

    body = "Line one\n\n```\nlatex \\alpha\ttab\n```\nEnd."
    monkeypatch.setattr(
        review,
        "run_gh",
        lambda *a, **k: json.dumps({"title": "T", "body": body}),
    )

    context = review.fetch_pr_context("1", "o/r")

    assert context.title == "T"
    assert context.body == body


def test_fetch_pr_context_tolerates_a_null_description(monkeypatch) -> None:
    """A PR opened with no description yields an empty body, not None."""
    from lean_pool import review

    monkeypatch.setattr(
        review, "run_gh", lambda *a, **k: json.dumps({"title": "T", "body": ""})
    )

    assert review.fetch_pr_context("1", "o/r").body == ""


def _outcome(key, verdict="pass", payload=None, usage=None):
    """Build one RubricOutcome for rendering/aggregation tests."""
    from lean_pool import review

    spec = next(s for s in review.PROJECT_RUBRICS if s.key == key)
    result = review.ReviewResult(
        payload=payload or {"verdict": verdict, "bottom_line": f"{key} fine."},
        usage=usage,
        tier="flex",
        truncation=None,
        model="gpt-5.6-sol-2026-06-17",
        effort="xhigh",
    )
    return review.RubricOutcome(spec=spec, result=result, verdict=verdict)


def test_rubric_verdicts_are_binary() -> None:
    """Rubrics decide; there is no third, defer-to-a-human verdict."""
    from lean_pool import review

    quality = next(s for s in review.PROJECT_RUBRICS if not s.blocking)
    faithfulness = next(s for s in review.PROJECT_RUBRICS if s.blocking)

    # Code quality is advisory: it flags, it never vetoes a merge.
    assert review.normalize_rubric_verdict(quality, {"verdict": "block"}) == "flag"
    assert review.normalize_rubric_verdict(quality, {"verdict": "pass"}) == "pass"
    assert (
        review.normalize_rubric_verdict(faithfulness, {"verdict": "block"}) == "block"
    )
    # An unreadable or retired verdict fails closed, never a silent pass.
    assert review.normalize_rubric_verdict(faithfulness, {}) == "block"
    for retired in ("discuss", "approve"):
        assert (
            review.normalize_rubric_verdict(faithfulness, {"verdict": retired})
            == "block"
        )


def test_aggregate_verdict_is_deterministic() -> None:
    """Any block requests changes, flags never do, and a partial diff cannot approve."""
    from lean_pool.review import aggregate_verdict

    all_pass = [_outcome("faithfulness"), _outcome("novelty")]
    one_block = [_outcome("faithfulness", "block"), _outcome("novelty")]
    one_flag = [_outcome("faithfulness"), _outcome("quality", "flag")]

    assert aggregate_verdict(all_pass, truncated=False) == "approve"
    assert aggregate_verdict(one_block, truncated=False) == "request_changes"
    assert aggregate_verdict(one_flag, truncated=False) == "approve"
    # Nobody read the elided files, so clean rubrics still cannot approve.
    assert aggregate_verdict(all_pass, truncated=True) == "request_changes"
    assert aggregate_verdict(one_block, truncated=True) == "request_changes"


def test_rubric_comment_carries_table_facts_and_findings() -> None:
    """The combined comment shows each rubric, the facts, and evidence."""
    from lean_pool.review import render_rubric_comment

    outcomes = [
        _outcome(
            "faithfulness",
            payload={
                "verdict": "pass",
                "bottom_line": "Headline matches the card.",
                "proves_the_claim": "proves_it",
                "claim_note": "Proves the n = 14 case exactly as stated.",
                "assumed_inputs": "",
                "findings": [],
            },
        ),
        _outcome(
            "novelty",
            verdict="block",
            payload={
                "verdict": "block",
                "bottom_line": "Already in Mathlib.",
                "already_formalized": "SimpleGraph.nonempty_hom",
                "findings": [
                    {
                        "file": "LeanPool/X/A.lean",
                        "line": 12,
                        "rule": "duplicate-of-mathlib",
                        "comment": "The headline follows from Finsubgraph.",
                        "evidence": "SimpleGraph.nonempty_hom states the same.",
                    }
                ],
            },
        ),
        _outcome("quality", verdict="flag"),
    ]

    body = render_rubric_comment(
        outcomes,
        verdict="request_changes",
        model="gpt-5.6-sol-2026-06-17",
        reviewed_head_sha="abc123",
        effort="xhigh",
    )

    assert body.startswith("<!-- lean-pool-llm-review -->")
    assert "**Reviewed head:** `abc123`" in body
    assert "computed from the rubric verdicts" in body
    assert "| Faithfulness | " in body and "| Novelty | " in body
    assert "Code quality _(advisory)_" in body
    assert "🛑 `SimpleGraph.nonempty_hom`" in body
    assert "### Novelty findings (1)" in body
    assert "_Evidence:_ SimpleGraph.nonempty_hom states the same." in body
    assert "an ask, not a close" in body
    assert "review-rubrics" in body


def test_a_significance_block_says_the_pr_cannot_merge() -> None:
    """The footer must not call a verdict the merge queue enforces an ask."""
    from lean_pool.review import render_rubric_comment

    body = render_rubric_comment(
        [_outcome("faithfulness", "block"), _outcome("significance", "block")],
        verdict="request_changes",
        model="gpt-5.6-sol-2026-06-17",
        reviewed_head_sha="abc123",
    )

    assert "stops this PR from merging" in body
    assert "an ask, not a close" not in body


def test_rubric_facts_render_a_prior_art_hedge_as_a_hedge() -> None:
    """Prose in already_formalized must not wear the duplicate stop icon."""
    from lean_pool.review import _rubric_facts_table

    hedged = _rubric_facts_table(
        [
            _outcome(
                "novelty",
                payload={
                    "verdict": "pass",
                    "already_formalized": "unverifiable from the supplied diff",
                },
            )
        ]
    )

    assert "🛑" not in hedged
    assert "🟡 unverifiable from the supplied diff" in hedged


def test_run_project_rubrics_isolates_the_angles(monkeypatch, tmp_path) -> None:
    """Each rubric gets the core plus its own file; only novelty gets search."""
    from lean_pool import review

    calls: list[dict] = []

    def _fake_request_review(**kwargs):
        calls.append(kwargs)
        return review.ReviewResult(
            payload={"verdict": "pass", "bottom_line": "ok"},
            usage=None,
            tier="flex",
            truncation=None,
            model="gpt-5.6-sol",
            effort="xhigh",
        )

    monkeypatch.setattr(review, "request_review", _fake_request_review)

    outcomes = review.run_project_rubrics(
        model="gpt-5.6",
        diff="diff --git a/x b/x",
        effort="xhigh",
        context=None,
        prior_art_section="PRIOR-ART-EVIDENCE",
    )

    assert [o.spec.key for o in outcomes] == [s.key for s in review.PROJECT_RUBRICS]
    by_key = dict(zip([s.key for s in review.PROJECT_RUBRICS], calls, strict=True))
    # Every call shares the core rules and carries its own rubric.
    for key, call in by_key.items():
        assert "shared core" in call["rules"]
        assert f"Rubric: {key}" in call["rules"]
        assert call["system_prompt"] == review.SYSTEM_PROMPT_RUBRIC
    # The search evidence goes only to the rubric that judges novelty.
    assert by_key["novelty"]["prior_art_section"] == "PRIOR-ART-EVIDENCE"
    assert by_key["faithfulness"]["prior_art_section"] is None
    assert by_key["quality"]["prior_art_section"] is None


def test_rubric_usage_sums_cost_across_calls() -> None:
    """The footer prices each call at its own tier and adds them up."""
    from lean_pool.review import _render_rubric_usage

    usage = types.SimpleNamespace(prompt_tokens=10_000, completion_tokens=2_000)
    outcomes = [
        _outcome("faithfulness", usage=usage),
        _outcome("novelty", usage=usage),
    ]

    line = _render_rubric_usage(outcomes, "xhigh")

    assert "20,000 in / 4,000 out across 2 model calls" in line
    assert "**Tier:** `flex`" in line
    assert "**Effort:** `xhigh`" in line
    # 2 x (10k x $2.50/M + 2k x $15/M) = 2 x $0.055 = $0.11 on flex.
    assert "**Cost:** $0.1100" in line


def test_rubric_usage_without_pricing_says_so_instead_of_free() -> None:
    """No usage data must read as unknown, not as $0.0000."""
    from lean_pool.review import _render_rubric_usage

    line = _render_rubric_usage([_outcome("faithfulness")], None)

    assert "$0.0000" not in line
    assert "no pricing recorded" in line


def test_request_changes_comment_says_it_is_not_a_close() -> None:
    """39% of past `request_changes` verdicts were merged after a human look."""
    from lean_pool.review import render_comment

    body = render_comment(
        {"summary": "s", "verdict": "request_changes", "findings": []},
        model="gpt-5.6-sol",
        usage=None,
        tier="flex",
        reviewed_head_sha="abc123",
    )
    approved = render_comment(
        {"summary": "s", "verdict": "approve", "findings": []},
        model="gpt-5.6-sol",
        usage=None,
        tier="flex",
        reviewed_head_sha="abc123",
    )

    assert "an ask, not a close" in body
    assert "an ask, not a close" not in approved


def test_infra_skip_comment_is_sticky_and_explains_itself() -> None:
    """A tooling PR gets a note, not a mathematical-fit verdict."""
    from lean_pool.review import LLM_REVIEW_MARKER, render_infra_skip_comment

    body = render_infra_skip_comment("abc123")

    assert body.startswith(LLM_REVIEW_MARKER)
    assert "**Reviewed head:** `abc123`" in body
    assert "no project here to judge" in body
    # No verdict, because there is no contribution to have a verdict about.
    assert "**Verdict:**" not in body


@pytest.mark.parametrize("old_job_prefix", ["", "[job:llm-review]\n\n", None])
def test_post_uses_only_the_authenticated_review_publisher(
    monkeypatch: pytest.MonkeyPatch, old_job_prefix: str | None
) -> None:
    """Update the publisher's sticky review or create one if only copies exist."""
    from lean_pool import review

    marker = review.LLM_REVIEW_MARKER
    published = []

    def run_gh(*args, stdin=None):
        if args == ("api", "user", "--jq", ".id"):
            return "17\n"
        if stdin is None:
            assert args[:3] == ("api", "--paginate", "--slurp")
            pages = [
                [
                    {"id": 1, "user": {"id": 99}, "body": marker},
                    {"id": 2, "user": None, "body": marker},
                    {
                        "id": 3,
                        "user": {"id": 99},
                        "body": f"[job:llm-review]\n\n{marker}",
                    },
                ],
            ]
            if old_job_prefix is not None:
                pages.append(
                    [{"id": 42, "user": {"id": 17}, "body": old_job_prefix + marker}]
                )
            return json.dumps(pages)
        published.append((args, stdin))

    monkeypatch.setattr(review, "run_gh", run_gh)
    review.post_comment("7", marker + "\nUpdated review", "acme/pool")

    assert len(published) == 1
    arguments, body = published[0]
    if old_job_prefix is None:
        assert arguments[:3] == ("pr", "comment", "7")
    else:
        assert arguments[:4] == (
            "api",
            "-X",
            "PATCH",
            "repos/acme/pool/issues/comments/42",
        )
        body = json.loads(body)["body"]
    assert body == f"[job:llm-review]\n\n{marker}\nUpdated review"


def _project_significance_report(
    verdict: str, head: str, payload: dict | None = None
) -> str:
    from lean_pool.review import render_rubric_comment

    return render_rubric_comment(
        [_outcome("significance", verdict=verdict, payload=payload)],
        verdict="approve" if verdict == "pass" else "request_changes",
        model="gpt-6.2-sol",
        reviewed_head_sha=head,
    )


def _refactor_review_report(head: str) -> str:
    from lean_pool.review import render_comment

    return render_comment(
        {"summary": "Review of the refactor.", "verdict": "approve"},
        model="gpt-6.2-sol",
        usage=None,
        tier="codex-subscription",
        reviewed_head_sha=head,
        kind="refactor",
    )


@pytest.mark.parametrize(
    ("head", "earlier", "evidence", "clears"),
    [
        ("b" * 40, "a" * 40, "Now proves a stronger theorem.", True),
        ("a" * 40, "a" * 40, "Same commit.", False),
        ("b" * 40, "a" * 40, "  ", False),
        ("b" * 40, "abc", "No confirmed earlier revision.", False),
    ],
)
def test_significance_clearance_uses_structured_resolution_evidence(
    head: str, earlier: str, evidence: str, clears: bool
) -> None:
    """Only a well-formed finding resolution grants clearance."""
    from lean_pool.queue_guard import significance_clear_target, significance_verdict

    report = _project_significance_report(
        "pass",
        head,
        {
            "bottom_line": "Named result.\n| Significance | `block` | Quoted. |",
            "resolves_prior_block": {"reviewed_head": earlier, "evidence": evidence},
        },
    )

    assert significance_verdict(report) == ("pass", head)
    assert significance_clear_target(report) == (earlier if clears else None)
    assert r"Named result. \| Significance \| `block` \| Quoted. \|" in report
    if clears:
        assert evidence in report


def test_replacement_report_keeps_block_until_pass_addresses_it() -> None:
    """A refactor or unrelated pass leaves the earlier project block in force."""
    from lean_pool.queue_guard import significance_verdict
    from lean_pool.review import prepare_review_publication

    head, earlier = "b" * 40, "a" * 40
    standing = ("block", earlier)
    for report in [
        _refactor_review_report(head),
        _project_significance_report("pass", head),
    ]:
        replacement = prepare_review_publication(report, standing)
        assert significance_verdict(replacement) == standing
        assert f"The earlier significance block at `{earlier}`" in replacement
    passing = _project_significance_report(
        "pass",
        head,
        {
            "resolves_prior_block": {
                "reviewed_head": earlier,
                "evidence": "Added a verifier for the generated files.",
            }
        },
    )
    assert prepare_review_publication(passing, standing) == passing


@pytest.mark.parametrize("queued_before", [True, False])
def test_publication_withdraws_pr_queued_before_or_during_publish(
    monkeypatch: pytest.MonkeyPatch, queued_before: bool
) -> None:
    """Check both sides of publication with an authenticated historical block."""
    from lean_pool import queue_guard, review

    prior_head, new_head = "a" * 40, "b" * 40
    events = []
    existing = {
        "id": 12,
        "node_id": "issue-comment-node",
        "user": {"id": queue_guard.REVIEW_PUBLISHER_ID},
        "body": _refactor_review_report(new_head),
        "created_at": "2026-12-25T00:00:00Z",
        "updated_at": "2026-12-26T00:00:00Z",
    }
    previous_block = _project_significance_report("block", prior_head)
    monkeypatch.setattr(
        queue_guard,
        "review_comment_history",
        lambda node_id: [(existing["created_at"], previous_block)],
    )

    def queue_pull(repository, number):
        assert (repository, number) == ("LeanPool/lean-pool", 7)
        events.append("read")
        queued = queued_before != ("publish" in events)
        return {
            "id": "pull-node",
            "mergeQueueEntry": {} if not queued else {"id": "entry"},
        }

    def run_gh(*args, stdin=None):
        if args == ("api", "user", "--jq", ".id"):
            return str(queue_guard.REVIEW_PUBLISHER_ID)
        if args[:3] == ("api", "--paginate", "--slurp"):
            return json.dumps([[existing]])
        if args[:2] == ("api", "graphql"):
            assert "id=pull-node" in args
            assert any("dequeuePullRequest" in value for value in args)
            events.append("withdraw")
            return "entry"
        assert args[:4] == (
            "api",
            "-X",
            "PATCH",
            "repos/LeanPool/lean-pool/issues/comments/12",
        )
        published = json.loads(stdin)["body"]
        assert queue_guard.significance_verdict(published) == ("block", prior_head)
        events.append("publish")

    monkeypatch.setattr(review, "queue_pull", queue_pull)
    monkeypatch.setattr(review, "run_gh", run_gh)
    review.post_comment("7", _refactor_review_report(new_head), "LeanPool/lean-pool")
    assert events == (
        ["read", "withdraw", "publish", "read"]
        if queued_before
        else ["read", "publish", "read", "withdraw"]
    )


def test_render_pr_context_handles_an_empty_description() -> None:
    """An author who wrote no description is reported as such, not blank."""
    from lean_pool.review import PullRequestContext, render_pr_context

    rendered = render_pr_context(PullRequestContext(title="T", body="   "))

    assert rendered is not None
    assert "no description provided" in rendered


def test_fetch_file_at_requests_raw_bytes_without_a_jq_filter(monkeypatch) -> None:
    """The raw media type and `--jq` are mutually exclusive.

    Asking for `application/vnd.github.raw+json` returns the file bytes,
    so a `--jq` filter makes gh parse YAML as JSON and exit 1. That is
    caught, yields "", and turns every prior-art search into "this PR
    adds no new headline" — a silent, total failure of the feature.
    """
    from lean_pool import review

    seen: list[tuple[str, ...]] = []

    def _capture(*args, **kwargs):
        seen.append(args)
        return "projects: []\n"

    monkeypatch.setattr(review, "run_gh", _capture)

    text = review.fetch_file_at("LeanPool/projects.yml", "abc123", "o/r")

    assert text == "projects: []\n"
    assert "--jq" not in seen[0]
    assert "Accept: application/vnd.github.raw+json" in seen[0]
    assert "repos/o/r/contents/LeanPool/projects.yml?ref=abc123" in seen[0]


def test_gather_prior_art_flags_an_unreadable_registry(monkeypatch) -> None:
    """A failed head fetch is reported, not silently read as "nothing new"."""
    from lean_pool import review

    monkeypatch.setattr(review, "fetch_file_at", lambda *a, **k: "")

    section = review.gather_prior_art("project", "abc12345", "o/r")

    assert section is not None
    assert "did not run" in section
    assert "adds no new headline" not in section


def test_gather_prior_art_skips_kinds_with_nothing_new_to_check(monkeypatch) -> None:
    """A refactor re-opens prior art that was settled at merge time."""
    from lean_pool import review

    assert review.gather_prior_art("refactor", "abc123", "o/r") is None
    assert review.gather_prior_art("infra", "abc123", "o/r") is None
