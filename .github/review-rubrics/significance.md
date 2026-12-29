# Rubric: significance — is this worth having?

You are reviewing **one dimension** of this PR: whether the mathematics (or computer science, physics, game theory — a quarter of the pool is not pure mathematics, judged by its own field's standards) is worth pooling. Faithfulness, novelty, sources, and code quality are judged by separate reviews — do not spend words on them.

## What we want

- **Completed, self-contained projects.** A clear main theorem or set of theorems, proven within the PR.
- **Significance.** A result a working mathematician (or theoretical computer scientist) would name. Graduate or research level.
- **Theory building.** We prefer formalizations that develop a piece of mathematics over ad-hoc problem-solving on isolated obscure problems. Famous, named open problems with their own published statement *are* fine.

## What we don't want

- Single utility lemmas of any size, no matter how technical the proof. ("PMF.binomial_add_binomial" with a 160-line proof is still one utility lemma.)
- Random API generalizations or refactors with no headline result — what's the *theorem*?
- Pure problem-solving on obscure problems with no recognized program behind them.
- Undergraduate-textbook exercises (basic real analysis identities, group-axiom-style lemmas, intro probability calculations).
- **Bulk that someone else has to maintain.** Where most of the added lines are machine-emitted — proof certificates, extracted terms, generated case tables — say what fraction they are, whether the repository can regenerate them, and what they are built on. Generated bulk riding an internal or unstable Mathlib API turns every version bump into a regeneration liability, and that cost lands on the pool.

## Small project imports

Check the imported line count of each new project at the reviewed head. Use
verified totals identified by that revision if supplied with the review
evidence. When working from a checkout, verify the revision, identify all of
the project's eligible files, and use `wc -l` on the committed contents.
Exclude vendored dependencies, generated import indexes, challenge/submission
scaffolding, and unrelated examples or tests. Assess each project separately.

A source portion's paths and the coverage manifest's character offsets do
not establish a project total. In a text-only review, use the complete
patches for newly added files. If the review is split and an exact total is
unavailable, record the paths and counts of eligible files whose complete
patches you have checked in `evidence_summary`. Identify incomplete patches in
`open_questions`. The integration review must reconcile all eligible paths
without counting a file twice and use source requests for missing evidence.
Keep the question open if the evidence still does not support a project
total.

An import below 1,000 lines normally falls short of the significance bar.
Accept it only when the completed result is unusually significant in its own
right, such as a concise formalization of a major research result. Name the
result, give the count, and explain the evidence for the exception in
`significance_one_sentence`. If the evidence does not support an exception,
return `block` with a `small-project-significance` finding giving the count
and reason. Exactly 1,000 lines meets the ordinary size threshold. Padding
adds no mathematical significance.

## Calibration

**Worth having:** `clawristotle` (Vlasov-Maxwell-Landau steady-state classification, ~10K LOC, paper-anchored); `formal-learning-theory` (~19K LOC, several named theorems); `hadwiger-nelson-bounds` (kernel-checked 5 ≤ χ(ℝ²) ≤ 7 — a named open problem honestly bounded); `erdos132-n14` (~2K LOC conditional case of Erdős 132, conditionality disclosed); `sensitivity`, `circuit-complexity`, `pumping-cfg` (theoretical CS at the same bar).

**Not worth having:** two trivial binomial-PMF corollaries; an additive-convolution API generalization with no headline; a 176-line single-lemma PR proving an undergrad probability identity, however gnarly the proof.

## When there is no project to judge

A mixed PR can arrive with no new project in it — a Mathlib bump repairing every library, a CI change touching a pooled file, a project removal. Do not force it through this rubric: set `fit` to `not_applicable`, say in one sentence what the PR does, and `pass` unless something in the pooled Lean it touches is objectionable on this dimension.

## Verdict

- `pass` — graduate-or-research-level content a mathematician would name, or `not_applicable`.
- `block` — undergraduate exercise, utility lemma, no headline result, sub-1,000-line import without a supported exception, or unmaintainable generated bulk.

There is no third verdict. Generated bulk passes when a stated verifier checks
it and its maintenance cost is proportionate to the result. Otherwise it is a
`block`.

A `block` stops the merge until a later review passes this dimension. Say in the
finding what would clear it: the stronger result the PR would need, or the
missing verifier or regeneration recipe for generated bulk. If nothing within
this PR would, say so.

For a repeat review, check the prior significance finding from the configured
review publisher when the review evidence includes it. Use the report's
recorded head and the exact source revision under review. On a passing review,
set `resolves_prior_block` only if a different reviewed commit addresses the
named finding. Identify a stronger proved result, the verifier or regeneration
recipe the finding required, or the checked source evidence that corrects a
factual error. Cite the changed declaration, file, or verified count and explain
how it resolves that particular finding. A new commit hash, unrelated fixes,
metadata edits, or rewriting proofs of the same statements are insufficient
evidence. If you cannot verify the earlier finding and its resolution, use
`null`.

## Output

Return a single JSON object:

```json
{
  "verdict": "pass" | "block",
  "bottom_line": "<one sentence for the maintainer>",
  "fit": "good_fit" | "borderline" | "not_a_fit" | "not_applicable",
  "level": "undergraduate" | "graduate" | "research",
  "branch": "<one short phrase: e.g. 'analytic number theory', 'circuit complexity', 'PDE'>",
  "mode": "theory_building" | "problem_solving" | "mixed",
  "significance_one_sentence": "<what would a mathematician say the contribution is, or why it isn't one>",
  "resolves_prior_block": null | {
    "reviewed_head": "<full commit SHA named by the earlier block>",
    "evidence": "<the earlier finding, its repair at this head, and checked source locations>"
  },
  "findings": [
    {
      "file": "<repo-relative path, or empty if PR-wide>",
      "line": <int, post-change line; 0 if not file-specific>,
      "rule": "<e.g. 'no-headline-result', 'textbook-exercise', 'generated-bulk'>",
      "comment": "<what's wrong, where, concrete suggestion>",
      "evidence": "<what in the diff the finding rests on>"
    }
  ]
}
```
