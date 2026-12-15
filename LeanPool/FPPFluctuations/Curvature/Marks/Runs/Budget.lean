/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Decompose
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Telescoping interval counts and charged costs for the run decomposition (pl:4572–4602). -/

@[expose] public section

namespace FPPCurvature

variable {ι : Type*} {N : ℕ} {visit : ℕ → ι → Prop} {inside : ι → ℕ → Prop}

/-- Test whether the decomposition ends at the current run. -/
def ChannelRunTail.isLast {r : ChannelRun N visit inside} :
    ChannelRunTail N visit inside r → Prop
  | .last _ _ => True
  | .next _ _ _ _ _ _ => False

/-- The interval lengths of the runs, in order. -/
def ChannelRunTail.runLengths (index : ℕ → ℝ) {r : ChannelRun N visit inside} :
    ChannelRunTail N visit inside r → List ℝ
  | .last r _ => [index r.last + 1 - index r.first]
  | .next r _ _ _ _ tail => (index r.last + 1 - index r.first) :: tail.runLengths index

/-- Missed intervals after the first run, including the final gap. An internal gap can have
length `-1` when two runs share an interval. -/
def ChannelRunTail.gapLengths (index : ℕ → ℝ) (K : ℝ) {r : ChannelRun N visit inside} :
    ChannelRunTail N visit inside r → List ℝ
  | .last r _ => [K - (index r.last + 1)]
  | .next r s _ _ _ tail => (index s.first - (index r.last + 1)) :: tail.gapLengths index K

theorem runs_length_count (index : ℕ → ℝ) (K : ℝ)
    {r : ChannelRun N visit inside} (tail : ChannelRunTail N visit inside r) :
    (tail.runLengths index).sum + (tail.gapLengths index K).sum + index r.first = K := by
  induction tail with
  | last r h =>
    simp only [ChannelRunTail.runLengths, ChannelRunTail.gapLengths, List.sum_cons, List.sum_nil,
    add_zero]
    linarith
  | next r s hord hclear hbreak tail ih =>
    simp only [ChannelRunTail.runLengths, ChannelRunTail.gapLengths, List.sum_cons]
    linarith only [ih]

/-- The suffix starting at a run pays for each successive run and gap. In particular every
internal switch adds at least the switching charge minus one extra run allowance. -/
theorem runs_tail_budget (C index : ℕ → ℝ) (K charge D η M : ℝ)
    (hM : D + η ≤ M)
    (run : ∀ r : ChannelRun N visit inside, -D - η ≤
      C (r.last + 1) - C r.first + charge * (index r.last + 1 - index r.first))
    (endGap : ∀ r : ChannelRun N visit inside,
      (∀ i, r.last < i → i < N → ∀ l, ¬ visit i l) →
      -η ≤ C N - C (r.last + 1) + charge * (K - (index r.last + 1)))
    (switchGap : ∀ r s : ChannelRun N visit inside, r.last < s.first →
      (∀ i, r.last < i → i < s.first → ∀ l, ¬ visit i l) →
      (r.curve = s.curve → ∃ i, r.last + 1 ≤ i ∧ i ≤ s.first ∧ ¬ inside r.curve i) →
      M ≤ C s.first - C (r.last + 1) + charge * (index s.first - (index r.last + 1)))
    {r : ChannelRun N visit inside} (tail : ChannelRunTail N visit inside r) :
    -D - 2 * η ≤ C N - C r.first + charge * (K - index r.first) ∧
      (¬ tail.isLast → M - 2 * D - 3 * η ≤ C N - C r.first + charge * (K - index r.first)) := by
  induction tail with
  | last r h =>
    refine ⟨?_, fun hn => (hn trivial).elim⟩
    linarith only [run r, endGap r h]
  | next r s hord hclear hbreak tail ih =>
    have h := switchGap r s hord hclear hbreak
    have hh := run r
    constructor
    · linarith only [h, hh, ih.1, hM]
    · intro _
      linarith only [h, hh, ih.1]

end FPPCurvature
