/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours

/-!
# A prefix of a walk is no more costly

Source: Part V, Section 2. A prefix of a walk costs at most the whole walk (Part V, Section 2: the
part of the current walk before the last perimeter visit is kept,
the rest is discarded; edge weights are nonnegative) and has at most its length. Proof:
`Walk.take_append_drop` and additivity
of `walkCost` over `append` (`darts_append`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The prefix `W.take i` costs at most `W` and has at most its length. -/
theorem walkCost_take_le (ω : Config) {a b : ℤ × ℤ} (W : grid.Walk a b) (i : ℕ) :
    walkCost ω (W.take i) ≤ walkCost ω W ∧ (W.take i).length ≤ W.length := by
  refine ⟨?_, by rw [SimpleGraph.Walk.take_length]; exact inf_le_right⟩
  unfold AhlbergHoffman.walkCost
  rw [SimpleGraph.Walk.darts_take]
  conv_rhs => rw [← List.take_append_drop i W.darts, List.map_append, List.sum_append]
  exact le_self_add

end AhlbergHoffman.Strict.Improvement
