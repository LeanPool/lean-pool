/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours

/-!
# Erasing loops does not increase the cost

Source: Part V, Section 2. Part V, Section 2: "At termination erase loops in chronological order.
The resulting word has raw cost at most ...". Loop erasure
(`SimpleGraph.Walk.bypass`) does not increase the cost: the darts of `W.bypass` are among the darts
of `W` and `W.bypass` is a
path, so they are distinct. Proof: `darts_bypass_subset` and `bypass_isPath`, comparing a sum over
distinct darts with the sum
over the darts of `W` with multiplicity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The cost of `W.bypass` is at most the cost of `W`. -/
theorem walkCost_bypass_le (ω : Config) {a b : ℤ × ℤ} (W : grid.Walk a b) :
    walkCost ω W.bypass ≤ walkCost ω W := by
  unfold walkCost
  exact (W.darts_bypass_sublist_darts.map
    (fun d => ω ⟨d.edge, d.edge_mem⟩)).sum_le_sum (fun _ _ => zero_le)

end AhlbergHoffman.Strict.Improvement
