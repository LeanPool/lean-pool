/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RingArcAux

/-!
# A path along a square perimeter

Source: Part V, Section 2. The perimeter arc of the surgery (Part V, Section 2: "Replace the
intervening portion by a simple perimeter arc joining these
vertices"; Part V, Section 2: "Each replacement adds at most 520 steps", `8 r ≤ 520` for `r ≤ 65`).
The vertices at `ℓ^∞` distance exactly
`r` from `u` form the cycle of `8 r` vertices whose edges are `perimeterEdges u r`. Any two of them
are joined by a walk along
this cycle of at most `8 r` steps whose edges are distinct edges of the cycle, so its cost in any
configuration is at most
the cost `perimeterCost ω u r` of the whole perimeter. Deterministic; `r = 0` is the trivial case `p
= q = u`.
Proof: go around the cycle in one direction (the successor map on the ring, case analysis on the
four sides and corners);
distinct edges and containment in `perimeterEdges u r` give the cost bound by
`Finset.sum_le_sum_of_subset`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Two vertices of the square ring `{v | ‖v - u‖_∞ = r}` are joined along the ring by at most `8r`
steps costing at most `perimeterCost ω u r`.
-/
theorem ring_arc (u : ℤ × ℤ) (r : ℕ) (p q : ℤ × ℤ)
    (hp : max |p.1 - u.1| |p.2 - u.2| = (r : ℤ)) (hq : max |q.1 - u.1| |q.2 - u.2| = (r : ℤ)) :
    ∃ A : grid.Walk p q, A.length ≤ 8 * r ∧ ∀ ω : Config, walkCost ω A ≤ perimeterCost ω u r := by
  exact exists_ring_arc u r hp hq

end AhlbergHoffman.Strict.Improvement
