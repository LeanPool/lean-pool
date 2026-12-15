/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkMeetsRingAux

/-!
# A walk crossing a square meets its perimeter

Source: Part V, Section 2. Part V, Section 2: "Both terminals are outside this square and the
traversal lies strictly inside. On the current walk take the last
visit to the perimeter before the traversal and the first visit after it". A walk in the grid whose
`ℓ^∞` distance to `u`
passes from at most `r` at one end to at least `r` at the other (or conversely) has a vertex at
distance exactly `r`.
Proof: adjacent vertices differ by at most one in each coordinate, so the integer `‖W.getVert i -
u‖_∞` changes by at most
one per step; discrete intermediate value theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A walk from inside (or on) the ring of radius `r` to outside (or on) it, or conversely, has a
vertex exactly on the ring.
-/
theorem walk_meets_ring (u : ℤ × ℤ) (r : ℕ) {a b : ℤ × ℤ} (W : grid.Walk a b)
    (h : (max |a.1 - u.1| |a.2 - u.2| ≤ (r : ℤ) ∧ (r : ℤ) ≤ max |b.1 - u.1| |b.2 - u.2|) ∨
      ((r : ℤ) ≤ max |a.1 - u.1| |a.2 - u.2| ∧ max |b.1 - u.1| |b.2 - u.2| ≤ (r : ℤ))) :
    ∃ i : ℕ, i ≤ W.length ∧ max |(W.getVert i).1 - u.1| |(W.getVert i).2 - u.2| = (r : ℤ) := by
  exact exists_getVert_ringDist_eq u (r : ℤ) W h

end AhlbergHoffman.Strict.Improvement
