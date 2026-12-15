/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeResidueZones

/-! # Candidate 26 outside 14 orbit 178 finite

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 outside 14 orbit 178 shape entry in the finite verification table. -/
def candidate26Outside14Orbit178Shape : SplitBinaryQuartic :=
  ⟨-1, -2, -2, 0, 5, -4, 10⟩

/-- The candidate 26 outside 14 orbit 178 pairs entry in the finite verification table. -/
def candidate26Outside14Orbit178Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (-2, 1),
    (4, 2), (2, 3)]

theorem candidate26Outside14Orbit178_finite {n : ℕ} (hn : n ≤ 2176) (hs : Squarefree n)
    (hz : n % 16 ≠ 14) (hc : n ∉ critical) :
    Represents candidate26Outside14Orbit178Shape.matrix.toQuadraticForm' n := by
  exact
    candidate26Outside14Orbit178Shape.represents_initial_on 47 2177 8 20753 (by decide)
      candidate26Outside14Orbit178Pairs [] (by decide +kernel) (by decide +kernel)
      (by omega) (outsideFourteen_mask hs hz) hc

end Freely290
