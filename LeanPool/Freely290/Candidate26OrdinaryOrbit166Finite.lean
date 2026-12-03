/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SquarefreeBinaryShiftMask

/-! # Candidate 26 ordinary orbit 166 finite

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 ordinary orbit 166 shape entry in the finite verification table. -/
def candidate26OrdinaryOrbit166Shape : SplitBinaryQuartic :=
  ⟨-1, -2, -2, -4, 5, 3, 10⟩
/-- The candidate 26 ordinary orbit 166 pairs entry in the finite verification table. -/
def candidate26OrdinaryOrbit166Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (-1, 1), (2, 0), (-2, 1), (-1, 2)]

theorem candidate26OrdinaryOrbit166_finite {n : ℕ} (hn : n ≤ 63) (hs : Squarefree n)
    (hc : n ∉ critical) :
    Represents candidate26OrdinaryOrbit166Shape.matrix.toQuadraticForm' n := by
  exact
    candidate26OrdinaryOrbit166Shape.represents_squarefree_initial 8 64 4
      candidate26OrdinaryOrbit166Pairs [] (by decide +kernel) (by decide +kernel)
      (by omega) hs hc

end Freely290
