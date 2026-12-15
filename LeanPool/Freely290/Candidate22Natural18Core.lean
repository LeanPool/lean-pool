/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicAdaptiveTail
public import LeanPool.Freely290.NaturalShortcutPeriodicSources

/-! # Candidate 22 natural 18 core

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 22 natural 18 computation. -/
def candidate22Natural18Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, 1], ![0, 0, 0, 7]]

/-- The candidate 22 natural 18 changes data used in the quadratic-form certificates. -/
def candidate22Natural18Changes (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![2, 0, 3, -15], ![0, 2, 1, -7], ![0, 0, 1, -17], ![0, 0, 2, 2]],
          ![![2, 1, 2, -16], ![0, -1, 2, -24], ![0, 1, 0, -14], ![0, 0, 2, -2]],
          ![![2, 1, -3, -16], ![0, -1, -1, -24], ![0, 1, -1, -14], ![0, 0, -2, -2]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate22Natural18Changes_checked :
    ∀ i : Fin 3,
      scaledMatrixTransferCheck candidate22Natural18Matrix
          (scaledTernaryPlusMatrix (threeSquaresNeighborThreeMatrix) 1 279)
          (candidate22Natural18Changes i) 2 =
        true :=
  by decide +kernel

/-- The candidate 22 natural 18 good data used in the quadratic-form certificates. -/
def candidate22Natural18Good (w : Fin 3) (n : ℤ) : Bool :=
  decide ((w.val, n % 2) ∈ ([(0, 0), (0, 1), (2, 1)] : List (ℕ × ℤ)))

theorem candidate22Natural18Good_periodic (w : Fin 3) (n : ℤ) :
    candidate22Natural18Good w (n % 2) = candidate22Natural18Good w n := by
  simp only [candidate22Natural18Good, Int.emod_emod]

/-- The finite residue data for candidate 22 natural 18. -/
def candidate22Natural18Rows (r : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 2] : Array (Fin 3)).getD r.val 0

theorem candidate22Natural18Rows_checked :
    rationalPeriodicTailRowCheck (naturalShortcutThreeSquaresNeighborPeriodic) 279 1116
        candidate22Natural18Rows candidate22Natural18Good =
      true :=
  by decide +kernel

end Freely290
