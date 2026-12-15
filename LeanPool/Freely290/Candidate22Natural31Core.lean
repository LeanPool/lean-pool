/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicAdaptiveTail
public import LeanPool.Freely290.RegularTernaryPeriodic

/-! # Candidate 22 natural 31 core

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 22 natural 31 computation. -/
def candidate22Natural31Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, 0], ![0, 0, 5, 1], ![0, 0, 0, 7]]

/-- The candidate 22 natural 31 changes data used in the quadratic-form certificates. -/
def candidate22Natural31Changes (i : Fin 1) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 1, -13], ![0, 1, 0, -6], ![0, 0, 0, -12], ![0, 0, 1, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate22Natural31Changes_checked :
    ∀ i : Fin 1,
      scaledMatrixTransferCheck candidate22Natural31Matrix
          (scaledTernaryPlusMatrix (oneTwoSixMatrix) 1 498)
          (candidate22Natural31Changes i) 1 =
        true :=
  by decide +kernel

/-- The candidate 22 natural 31 good data used in the quadratic-form certificates. -/
def candidate22Natural31Good (w : Fin 2) (n : ℤ) : Bool :=
  decide ((w.val, n % 1) ∈ ([(0, 0), (1, 0)] : List (ℕ × ℤ)))

theorem candidate22Natural31Good_periodic (w : Fin 2) (n : ℤ) :
    candidate22Natural31Good w (n % 1) = candidate22Natural31Good w n := by
  simp only [candidate22Natural31Good, Int.emod_emod]

/-- The finite residue data for candidate 22 natural 31. -/
def candidate22Natural31Rows (r : Fin 8) : Fin 2 :=
  (#[0, 0, 0, 0, 0, 1, 0, 0] : Array (Fin 2)).getD r.val 0

theorem candidate22Natural31Rows_checked :
    rationalPeriodicTailRowCheck (oneTwoSixPeriodic) 498 498 candidate22Natural31Rows
        candidate22Natural31Good =
      true :=
  by decide +kernel

end Freely290
