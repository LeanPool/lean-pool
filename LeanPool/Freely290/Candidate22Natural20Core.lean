/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicAdaptiveTail
public import LeanPool.Freely290.RegularTernaryPeriodic

/-! # Candidate 22 natural 20 core

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 22 natural 20 computation. -/
def candidate22Natural20Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, -2], ![0, 0, 5, 0], ![0, 0, 0, 7]]

/-- The candidate 22 natural 20 changes data used in the quadratic-form certificates. -/
def candidate22Natural20Changes (i : Fin 1) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 2, -2], ![0, 1, 1, -1], ![0, 0, 1, -4], ![0, 0, 1, 2]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate22Natural20Changes_checked :
    ∀ i : Fin 1,
      scaledMatrixTransferCheck candidate22Natural20Matrix
          (scaledTernaryPlusMatrix (oneTwoSixMatrix) 1 102)
          (candidate22Natural20Changes i) 1 =
        true :=
  by decide +kernel

/-- The candidate 22 natural 20 good data used in the quadratic-form certificates. -/
def candidate22Natural20Good (w : Fin 2) (n : ℤ) : Bool :=
  decide ((w.val, n % 1) ∈ ([(0, 0), (1, 0)] : List (ℕ × ℤ)))

theorem candidate22Natural20Good_periodic (w : Fin 2) (n : ℤ) :
    candidate22Natural20Good w (n % 1) = candidate22Natural20Good w n := by
  simp only [candidate22Natural20Good, Int.emod_emod]

/-- The finite residue data for candidate 22 natural 20. -/
def candidate22Natural20Rows (r : Fin 8) : Fin 2 :=
  (#[0, 0, 0, 0, 0, 1, 0, 0] : Array (Fin 2)).getD r.val 0

theorem candidate22Natural20Rows_checked :
    rationalPeriodicTailRowCheck (oneTwoSixPeriodic) 102 102 candidate22Natural20Rows
        candidate22Natural20Good =
      true :=
  by decide +kernel

end Freely290
