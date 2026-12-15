/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalPeriodicAdaptiveTail
public import LeanPool.Freely290.NaturalShortcutPeriodicSources

/-! # Candidate 22 natural 00 core

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 22 natural 00 computation. -/
def candidate22Natural00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -4], ![0, 2, -2, -2], ![0, 0, 5, 5], ![0, 0, 0, 7]]

/-- The candidate 22 natural 00 changes data used in the quadratic-form certificates. -/
def candidate22Natural00Changes (i : Fin 1) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, -2, -2], ![0, 1, 0, -1], ![0, 0, 0, -2], ![0, 0, -1, 0]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate22Natural00Changes_checked :
    ∀ i : Fin 1,
      scaledMatrixTransferCheck candidate22Natural00Matrix
          (scaledTernaryPlusMatrix (naturalShortcutCrossFiveMatrix) 1 14)
          (candidate22Natural00Changes i) 1 =
        true :=
  by decide +kernel

/-- The candidate 22 natural 00 good data used in the quadratic-form certificates. -/
def candidate22Natural00Good (w : Fin 2) (n : ℤ) : Bool :=
  decide ((w.val, n % 1) ∈ ([(0, 0), (1, 0)] : List (ℕ × ℤ)))

theorem candidate22Natural00Good_periodic (w : Fin 2) (n : ℤ) :
    candidate22Natural00Good w (n % 1) = candidate22Natural00Good w n := by
  simp only [candidate22Natural00Good, Int.emod_emod]

/-- The finite residue data for candidate 22 natural 00. -/
def candidate22Natural00Rows (r : Fin 100) : Fin 2 :=
  (#[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] :
        Array (Fin 2)).getD
    r.val 0

theorem candidate22Natural00Rows_checked :
    rationalPeriodicTailRowCheck (naturalShortcutCrossFivePeriodic) 14 14
        candidate22Natural00Rows candidate22Natural00Good =
      true :=
  by decide +kernel

end Freely290
