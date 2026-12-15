/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta672Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 672 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 672 good data used in the quadratic-form certificates. -/
def candidate22Delta672Good (w : Fin 3) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 8) ∈ ([(0, 1), (0, 2), (0, 3), (0, 7), (1, 5), (2, 6)] : List (ℕ × ℤ)))

theorem candidate22Delta672Good_periodic (w : Fin 3) (n : ℤ) :
    candidate22Delta672Good w (n % 8) = candidate22Delta672Good w n := by
  simp only [candidate22Delta672Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 672. -/
def candidate22Delta672Rows : Fin 8 → Fin 3 :=
  ![0, 0, 0, 0, 0, 1, 2, 0]

theorem candidate22Delta672Rows_checked :
    rationalPeriodicTailRowCheck oneTwoSixPeriodic 14 56 candidate22Delta672Rows
        candidate22Delta672Good =
      true :=
  by decide +kernel

end Freely290
