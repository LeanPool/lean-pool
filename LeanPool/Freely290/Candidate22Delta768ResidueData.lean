/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta768Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 768 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 768 good data used in the quadratic-form certificates. -/
def candidate22Delta768Good (w : Fin 5) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 8) ∈
      ([(0, 1), (0, 2), (0, 5), (0, 6), (0, 7), (1, 1), (1, 2), (1, 3), (1, 7), (2, 3),
          (2, 6), (3, 3), (4, 5)] :
        List (ℕ × ℤ)))

theorem candidate22Delta768Good_periodic (w : Fin 5) (n : ℤ) :
    candidate22Delta768Good w (n % 8) = candidate22Delta768Good w n := by
  simp only [candidate22Delta768Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 768. -/
def candidate22Delta768Rows : Fin 72 → Fin 5 :=
  ![0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0]

theorem candidate22Delta768Rows_checked :
    rationalPeriodicTailRowCheck (regularDiagonalPeriodic .oneOneThree) 1 16
        candidate22Delta768Rows candidate22Delta768Good =
      true :=
  by decide +kernel

end Freely290
