/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta336Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 336 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 336 good data used in the quadratic-form certificates. -/
def candidate22Delta336Good (w : Fin 4) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 8) ∈
      ([(0, 1), (0, 5), (0, 7), (1, 1), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 7),
          (3, 2), (3, 3), (3, 6)] :
        List (ℕ × ℤ)))

theorem candidate22Delta336Good_periodic (w : Fin 4) (n : ℤ) :
    candidate22Delta336Good w (n % 8) = candidate22Delta336Good w n := by
  simp only [candidate22Delta336Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 336. -/
def candidate22Delta336Rows : Fin 72 → Fin 4 :=
  ![0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 1, 0, 0,
    0, 1, 0, 0, 1, 3, 1, 0, 0, 1, 0, 0, 0, 1, 3, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0,
    3, 1, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1, 3, 0]

theorem candidate22Delta336Rows_checked :
    rationalPeriodicTailRowCheck (regularDiagonalPeriodic .oneOneThree) 7 63
        candidate22Delta336Rows candidate22Delta336Good =
      true :=
  by decide +kernel

end Freely290
