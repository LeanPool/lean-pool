/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta528Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 528 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 528 good data used in the quadratic-form certificates. -/
def candidate22Delta528Good (w : Fin 3) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 4) ∈
      ([(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3)] :
        List (ℕ × ℤ)))

theorem candidate22Delta528Good_periodic (w : Fin 3) (n : ℤ) :
    candidate22Delta528Good w (n % 4) = candidate22Delta528Good w n := by
  simp only [candidate22Delta528Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 528. -/
def candidate22Delta528Rows : Fin 100 → Fin 3 :=
  Fin.append
    (Fin.append
      (Fin.append
        (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])
        (![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]))
      (Fin.append
        (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])
        (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))
    (Fin.append
      (Fin.append
        (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
        (![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]))
      (Fin.append
        (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])
        (![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0])))

theorem candidate22Delta528Rows_checked :
    rationalPeriodicTailRowCheck (regularDiagonalPeriodic .oneTwoFive) 330 1320
        candidate22Delta528Rows candidate22Delta528Good =
      true :=
  by decide +kernel

end Freely290
