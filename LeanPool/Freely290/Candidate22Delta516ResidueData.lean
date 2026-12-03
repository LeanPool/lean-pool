/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta516Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 516 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 516 good data used in the quadratic-form certificates. -/
def candidate22Delta516Good (w : Fin 7) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 5) ∈
      ([(0, 0), (0, 1), (0, 4), (1, 0), (1, 1), (1, 2), (1, 4), (2, 3), (3, 3), (4, 2),
          (6, 2)] :
        List (ℕ × ℤ)))

theorem candidate22Delta516Good_periodic (w : Fin 7) (n : ℤ) :
    candidate22Delta516Good w (n % 5) = candidate22Delta516Good w n := by
  simp only [candidate22Delta516Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 516. -/
def candidate22Delta516Rows : Fin 180 → Fin 7 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![0, 0, 1, 2, 0, 0, 1, 4, 0, 0, 0])
          (![0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0]))
        (Fin.append
          (![6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0])
          (![2, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 0])))
      (Fin.append
        (Fin.append
          (![0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0])
          (![0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0]))
        (Fin.append
          (![6, 0, 1, 0, 0, 0, 3, 0, 0, 0, 1])
          (![2, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0]))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![0, 0, 0, 2, 0, 0, 0, 4, 2, 0, 0])
          (![0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0]))
        (Fin.append
          (![0, 2, 1, 0, 0, 0, 3, 0, 0, 0, 1])
          (![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0])))
      (Fin.append
        (Fin.append
          (![0, 0, 1, 2, 0, 0, 1, 4, 2, 0, 0])
          (![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]))
        (Fin.append
          (![6, 2, 1, 0, 0, 0, 3, 0, 0, 0, 1])
          (![0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 3, 0]))))

theorem candidate22Delta516Rows_checked :
    rationalPeriodicTailRowCheck (regularDiagonalPeriodic .oneOneThree) 43 1548
        candidate22Delta516Rows candidate22Delta516Good =
      true :=
  by decide +kernel

end Freely290
