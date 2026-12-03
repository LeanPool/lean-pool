/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta468BDefinitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 468 bresidue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 468 b good data used in the quadratic-form certificates. -/
def candidate22Delta468BGood (w : Fin 9) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 9) ∈
      ([(0, 2), (0, 3), (0, 5), (0, 6), (0, 8), (1, 1), (1, 7), (2, 1), (2, 2), (2, 3),
          (2, 4), (2, 6), (2, 8), (4, 4), (4, 7), (6, 5), (6, 7), (8, 1)] :
        List (ℕ × ℤ)))

theorem candidate22Delta468BGood_periodic (w : Fin 9) (n : ℤ) :
    candidate22Delta468BGood w (n % 9) = candidate22Delta468BGood w n := by
  simp only [candidate22Delta468BGood, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 468 b. -/
def candidate22Delta468BRows : Fin 144 → Fin 9 :=
  Fin.append
    (Fin.append
      (Fin.append
        (![0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 6, 0, 0, 0])
        (![0, 1, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 4, 0]))
      (Fin.append
        (![0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0])
        (![0, 1, 0, 0, 2, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0, 0, 4, 0])))
    (Fin.append
      (Fin.append
        (![0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0])
        (![0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0]))
      (Fin.append
        (![0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 8, 0, 0, 2, 0, 0, 0, 0])
        (![0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0])))

theorem candidate22Delta468BRows_checked :
    rationalPeriodicTailRowCheck (regularDiagonalPeriodic .oneOneTwo) 26 1664
        candidate22Delta468BRows candidate22Delta468BGood =
      true :=
  by decide +kernel

end Freely290
