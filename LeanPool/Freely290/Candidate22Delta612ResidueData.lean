/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta612Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 612 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 612 good data used in the quadratic-form certificates. -/
def candidate22Delta612Good (w : Fin 5) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 12) ∈
      ([(0, 2), (0, 3), (0, 5), (0, 6), (0, 7), (0, 9), (0, 10), (0, 11), (1, 1), (1, 6),
          (1, 9), (2, 3), (2, 6), (2, 9), (4, 3)] :
        List (ℕ × ℤ)))

theorem candidate22Delta612Good_periodic (w : Fin 5) (n : ℤ) :
    candidate22Delta612Good w (n % 12) = candidate22Delta612Good w n := by
  simp only [candidate22Delta612Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 612. -/
def candidate22Delta612Rows : Fin 324 → Fin 5 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0])
          (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]))
        (Fin.append
          (![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0])
          (Fin.append
            (![0, 1, 0, 0, 0, 0, 0, 0, 0, 1])
            (![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]))))
      (Fin.append
        (Fin.append
          (![0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])
          (![0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]))
        (Fin.append
          (![1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])
          (Fin.append
            (![1, 0, 0, 0, 1, 0, 0, 0, 0, 1])
            (![0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0])))))
    (Fin.append
      (Fin.append
        (Fin.append
          (![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1])
          (![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0]))
        (Fin.append
          (![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0])
          (Fin.append
            (![1, 0, 0, 0, 0, 0, 0, 1, 0, 2])
            (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]))))
      (Fin.append
        (Fin.append
          (![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0])
          (![0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]))
        (Fin.append
          (![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0])
          (Fin.append
            (![2, 0, 0, 0, 0, 0, 0, 0, 0, 0])
            (![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])))))

theorem candidate22Delta612Rows_checked :
    rationalPeriodicTailRowCheck oneOneThreeDepthTwoPeriodic 51 816
        candidate22Delta612Rows candidate22Delta612Good =
      true :=
  by decide +kernel

end Freely290
