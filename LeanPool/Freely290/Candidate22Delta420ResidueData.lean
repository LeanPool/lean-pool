/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta420Definitions
public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! # Candidate 22 delta 420 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 420 good data used in the quadratic-form certificates. -/
def candidate22Delta420Good (w : Fin 5) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 16) ∈
      ([(0, 1), (0, 3), (0, 5), (0, 6), (0, 9), (0, 10), (0, 11), (0, 13), (1, 1), (1, 2),
          (1, 3), (1, 5), (1, 7), (1, 9), (1, 10), (1, 11), (1, 13), (1, 15), (2, 2),
          (2, 7), (2, 14), (2, 15), (4, 6), (4, 14)] :
        List (ℕ × ℤ)))

theorem candidate22Delta420Good_periodic (w : Fin 5) (n : ℤ) :
    candidate22Delta420Good w (n % 16) = candidate22Delta420Good w n := by
  simp only [candidate22Delta420Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 420. -/
def candidate22Delta420Rows : Fin 784 → Fin 5 :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0])
              (![0, 0, 2, 2, 0, 0, 1, 0, 0, 1, 0, 1]))
            (Fin.append
              (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 1])
              (![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 4, 1, 0])))
          (Fin.append
            (Fin.append
              (![0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])
              (![0, 2, 1, 0, 0, 1, 0, 0, 0, 4, 1, 0]))
            (Fin.append
              (![0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0])
              (![0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0]))))
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0])
              (![2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]))
            (Fin.append
              (![0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 1])
              (![0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1])))
          (Fin.append
            (Fin.append
              (![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4])
              (![1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0]))
            (Fin.append
              (![0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 4])
              (![2, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0])))))
      (Fin.append
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1])
              (![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0]))
            (Fin.append
              (![0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1])
              (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0])))
          (Fin.append
            (Fin.append
              (![0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0])
              (![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]))
            (Fin.append
              (![0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0])
              (![0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0]))))
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0])
              (![1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]))
            (Fin.append
              (![2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1])
              (![0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0])))
          (Fin.append
            (Fin.append
              (![0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 1])
              (![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2]))
            (Fin.append
              (![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1])
              (![0, 0, 0, 2, 1, 0, 1, 1, 0, 0, 0, 0, 1]))))))
    (Fin.append
      (Fin.append
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0])
              (![0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1]))
            (Fin.append
              (![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1])
              (![0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0])))
          (Fin.append
            (Fin.append
              (![0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0])
              (![0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0]))
            (Fin.append
              (![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])
              (![0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0]))))
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 0, 0])
              (![0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0]))
            (Fin.append
              (![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1])
              (![2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0])))
          (Fin.append
            (Fin.append
              (![0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0])
              (![1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1]))
            (Fin.append
              (![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2])
              (![2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0])))))
      (Fin.append
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1])
              (![0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0]))
            (Fin.append
              (![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1])
              (![0, 0, 1, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0])))
          (Fin.append
            (Fin.append
              (![0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0])
              (![0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0]))
            (Fin.append
              (![0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0])
              (![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]))))
        (Fin.append
          (Fin.append
            (Fin.append
              (![0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0])
              (![0, 0, 0, 0, 2, 1, 0, 0, 1, 1, 0, 0]))
            (Fin.append
              (![0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 1])
              (![2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2])))
          (Fin.append
            (Fin.append
              (![0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0])
              (![0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0]))
            (Fin.append
              (![1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1])
              (![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1]))))))

theorem candidate22Delta420Rows_checked :
    rationalPeriodicTailRowCheck oneOneTwoCrossPeriodic 15 240 candidate22Delta420Rows
        candidate22Delta420Good =
      true :=
  by decide +kernel

end Freely290
