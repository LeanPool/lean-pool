/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta684Definitions
public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 22 delta 684 residue data

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 684 good data used in the quadratic-form certificates. -/
def candidate22Delta684Good (w : Fin 15) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 15) ∈
      ([(0, 0), (0, 2), (0, 5), (0, 8), (0, 10), (0, 11), (0, 14), (1, 1), (1, 3), (1, 6),
          (1, 9), (1, 12), (1, 13), (2, 0), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
          (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 14), (4, 1), (4, 3),
          (4, 6), (4, 9), (4, 12), (4, 13), (6, 1), (8, 4), (8, 7), (10, 13)] :
        List (ℕ × ℤ)))

theorem candidate22Delta684Good_periodic (w : Fin 15) (n : ℤ) :
    candidate22Delta684Good w (n % 15) = candidate22Delta684Good w n := by
  simp only [candidate22Delta684Good, Int.emod_emod]

/-- The finite residue data for candidate 22 delta 684. -/
def candidate22Delta684Rows : Fin 120 → Fin 15 :=
  Fin.append
    (Fin.append
      (Fin.append
        (![0, 1, 0, 4, 0, 0, 1, 2, 0, 1, 0, 0, 0, 1, 0])
        (![2, 0, 0, 2, 8, 0, 1, 2, 2, 0, 0, 0, 4, 0, 0]))
      (Fin.append
        (![0, 6, 0, 1, 2, 0, 0, 2, 0, 2, 0, 0, 2, 4, 0])
        (![0, 1, 2, 0, 2, 0, 4, 0, 0, 1, 2, 0, 1, 4, 0])))
    (Fin.append
      (Fin.append
        (![0, 1, 0, 2, 0, 0, 2, 8, 0, 1, 0, 2, 0, 1, 0])
        (![0, 0, 0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 2, 0, 0]))
      (Fin.append
        (![0, 4, 0, 1, 2, 2, 0, 2, 0, 4, 0, 0, 1, 10, 0])
        (![0, 4, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 1, 1, 2])))

theorem candidate22Delta684Rows_checked :
    rationalThreeSquaresTailRowCheck 19 1900 candidate22Delta684Rows
        candidate22Delta684Good =
      true :=
  by decide +kernel

end Freely290
