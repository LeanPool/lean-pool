/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 12 delta 488 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 delta 488 computation. -/
def candidate12Delta488Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -1], ![0, 2, -1, -2], ![0, 0, 3, -5], ![0, 0, 0, 10]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate12Delta488ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![0, 0, 11, -66], ![1, 8, -3, -17], ![7, 1, 1, -42], ![3, 2, 2, 15]],
    ![![0, 0, -11, 66], ![1, -8, 3, 17], ![7, -1, -1, 42], ![3, -2, -2, -15]],
    ![![11, 1, 3, 56], ![0, 5, -7, -17], ![0, 3, -2, 80], ![0, 4, 1, 15]],
    ![![11, 3, 1, 56], ![0, -7, 5, -17], ![0, -2, 3, 80], ![0, 1, 4, 15]],
    ![![1, 11, 3, -56], ![5, 0, -7, 17], ![3, 0, -2, -80], ![4, 0, 1, -15]],
    ![![0, 0, 11, 66], ![8, -1, -3, 17], ![1, -7, 1, 42], ![2, -3, 2, -15]],
    ![![0, 0, 11, 66], ![8, 1, -3, 17], ![1, 7, 1, 42], ![2, 3, 2, -15]],
    ![![3, 11, -1, 56], ![-7, 0, -5, -17], ![-2, 0, -3, 80], ![1, 0, -4, 15]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate12Delta488ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![11, 3, -1, -56], ![0, -7, -5, 17], ![0, -2, -3, -80], ![0, 1, -4, -15]],
    ![![3, 11, 1, -56], ![-7, 0, 5, 17], ![-2, 0, 3, -80], ![1, 0, 4, -15]],
    ![![0, 0, 11, -66], ![1, -8, -3, -17], ![7, -1, 1, -42], ![3, -2, 2, 15]],
    ![![0, 0, -11, -66], ![8, -1, 3, -17], ![1, -7, -1, -42], ![2, -3, -2, 15]],
    ![![0, 0, -11, 66], ![1, 8, 3, 17], ![7, 1, -1, 42], ![3, 2, -2, -15]],
    ![![0, 0, -11, -66], ![8, 1, 3, -17], ![1, 7, -1, -42], ![2, 3, -2, 15]],
    ![![1, -3, 11, -56], ![5, 7, 0, 17], ![3, 2, 0, -80], ![4, -1, 0, -15]],
    ![![3, -1, 11, -56], ![-7, -5, 0, 17], ![-2, -3, 0, -80], ![1, -4, 0, -15]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate12Delta488ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, -3, 11, 56], ![5, 7, 0, -17], ![3, 2, 0, 80], ![4, -1, 0, 15]],
    ![![3, -1, 11, 56], ![-7, -5, 0, -17], ![-2, -3, 0, 80], ![1, -4, 0, 15]],
    ![![0, 11, 0, -66], ![8, -3, -1, -17], ![1, 1, -7, -42], ![2, 2, -3, 15]],
    ![![0, 11, 0, 66], ![8, -3, -1, 17], ![1, 1, -7, 42], ![2, 2, -3, -15]],
    ![![0, 11, 0, -66], ![8, -3, 1, -17], ![1, 1, 7, -42], ![2, 2, 3, 15]],
    ![![0, 11, 0, 66], ![8, -3, 1, 17], ![1, 1, 7, 42], ![2, 2, 3, -15]],
    ![![11, 1, -3, -56], ![0, 5, 7, 17], ![0, 3, 2, -80], ![0, 4, -1, -15]],
    ![![1, 11, -3, 56], ![5, 0, 7, -17], ![3, 0, 2, 80], ![4, 0, -1, 15]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate12Delta488ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![0, 0, 11, 66], ![1, 8, -3, 17], ![7, 1, 1, 42], ![3, 2, 2, -15]],
    ![![0, 0, -11, -66], ![1, 8, 3, -17], ![7, 1, -1, -42], ![3, 2, -2, 15]],
    ![![0, 0, 11, -66], ![8, 1, -3, -17], ![1, 7, 1, -42], ![2, 3, 2, 15]],
    ![![0, 0, -11, 66], ![8, 1, 3, 17], ![1, 7, -1, 42], ![2, 3, -2, -15]],
    ![![1, 3, 11, -56], ![5, -7, 0, 17], ![3, -2, 0, -80], ![4, 1, 0, -15]],
    ![![1, 3, 11, 56], ![5, -7, 0, -17], ![3, -2, 0, 80], ![4, 1, 0, 15]],
    ![![11, 1, 3, -56], ![0, 5, -7, 17], ![0, 3, -2, -80], ![0, 4, 1, -15]],
    ![![11, 1, -3, 56], ![0, 5, 7, -17], ![0, 3, 2, 80], ![0, 4, -1, 15]]]

/-- The candidate 12 delta 488 changes data used in the quadratic-form certificates. -/
def candidate12Delta488Changes (i : Fin 32) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate12Delta488ChangesPart00
      candidate12Delta488ChangesPart01)
    (Fin.append
      candidate12Delta488ChangesPart02
      candidate12Delta488ChangesPart03)) i

theorem candidate12Delta488Changes_checked :
    ∀ i : Fin 32,
      scaledMatrixTransferCheck candidate12Delta488Matrix (threeSquaresPlusMatrix 122)
          (candidate12Delta488Changes i) 11 =
        true :=
  by decide +kernel

/-- The candidate 12 delta 488 good data used in the quadratic-form certificates. -/
def candidate12Delta488Good (w : Fin 8) (t : ℤ) : Bool :=
  decide
    ((w.val, t % 11) ∈
      ([(0, 0), (1, 0), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 2), (2, 5), (2, 6),
          (2, 9), (2, 10), (3, 1), (3, 3), (3, 10), (4, 3), (4, 7), (4, 8), (5, 2),
          (6, 1), (6, 4), (7, 9)] :
        List (ℕ × ℤ)))

theorem candidate12Delta488Good_periodic (w : Fin 8) (t : ℤ) :
    candidate12Delta488Good w (t % 11) = candidate12Delta488Good w t := by
  simp only [candidate12Delta488Good, Int.emod_emod]

/-- The finite residue data for candidate 12 delta 488. -/
def candidate12Delta488Rows (r : Fin 88) : Fin 8 :=
  (#[0, 6, 2, 3, 0, 1, 2, 1, 0, 2, 2, 0, 0, 2, 4, 1, 0, 2, 4, 1, 0, 2, 0, 3, 0, 4, 6, 1,
          0, 1, 4, 7, 0, 0, 6, 2, 0, 1, 2, 1, 0, 4, 2, 2, 0, 3, 2, 3, 0, 2, 2, 1, 0, 2, 2,
          1, 0, 2, 4, 1, 0, 1, 4, 1, 0, 2, 0, 3, 0, 3, 6, 1, 0, 4, 4, 2, 0, 0, 6, 5, 0, 6,
          2, 1, 0, 1, 2, 3] :
        Array (Fin 8)).getD
    r.val 0

theorem candidate12Delta488Rows_checked :
    rationalThreeSquaresTailRowCheck 122 5978 candidate12Delta488Rows
        candidate12Delta488Good =
      true :=
  by decide +kernel

end Freely290
