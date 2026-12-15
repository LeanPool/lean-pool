/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 12 rational example 02 core

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 12 rational example 02 computation. -/
def candidate12RationalExample02Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, 0], ![0, 2, -1, -3], ![0, 0, 3, -1], ![0, 0, 0, 10]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate12RationalExample02ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 3, 3, -12], ![2, -1, -7, 1], ![-1, -4, -1, -5], ![-2, 1, -2, -1]],
    ![![3, 3, -3, 12], ![2, -7, 1, -1], ![-1, -1, 4, 5], ![-2, -2, -1, 1]],
    ![![3, -3, 3, 12], ![-1, -2, -7, -1], ![-4, 1, -1, 5], ![1, 2, -2, 1]],
    ![![3, -3, -3, -12], ![2, 1, 7, 1], ![-1, 4, 1, -5], ![-2, -1, 2, -1]],
    ![![3, 3, -3, -12], ![2, -1, 7, 1], ![-1, -4, 1, -5], ![-2, 1, 2, -1]],
    ![![3, 3, 3, 12], ![2, -7, -1, -1], ![-1, -1, -4, 5], ![-2, -2, 1, 1]],
    ![![3, -3, -3, 12], ![-1, -2, 7, -1], ![-4, 1, 1, 5], ![1, 2, 2, 1]],
    ![![3, -3, 3, -12], ![2, 7, -1, 1], ![-1, 1, -4, -5], ![-2, 2, 1, -1]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate12RationalExample02ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 3, 3, -12], ![-1, 2, -7, 1], ![-4, -1, -1, -5], ![1, -2, -2, -1]],
    ![![3, -3, -3, -12], ![2, 7, 1, 1], ![-1, 1, 4, -5], ![-2, 2, -1, -1]],
    ![![3, -3, 9, 0], ![-7, 1, 0, 3], ![-1, -5, 0, 3], ![-2, -1, 0, -3]],
    ![![9, 3, -3, 0], ![0, -7, 1, -3], ![0, -1, -5, -3], ![0, -2, -1, 3]],
    ![![9, 3, 3, 0], ![0, -7, -1, 3], ![0, -1, 5, 3], ![0, -2, 1, -3]],
    ![![3, 9, 3, 0], ![-1, 0, -7, 3], ![5, 0, -1, 3], ![1, 0, -2, -3]],
    ![![3, 3, 9, 0], ![-7, -1, 0, 3], ![-1, 5, 0, 3], ![-2, 1, 0, -3]],
    ![![3, 9, -3, 0], ![-1, 0, 7, 3], ![5, 0, 1, 3], ![1, 0, 2, -3]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate12RationalExample02ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 3, -3, 12], ![2, -1, 7, -1], ![-1, -4, 1, 5], ![-2, 1, 2, 1]],
    ![![9, 3, 3, 0], ![0, -1, -7, 3], ![0, 5, -1, 3], ![0, 1, -2, -3]],
    ![![3, -3, 3, 12], ![2, 7, -1, -1], ![-1, 1, -4, 5], ![-2, 2, 1, 1]],
    ![![3, 3, 3, 12], ![-1, 2, -7, -1], ![-4, -1, -1, 5], ![1, -2, -2, 1]],
    ![![3, 9, -3, 0], ![-7, 0, 1, 3], ![-1, 0, -5, 3], ![-2, 0, -1, -3]],
    ![![3, 3, -3, -12], ![2, -7, 1, 1], ![-1, -1, 4, -5], ![-2, -2, -1, -1]],
    ![![3, -3, 3, -12], ![-1, -2, -7, 1], ![-4, 1, -1, -5], ![1, 2, -2, -1]],
    ![![3, -3, -3, 12], ![2, 1, 7, -1], ![-1, 4, 1, 5], ![-2, -1, 2, 1]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate12RationalExample02ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 9, -3, 0], ![-1, 0, 7, -3], ![5, 0, 1, -3], ![1, 0, 2, 3]],
    ![![9, 3, -3, 0], ![0, -1, 7, -3], ![0, 5, 1, -3], ![0, 1, 2, 3]],
    ![![3, 3, 9, 0], ![-1, -7, 0, 3], ![5, -1, 0, 3], ![1, -2, 0, -3]],
    ![![3, -3, 9, 0], ![-1, 7, 0, 3], ![5, 1, 0, 3], ![1, 2, 0, -3]],
    ![![9, 3, 3, 0], ![0, -1, -7, -3], ![0, 5, -1, -3], ![0, 1, -2, 3]],
    ![![9, 3, 3, 0], ![0, -7, -1, -3], ![0, -1, 5, -3], ![0, -2, 1, 3]],
    ![![9, 3, -3, 0], ![0, -7, 1, 3], ![0, -1, -5, 3], ![0, -2, -1, -3]],
    ![![3, 9, 3, 0], ![-1, 0, -7, -3], ![5, 0, -1, -3], ![1, 0, -2, 3]]]

/-- The change-of-basis matrices at indices 32 through 39. -/
def candidate12RationalExample02ChangesPart04 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 3, 9, 0], ![-1, -7, 0, -3], ![5, -1, 0, -3], ![1, -2, 0, 3]],
    ![![3, 9, -3, 0], ![-7, 0, 1, -3], ![-1, 0, -5, -3], ![-2, 0, -1, 3]],
    ![![3, -3, 9, 0], ![-7, 1, 0, -3], ![-1, -5, 0, -3], ![-2, -1, 0, 3]],
    ![![9, 3, -3, 0], ![0, -1, 7, 3], ![0, 5, 1, 3], ![0, 1, 2, -3]],
    ![![3, -3, 9, 0], ![-1, 7, 0, -3], ![5, 1, 0, -3], ![1, 2, 0, 3]],
    ![![3, 9, 3, 0], ![-7, 0, -1, -3], ![-1, 0, 5, -3], ![-2, 0, 1, 3]],
    ![![3, 9, 3, 0], ![-7, 0, -1, 3], ![-1, 0, 5, 3], ![-2, 0, 1, -3]],
    ![![3, 3, 9, 0], ![-7, -1, 0, -3], ![-1, 5, 0, -3], ![-2, 1, 0, 3]]]

/-- The candidate 12 rational example 02 changes data used in the quadratic-form certificates. -/
def candidate12RationalExample02Changes (i : Fin 40) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate12RationalExample02ChangesPart00
      candidate12RationalExample02ChangesPart01)
    (Fin.append
      candidate12RationalExample02ChangesPart02
      (Fin.append
        candidate12RationalExample02ChangesPart03
        candidate12RationalExample02ChangesPart04))) i

theorem candidate12RationalExample02Changes_checked :
    ∀ i : Fin 40,
      scaledMatrixTransferCheck candidate12RationalExample02Matrix
          (threeSquaresPlusMatrix 2) (candidate12RationalExample02Changes i) 9 =
        true :=
  by decide +kernel

/-- The candidate 12 rational example 02 good data used in the quadratic-form certificates. -/
def candidate12RationalExample02Good (w : Fin 4) (t : ℤ) : Bool :=
  decide
    ((w.val, t % 9) ∈
      ([(0, 0), (0, 2), (0, 5), (0, 6), (0, 8), (1, 0), (1, 1), (1, 3), (1, 4), (1, 5),
          (1, 7), (1, 8), (2, 1), (2, 3), (2, 4), (2, 7), (3, 2), (3, 6)] :
        List (ℕ × ℤ)))

theorem candidate12RationalExample02Good_periodic (w : Fin 4) (t : ℤ) :
    candidate12RationalExample02Good w (t % 9) = candidate12RationalExample02Good w t :=
  by simp only [candidate12RationalExample02Good, Int.emod_emod]

/-- The finite residue data for candidate 12 rational example 02. -/
def candidate12RationalExample02Rows (r : Fin 72) : Fin 4 :=
  (#[0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 1, 2, 1, 0, 2, 0, 0,
          0, 0, 2, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 2, 3, 0, 2, 0, 0, 0, 0, 0,
          1, 0, 2, 2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0, 0, 2, 1] :
        Array (Fin 4)).getD
    r.val 0

theorem candidate12RationalExample02Rows_checked :
    rationalThreeSquaresTailRowCheck 2 18 candidate12RationalExample02Rows
        candidate12RationalExample02Good =
      true :=
  by decide +kernel

end Freely290
