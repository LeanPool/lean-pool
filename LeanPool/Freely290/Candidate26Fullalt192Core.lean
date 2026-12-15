/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.OneTwoThreePeriodicDepth

/-! # Candidate 26 fullalt 192 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 26 fullalt 192 computation. -/
def candidate26Fullalt192Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, 0], ![0, 2, -2, -2], ![0, 0, 5, -4], ![0, 0, 0, 10]]

/-- The integral matrix for the candidate 26 fullalt 192 piece 00 computation. -/
def candidate26Fullalt192Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, 0], ![0, 2, -2, -2], ![0, 0, 5, -4], ![0, 0, 0, 10]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate26Fullalt192Piece00ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 4, 13, -108], ![0, -11, 0, -55], ![5, -2, -1, -34], ![2, -3, 4, 15]],
    ![![5, -6, 13, -74], ![0, -11, 0, 55], ![-2, -2, 8, 34], ![-3, -3, 1, -15]],
    ![![5, -4, 17, 4], ![-6, -4, 6, -62], ![-1, -8, 1, 8], ![1, -3, -1, -41]],
    ![![6, 4, -8, -108], ![0, -11, 0, -55], ![-3, -2, -7, -34], ![1, -3, -5, 15]],
    ![![6, 4, 8, 108], ![0, -11, 0, 55], ![-3, -2, 7, 34], ![1, -3, 5, -15]],
    ![![11, 0, 5, -4], ![0, 11, 6, -29], ![0, 0, 10, -8], ![0, 0, 2, -50]],
    ![![5, -4, -17, -4], ![-6, -4, -6, 62], ![-1, -8, -1, -8], ![1, -3, 1, 41]],
    ![![5, -6, -13, -74], ![0, -11, 0, 55], ![-2, -2, -8, 34], ![-3, -3, -1, -15]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate26Fullalt192Piece00ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![5, 4, 17, 4], ![-6, 4, 6, -62], ![-1, 8, 1, 8], ![1, 3, -1, -41]],
    ![![3, 0, -19, -4], ![-3, 11, -3, -29], ![-5, 0, -5, -8], ![-1, 0, -1, -50]],
    ![![11, 4, 1, -4], ![0, 4, 12, 62], ![0, 8, 2, -8], ![0, 3, -2, 41]],
    ![![5, 6, -13, -74], ![0, 11, 0, 55], ![-2, 2, -8, 34], ![-3, 3, -1, -15]],
    ![![11, 4, -1, 4], ![0, 4, -12, -62], ![0, 8, -2, 8], ![0, 3, 2, -41]],
    ![![1, 4, -13, -108], ![0, -11, 0, -55], ![5, -2, 1, -34], ![2, -3, -4, 15]],
    ![![5, 4, -17, -4], ![-6, 4, -6, 62], ![-1, 8, -1, -8], ![1, 3, 1, 41]],
    ![![3, 0, 19, 4], ![-3, 11, 3, 29], ![-5, 0, 5, 8], ![-1, 0, 1, 50]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate26Fullalt192Piece00ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, -4, 13, -108], ![0, 11, 0, -55], ![5, 2, -1, -34], ![2, 3, 4, 15]],
    ![![6, -4, -8, -108], ![0, 11, 0, -55], ![-3, 2, -7, -34], ![1, 3, -5, 15]],
    ![![6, -4, 8, 108], ![0, 11, 0, 55], ![-3, 2, 7, 34], ![1, 3, 5, -15]],
    ![![1, -4, 13, 108], ![0, 11, 0, 55], ![5, 2, -1, 34], ![2, 3, 4, -15]],
    ![![6, -4, 8, -108], ![0, 11, 0, -55], ![-3, 2, 7, -34], ![1, 3, 5, 15]],
    ![![1, -4, -13, -108], ![0, 11, 0, -55], ![5, 2, 1, -34], ![2, 3, -4, 15]],
    ![![5, -6, -13, 74], ![0, -11, 0, -55], ![-2, -2, -8, -34], ![-3, -3, -1, 15]],
    ![![3, 0, -19, 4], ![-3, 11, -3, 29], ![-5, 0, -5, 8], ![-1, 0, -1, 50]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate26Fullalt192Piece00ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![11, 4, 1, 4], ![0, 4, 12, -62], ![0, 8, 2, 8], ![0, 3, -2, -41]],
    ![![5, -4, -17, 4], ![-6, -4, -6, -62], ![-1, -8, -1, 8], ![1, -3, 1, -41]],
    ![![1, -4, -13, 108], ![0, 11, 0, 55], ![5, 2, 1, 34], ![2, 3, -4, -15]],
    ![![5, 6, 13, 74], ![0, 11, 0, -55], ![-2, 2, 8, -34], ![-3, 3, 1, 15]],
    ![![11, 0, 5, 4], ![0, 11, 6, 29], ![0, 0, 10, 8], ![0, 0, 2, 50]],
    ![![5, -4, 17, -4], ![-6, -4, 6, 62], ![-1, -8, 1, -8], ![1, -3, -1, 41]],
    ![![6, -4, -8, 108], ![0, 11, 0, 55], ![-3, 2, -7, 34], ![1, 3, -5, -15]],
    ![![6, 4, -8, 108], ![0, -11, 0, 55], ![-3, -2, -7, 34], ![1, -3, -5, -15]]]

/-- The change-of-basis matrices at indices 32 through 34. -/
def candidate26Fullalt192Piece00ChangesPart04 : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![3, 0, 19, -4], ![-3, 11, 3, -29], ![-5, 0, 5, -8], ![-1, 0, 1, -50]],
    ![![5, 6, -13, 74], ![0, 11, 0, -55], ![-2, 2, -8, -34], ![-3, 3, -1, 15]],
    ![![11, 4, -1, -4], ![0, 4, -12, 62], ![0, 8, -2, -8], ![0, 3, 2, 41]]]

/-- The candidate 26 fullalt 192 piece 00 changes data used in the quadratic-form certificates. -/
def candidate26Fullalt192Piece00Changes (i : Fin 35) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate26Fullalt192Piece00ChangesPart00
      candidate26Fullalt192Piece00ChangesPart01)
    (Fin.append
      candidate26Fullalt192Piece00ChangesPart02
      (Fin.append
        candidate26Fullalt192Piece00ChangesPart03
        candidate26Fullalt192Piece00ChangesPart04))) i

theorem candidate26Fullalt192Piece00Changes_checked :
    ∀ i : Fin 35,
      scaledMatrixTransferCheck candidate26Fullalt192Piece00Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneTwoThree) 1 182)
          (candidate26Fullalt192Piece00Changes i) 11 =
        true :=
  by decide +kernel

/-- The candidate 26 fullalt 192 piece 00 good data used in the quadratic-form certificates. -/
def candidate26Fullalt192Piece00Good (w : Fin 5) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 11) ∈
      ([(0, 0), (0, 2), (0, 6), (0, 7), (0, 8), (0, 10), (1, 0), (1, 1), (1, 4), (1, 8),
          (1, 9), (1, 10), (2, 3), (2, 4), (2, 5), (2, 7), (3, 2), (3, 3), (3, 6), (3, 9),
          (4, 1), (4, 5)] :
        List (ℕ × ℤ)))

theorem candidate26Fullalt192Piece00Good_periodic (w : Fin 5) (n : ℤ) :
    candidate26Fullalt192Piece00Good w (n % 11) = candidate26Fullalt192Piece00Good w n :=
  by simp only [candidate26Fullalt192Piece00Good, Int.emod_emod]

end Freely290
