/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularDiagonalPeriodic

/-! # Candidate 28 rational 118 core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 28 rational 118 computation. -/
def candidate28Rational118Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -1], ![0, 2, 0, -1], ![0, 0, 5, -3], ![0, 0, 0, 10]]

/-- The integral matrix for the candidate 28 rational 118 piece 00 computation. -/
def candidate28Rational118Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -1], ![0, 2, 0, -1], ![0, 0, 5, -3], ![0, 0, 0, 10]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate28Rational118Piece00ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 3, 7, -221], ![2, 6, -8, -2], ![1, 3, 7, 21], ![-3, 2, 1, -8]],
    ![![1, 2, -5, -234], ![3, 6, 7, 2], ![-4, 3, -2, -21], ![1, 2, -5, 8]],
    ![![3, 11, 1, -39], ![-2, 0, -8, -128], ![5, 0, -2, -21], ![1, 0, 4, -57]],
    ![![3, -5, 17, -39], ![-2, -4, -4, -128], ![5, -1, -1, -21], ![1, 2, 2, -57]],
    ![![2, 2, 4, -234], ![-5, 6, 1, 2], ![3, 3, -5, -21], ![2, 2, 4, 8]],
    ![![2, -3, -1, 234], ![6, 2, 8, -2], ![3, 1, -7, 21], ![2, -3, -1, -8]],
    ![![1, -2, -5, 234], ![3, -6, 7, -2], ![-4, -3, -2, 21], ![1, -2, -5, -8]],
    ![![3, -5, -17, 39], ![-2, -4, 4, 128], ![5, -1, 1, 21], ![1, 2, -2, 57]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate28Rational118Piece00ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, -3, 7, 221], ![2, -6, -8, 2], ![1, -3, 7, -21], ![-3, -2, 1, 8]],
    ![![2, -2, 4, -234], ![-5, -6, 1, 2], ![3, -3, -5, -21], ![2, -2, 4, 8]],
    ![![3, 5, 17, -39], ![-2, 4, -4, -128], ![5, 1, -1, -21], ![1, -2, 2, -57]],
    ![![5, 3, 17, -39], ![4, -2, -4, -128], ![1, 5, -1, -21], ![-2, 1, 2, -57]],
    ![![2, 3, -1, 234], ![6, -2, 8, -2], ![3, -1, -7, 21], ![2, 3, -1, -8]],
    ![![3, 11, -1, -39], ![-2, 0, 8, -128], ![5, 0, 2, -21], ![1, 0, -4, -57]],
    ![![5, -3, -17, -39], ![4, 2, 4, -128], ![1, -5, 1, -21], ![-2, -1, -2, -57]],
    ![![3, 5, -17, 39], ![-2, 4, 4, 128], ![5, 1, 1, 21], ![1, -2, -2, 57]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate28Rational118Piece00ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![5, -3, 17, -39], ![4, 2, -4, -128], ![1, -5, -1, -21], ![-2, -1, 2, -57]],
    ![![2, -1, -5, -234], ![6, -3, 7, 2], ![3, 4, -2, -21], ![2, -1, -5, 8]],
    ![![2, -1, 5, 234], ![6, -3, -7, -2], ![3, 4, 2, 21], ![2, -1, 5, -8]],
    ![![5, 3, -17, 39], ![4, -2, 4, 128], ![1, 5, 1, 21], ![-2, 1, -2, 57]],
    ![![2, 3, -1, -234], ![6, -2, 8, 2], ![3, -1, -7, -21], ![2, 3, -1, 8]],
    ![![2, 2, 4, 234], ![-5, 6, 1, -2], ![3, 3, -5, 21], ![2, 2, 4, -8]],
    ![![2, -3, 1, -234], ![6, 2, -8, 2], ![3, 1, 7, -21], ![2, -3, 1, 8]],
    ![![2, 1, -5, 234], ![6, 3, 7, -2], ![3, -4, -2, 21], ![2, 1, -5, -8]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate28Rational118Piece00ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![2, -2, -4, 234], ![-5, -6, -1, -2], ![3, -3, 5, 21], ![2, -2, -4, -8]],
    ![![2, 2, -4, -234], ![-5, 6, -1, 2], ![3, 3, 5, -21], ![2, 2, -4, 8]],
    ![![5, -3, 17, 39], ![4, 2, -4, 128], ![1, -5, -1, 21], ![-2, -1, 2, 57]],
    ![![1, 3, -7, 221], ![2, 6, 8, 2], ![1, 3, -7, -21], ![-3, 2, -1, 8]],
    ![![5, 3, 17, 39], ![4, -2, -4, 128], ![1, 5, -1, 21], ![-2, 1, 2, 57]],
    ![![2, -3, 1, 234], ![6, 2, -8, -2], ![3, 1, 7, 21], ![2, -3, 1, -8]],
    ![![2, -1, 5, -234], ![6, -3, -7, 2], ![3, 4, 2, -21], ![2, -1, 5, 8]],
    ![![1, -3, -7, -221], ![2, -6, 8, -2], ![1, -3, -7, 21], ![-3, -2, -1, -8]]]

/-- The change-of-basis matrices at indices 32 through 34. -/
def candidate28Rational118Piece00ChangesPart04 : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 2, -5, 234], ![3, 6, 7, -2], ![-4, 3, -2, 21], ![1, 2, -5, -8]],
    ![![1, -2, -5, -234], ![3, -6, 7, 2], ![-4, -3, -2, -21], ![1, -2, -5, 8]],
    ![![2, -2, -4, -234], ![-5, -6, -1, 2], ![3, -3, 5, -21], ![2, -2, -4, 8]]]

/-- The candidate 28 rational 118 piece 00 changes data used in the quadratic-form certificates.
-/
def candidate28Rational118Piece00Changes (i : Fin 35) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate28Rational118Piece00ChangesPart00
      candidate28Rational118Piece00ChangesPart01)
    (Fin.append
      candidate28Rational118Piece00ChangesPart02
      (Fin.append
        candidate28Rational118Piece00ChangesPart03
        candidate28Rational118Piece00ChangesPart04))) i

theorem candidate28Rational118Piece00Changes_checked :
    ∀ i : Fin 35,
      scaledMatrixTransferCheck candidate28Rational118Piece00Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneThree) 1 455)
          (candidate28Rational118Piece00Changes i) 11 =
        true :=
  by decide +kernel

/-- The candidate 28 rational 118 piece 00 good data used in the quadratic-form certificates. -/
def candidate28Rational118Piece00Good (w : Fin 7) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 11) ∈
      ([(0, 0), (0, 2), (0, 6), (0, 7), (0, 8), (0, 10), (1, 0), (1, 1), (1, 2), (1, 5),
          (1, 9), (1, 10), (2, 3), (2, 4), (2, 7), (2, 8), (2, 9), (3, 1), (3, 4), (3, 9),
          (4, 3), (4, 5), (4, 6), (6, 3), (6, 5)] :
        List (ℕ × ℤ)))

theorem candidate28Rational118Piece00Good_periodic (w : Fin 7) (n : ℤ) :
    candidate28Rational118Piece00Good w (n % 11) =
      candidate28Rational118Piece00Good w n :=
  by simp only [candidate28Rational118Piece00Good, Int.emod_emod]

end Freely290
