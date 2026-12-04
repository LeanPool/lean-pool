/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularDiagonalPeriodic

/-! # Candidate 26 aux 14 rational 274 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 26 aux 14 rational 274 computation. -/
def candidate26Aux14Rational274Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -3], ![0, 2, -2, -1], ![0, 0, 5, 1], ![0, 0, 0, 14]]

/-- The integral matrix for the candidate 26 aux 14 rational 274 piece 00 computation. -/
def candidate26Aux14Rational274Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -3], ![0, 2, -2, -1], ![0, 0, 5, 1], ![0, 0, 0, 14]]

/-- The change-of-basis matrices at indices 0 through 7. -/
def candidate26Aux14Rational274Piece00ChangesPart00 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![4, 2, 14, -74], ![1, 6, 9, 42], ![3, -4, 5, 16], ![-2, -1, 4, -7]],
    ![![2, -9, -12, -69], ![-5, 6, -3, -42], ![-4, -4, 2, -16], ![-1, -1, -5, 7]],
    ![![5, 2, -13, -74], ![4, 6, -6, 42], ![1, -4, -7, 16], ![3, -1, 1, -7]],
    ![![4, 2, -14, -74], ![1, 6, -9, 42], ![3, -4, -5, 16], ![-2, -1, -4, -7]],
    ![![2, -9, 12, -69], ![-5, 6, 3, -42], ![-4, -4, -2, -16], ![-1, -1, 5, 7]],
    ![![5, 2, 13, 74], ![4, 6, 6, -42], ![1, -4, 7, -16], ![3, -1, -1, 7]],
    ![![4, 0, 18, -48], ![1, 11, -1, -23], ![3, 0, -3, -36], ![-2, 0, 2, -20]],
    ![![4, 0, -18, -48], ![1, 11, 1, -23], ![3, 0, 3, -36], ![-2, 0, -2, -20]]]

/-- The change-of-basis matrices at indices 8 through 15. -/
def candidate26Aux14Rational274Piece00ChangesPart01 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![11, 0, 3, -48], ![0, 11, -2, -23], ![0, 0, -6, -36], ![0, 0, 4, -20]],
    ![![4, -2, -14, 74], ![1, -6, -9, -42], ![3, 4, -5, -16], ![-2, 1, -4, 7]],
    ![![5, -2, 13, -74], ![4, -6, 6, 42], ![1, 4, 7, 16], ![3, 1, -1, -7]],
    ![![2, 5, -20, -17], ![-5, -7, -5, -29], ![-4, 1, -4, 23], ![-1, 3, -1, -19]],
    ![![11, 5, -7, 17], ![0, -7, -10, 29], ![0, 1, -8, -23], ![0, 3, -2, 19]],
    ![![11, 5, 7, 17], ![0, -7, 10, 29], ![0, 1, 8, -23], ![0, 3, 2, 19]],
    ![![2, -5, -20, 17], ![-5, 7, -5, 29], ![-4, -1, -4, -23], ![-1, -3, -1, 19]],
    ![![2, 9, -12, 69], ![-5, -6, -3, 42], ![-4, 4, 2, 16], ![-1, 1, -5, -7]]]

/-- The change-of-basis matrices at indices 16 through 23. -/
def candidate26Aux14Rational274Piece00ChangesPart02 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![2, 9, 12, 69], ![-5, -6, 3, 42], ![-4, 4, -2, 16], ![-1, 1, 5, -7]],
    ![![5, -2, -13, 74], ![4, -6, -6, -42], ![1, 4, -7, -16], ![3, 1, 1, 7]],
    ![![4, -2, 14, 74], ![1, -6, 9, -42], ![3, 4, 5, -16], ![-2, 1, 4, 7]],
    ![![2, 5, 20, -17], ![-5, -7, 5, -29], ![-4, 1, 4, 23], ![-1, 3, 1, -19]],
    ![![2, -5, 20, -17], ![-5, 7, 5, -29], ![-4, -1, 4, 23], ![-1, -3, 1, -19]],
    ![![11, 5, -7, -17], ![0, -7, -10, -29], ![0, 1, -8, 23], ![0, 3, -2, -19]],
    ![![2, 5, -20, 17], ![-5, -7, -5, 29], ![-4, 1, -4, -23], ![-1, 3, -1, 19]],
    ![![4, -2, 14, -74], ![1, -6, 9, 42], ![3, 4, 5, 16], ![-2, 1, 4, -7]]]

/-- The change-of-basis matrices at indices 24 through 31. -/
def candidate26Aux14Rational274Piece00ChangesPart03 : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![2, -5, -20, -17], ![-5, 7, -5, -29], ![-4, -1, -4, 23], ![-1, -3, -1, -19]],
    ![![11, 5, 7, -17], ![0, -7, 10, -29], ![0, 1, 8, 23], ![0, 3, 2, -19]],
    ![![5, -2, 13, 74], ![4, -6, 6, -42], ![1, 4, 7, -16], ![3, 1, -1, 7]],
    ![![4, -2, -14, -74], ![1, -6, -9, 42], ![3, 4, -5, 16], ![-2, 1, -4, -7]],
    ![![2, 9, -12, -69], ![-5, -6, -3, -42], ![-4, 4, 2, -16], ![-1, 1, -5, 7]],
    ![![2, 5, 20, 17], ![-5, -7, 5, 29], ![-4, 1, 4, -23], ![-1, 3, 1, 19]],
    ![![2, -5, 20, 17], ![-5, 7, 5, 29], ![-4, -1, 4, -23], ![-1, -3, 1, 19]],
    ![![2, 3, -12, 87], ![-2, 1, 10, 49], ![-3, -5, -1, 23], ![-2, 3, -2, 7]]]

/-- The change-of-basis matrices at indices 32 through 32. -/
def candidate26Aux14Rational274Piece00ChangesPart04 : Fin 1 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![2, -9, 12, 69], ![-5, 6, 3, 42], ![-4, -4, -2, 16], ![-1, -1, 5, -7]]]

/-- The candidate 26 aux 14 rational 274 piece 00 changes data used in the quadratic-form
certificates.
-/
def candidate26Aux14Rational274Piece00Changes (i : Fin 33) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  (Fin.append
    (Fin.append
      candidate26Aux14Rational274Piece00ChangesPart00
      candidate26Aux14Rational274Piece00ChangesPart01)
    (Fin.append
      candidate26Aux14Rational274Piece00ChangesPart02
      (Fin.append
        candidate26Aux14Rational274Piece00ChangesPart03
        candidate26Aux14Rational274Piece00ChangesPart04))) i

theorem candidate26Aux14Rational274Piece00Changes_checked :
    ∀ i : Fin 33,
      scaledMatrixTransferCheck candidate26Aux14Rational274Piece00Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneTwoThree) 1 78)
          (candidate26Aux14Rational274Piece00Changes i) 11 =
        true :=
  by decide +kernel

/-- The candidate 26 aux 14 rational 274 piece 00 good data used in the quadratic-form certificates.
-/
def candidate26Aux14Rational274Piece00Good (w : Fin 7) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 11) ∈
      ([(0, 2), (0, 6), (0, 7), (0, 8), (0, 10), (2, 0), (2, 5), (2, 9), (4, 3), (6, 1),
          (6, 4)] :
        List (ℕ × ℤ)))

theorem candidate26Aux14Rational274Piece00Good_periodic (w : Fin 7) (n : ℤ) :
    candidate26Aux14Rational274Piece00Good w (n % 11) =
      candidate26Aux14Rational274Piece00Good w n :=
  by simp only [candidate26Aux14Rational274Piece00Good, Int.emod_emod]

end Freely290
