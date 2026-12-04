/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularTernaryNeighborPeriodic

/-! # Candidate 26 aux 14 rational 295 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 26 aux 14 rational 295 computation. -/
def candidate26Aux14Rational295Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, -2, -1], ![0, 0, 5, -1], ![0, 0, 0, 14]]

/-- The integral matrix for the candidate 26 aux 14 rational 295 piece 00 computation. -/
def candidate26Aux14Rational295Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, -2, -1], ![0, 0, 5, -1], ![0, 0, 0, 14]]

/-- The candidate 26 aux 14 rational 295 piece 00 changes data used in the quadratic-form
certificates.
-/
def candidate26Aux14Rational295Piece00Changes (i : Fin 30) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![3, 3, 3, -114], ![0, 0, -9, -54], ![1, 4, -5, -5], ![-2, 1, 1, -17]],
          ![![3, -3, -6, -114], ![0, 0, 9, -54], ![4, -1, 1, -5], ![1, 2, -2, -17]],
          ![![3, 3, -9, 114], ![0, 0, 9, 54], ![1, 4, 0, 5], ![-2, 1, 0, 17]],
          ![![3, -3, 6, 114], ![0, 0, -9, 54], ![4, -1, -4, 5], ![1, 2, -1, 17]],
          ![![3, -3, 6, -114], ![0, 0, -9, -54], ![1, -4, -1, -5], ![-2, -1, 2, -17]],
          ![![3, 3, 3, 114], ![0, 0, -9, 54], ![4, 1, -5, 5], ![1, -2, 1, 17]],
          ![![3, -3, -6, 114], ![0, 0, 9, 54], ![1, -4, 4, 5], ![-2, -1, 1, 17]],
          ![![3, 3, -9, -114], ![0, 0, 9, -54], ![4, 1, 0, -5], ![1, -2, 0, -17]],
          ![![3, 9, -3, -12], ![0, 0, 9, 54], ![4, 0, -1, 26], ![1, 0, 2, -25]],
          ![![3, 9, -9, -12], ![0, 0, -9, 54], ![4, 0, -3, 26], ![1, 0, -3, -25]],
          ![![3, 3, 6, -96], ![0, 0, 9, 54], ![1, 4, -1, 19], ![-2, 1, 2, -11]],
          ![![3, 3, 6, -96], ![0, 0, 9, 54], ![4, 1, -1, 19], ![1, -2, 2, -11]],
          ![![3, 3, -12, 96], ![0, 0, -9, -54], ![4, 1, -4, -19], ![1, -2, -1, 11]],
          ![![0, 0, 3, -138], ![3, 6, -3, -9], ![-3, 3, 1, -16], ![0, 0, 4, -4]],
          ![![0, 0, -3, -138], ![3, -6, 0, -9], ![-3, -3, 2, -16], ![0, 0, -4, -4]],
          ![![0, 6, 3, -96], ![3, -3, -3, -72], ![-3, -1, 1, -44], ![0, -1, 4, -11]],
          ![![0, 6, -9, -96], ![3, -3, 3, -72], ![-3, -1, 3, -44], ![0, -1, -3, -11]],
          ![![0, 6, 3, -96], ![3, 3, 3, 54], ![-3, 2, 4, 19], ![0, -1, 4, -11]],
          ![![0, 6, -9, -96], ![3, 3, -9, 54], ![-3, 2, -3, 19], ![0, -1, -3, -11]],
          ![![3, 3, -12, -96], ![0, 0, -9, 54], ![1, 4, -4, 19], ![-2, 1, -1, -11]],
          ![![3, -3, -9, -96], ![0, 0, -9, 54], ![1, -4, 0, 19], ![-2, -1, 0, -11]],
          ![![3, -3, 9, -96], ![0, 0, 9, 54], ![1, -4, 3, 19], ![-2, -1, 3, -11]],
          ![![4, 7, 3, -9], ![-5, 4, 0, -33], ![-1, 3, -2, 44], ![-1, 0, 4, 11]],
          ![![4, 7, -14, -9], ![-5, 4, 1, -33], ![-1, 3, 0, 44], ![-1, 0, -3, 11]],
          ![![3, 9, -3, 12], ![0, 0, 9, -54], ![4, 0, -1, -26], ![1, 0, 2, 25]],
          ![![9, 3, -3, -12], ![0, 0, 9, 54], ![0, 4, -1, 26], ![0, 1, 2, -25]],
          ![![9, 3, -9, 12], ![0, 0, -9, -54], ![0, 4, -3, -26], ![0, 1, -3, 25]],
          ![![3, 9, -9, 12], ![0, 0, -9, -54], ![4, 0, -3, -26], ![1, 0, -3, 25]],
          ![![9, 3, -3, 12], ![0, 0, 9, -54], ![0, 4, -1, -26], ![0, 1, 2, 25]],
          ![![9, 3, -9, -12], ![0, 0, -9, 54], ![0, 4, -3, 26], ![0, 1, -3, -25]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate26Aux14Rational295Piece00Changes_checked :
    ∀ i : Fin 30,
      scaledMatrixTransferCheck candidate26Aux14Rational295Piece00Matrix
          (scaledTernaryPlusMatrix (oneOneFiveNeighborMatrix) 1 210)
          (candidate26Aux14Rational295Piece00Changes i) 9 =
        true :=
  by decide +kernel

/-- The candidate 26 aux 14 rational 295 piece 00 good data used in the quadratic-form certificates.
-/
def candidate26Aux14Rational295Piece00Good (w : Fin 9) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 9) ∈
      ([(0, 2), (0, 3), (0, 5), (0, 6), (0, 8), (4, 1), (4, 7), (8, 4)] : List (ℕ × ℤ)))

theorem candidate26Aux14Rational295Piece00Good_periodic (w : Fin 9) (n : ℤ) :
    candidate26Aux14Rational295Piece00Good w (n % 9) =
      candidate26Aux14Rational295Piece00Good w n :=
  by simp only [candidate26Aux14Rational295Piece00Good, Int.emod_emod]

end Freely290
