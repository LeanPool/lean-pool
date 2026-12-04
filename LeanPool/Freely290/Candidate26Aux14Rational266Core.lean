/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularDiagonalPeriodic

/-! # Candidate 26 aux 14 rational 266 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 26 aux 14 rational 266 computation. -/
def candidate26Aux14Rational266Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -3], ![0, 2, -2, -2], ![0, 0, 5, 2], ![0, 0, 0, 14]]

/-- The integral matrix for the candidate 26 aux 14 rational 266 piece 00 computation. -/
def candidate26Aux14Rational266Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -3], ![0, 2, -2, -2], ![0, 0, 5, 2], ![0, 0, 0, 14]]

/-- The candidate 26 aux 14 rational 266 piece 00 changes data used in the quadratic-form
certificates.
-/
def candidate26Aux14Rational266Piece00Changes (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 4, 0, -25], ![0, 0, 4, -16], ![-1, 0, 0, -23], ![1, 0, 0, -9]],
          ![![1, 4, 0, 25], ![0, 0, 4, 16], ![-1, 0, 0, 23], ![1, 0, 0, 9]],
          ![![4, 1, 0, -25], ![0, 0, 4, -16], ![0, -1, 0, -23], ![0, 1, 0, -9]],
          ![![4, 1, 0, 25], ![0, 0, 4, 16], ![0, -1, 0, 23], ![0, 1, 0, 9]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate26Aux14Rational266Piece00Changes_checked :
    ∀ i : Fin 4,
      scaledMatrixTransferCheck candidate26Aux14Rational266Piece00Matrix
          (scaledTernaryPlusMatrix (regularDiagonalMatrix .oneOneTwo) 1 191)
          (candidate26Aux14Rational266Piece00Changes i) 4 =
        true :=
  by decide +kernel

/-- The candidate 26 aux 14 rational 266 piece 00 good data used in the quadratic-form certificates.
-/
def candidate26Aux14Rational266Piece00Good (w : Fin 2) (n : ℤ) : Bool :=
  decide ((w.val, n % 4) ∈ ([(1, 2)] : List (ℕ × ℤ)))

theorem candidate26Aux14Rational266Piece00Good_periodic (w : Fin 2) (n : ℤ) :
    candidate26Aux14Rational266Piece00Good w (n % 4) =
      candidate26Aux14Rational266Piece00Good w n :=
  by simp only [candidate26Aux14Rational266Piece00Good, Int.emod_emod]

end Freely290
