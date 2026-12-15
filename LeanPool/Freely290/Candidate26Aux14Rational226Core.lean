/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularTernaryNeighborPeriodicExtra

/-! # Candidate 26 aux 14 rational 226 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 26 aux 14 rational 226 computation. -/
def candidate26Aux14Rational226Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, -2, -4], ![0, 0, 5, -2], ![0, 0, 0, 14]]

/-- The integral matrix for the candidate 26 aux 14 rational 226 piece 00 computation. -/
def candidate26Aux14Rational226Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, -2, -4], ![0, 0, 5, -2], ![0, 0, 0, 14]]

/-- The candidate 26 aux 14 rational 226 piece 00 changes data used in the quadratic-form
certificates.
-/
def candidate26Aux14Rational226Piece00Changes (i : Fin 1) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![2, 0, -2, -32], ![0, 2, 1, -32], ![0, 0, 0, -44], ![0, 0, 1, -10]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate26Aux14Rational226Piece00Changes_checked :
    ∀ i : Fin 1,
      scaledMatrixTransferCheck candidate26Aux14Rational226Piece00Matrix
          (scaledTernaryPlusMatrix (oneTwoThreeNeighborElevenMatrix) 1 1782)
          (candidate26Aux14Rational226Piece00Changes i) 2 =
        true :=
  by decide +kernel

/-- The candidate 26 aux 14 rational 226 piece 00 good data used in the quadratic-form certificates.
-/
def candidate26Aux14Rational226Piece00Good (w : Fin 1) (n : ℤ) : Bool :=
  decide ((w.val, n % 2) ∈ ([(0, 0)] : List (ℕ × ℤ)))

theorem candidate26Aux14Rational226Piece00Good_periodic (w : Fin 1) (n : ℤ) :
    candidate26Aux14Rational226Piece00Good w (n % 2) =
      candidate26Aux14Rational226Piece00Good w n :=
  by simp only [candidate26Aux14Rational226Piece00Good, Int.emod_emod]

end Freely290
