/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularTernaryPeriodicExtra

/-! # Candidate 26 aux 14 rational 313 core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 26 aux 14 rational 313 computation. -/
def candidate26Aux14Rational313Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -1], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 14]]

/-- The integral matrix for the candidate 26 aux 14 rational 313 piece 00 computation. -/
def candidate26Aux14Rational313Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -1], ![0, 2, -2, -2], ![0, 0, 5, 1], ![0, 0, 0, 14]]

/-- The candidate 26 aux 14 rational 313 piece 00 changes data used in the quadratic-form
certificates.
-/
def candidate26Aux14Rational313Piece00Changes (i : Fin 10) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![7, 6, 2, -27], ![2, 6, 12, 18], ![-2, 4, 8, -8], ![1, -2, 6, -1]],
          ![![7, 6, -2, -27], ![2, 6, -12, 18], ![-2, 4, -8, -8], ![1, -2, -6, -1]],
          ![![7, -6, 2, -27], ![2, -6, 12, 18], ![-2, -4, 8, -8], ![1, 2, 6, -1]],
          ![![7, -6, -2, -27], ![2, -6, -12, 18], ![-2, -4, -8, -8], ![1, 2, -6, -1]],
          ![![10, 0, 8, 0], ![0, 10, 8, 0], ![0, 0, 12, -10], ![0, 0, 4, 10]],
          ![![10, 4, 0, 0], ![0, 4, 20, 0], ![0, 6, 0, -10], ![0, 2, 0, 10]],
          ![![7, 6, 2, 27], ![2, 6, 12, -18], ![-2, 4, 8, 8], ![1, -2, 6, 1]],
          ![![7, 6, -2, 27], ![2, 6, -12, -18], ![-2, 4, -8, 8], ![1, -2, -6, 1]],
          ![![7, -6, 2, 27], ![2, -6, 12, -18], ![-2, -4, 8, 8], ![1, 2, 6, 1]],
          ![![7, -6, -2, 27], ![2, -6, -12, -18], ![-2, -4, -8, 8], ![1, 2, -6, 1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate26Aux14Rational313Piece00Changes_checked :
    ∀ i : Fin 10,
      scaledMatrixTransferCheck candidate26Aux14Rational313Piece00Matrix
          (scaledTernaryPlusMatrix (oneTwoEightMatrix) 1 18)
          (candidate26Aux14Rational313Piece00Changes i) 10 =
        true :=
  by decide +kernel

/-- The candidate 26 aux 14 rational 313 piece 00 good data used in the quadratic-form certificates.
-/
def candidate26Aux14Rational313Piece00Good (w : Fin 3) (n : ℤ) : Bool :=
  decide ((w.val, n % 10) ∈ ([(0, 4), (0, 6), (2, 0), (2, 2), (2, 8)] : List (ℕ × ℤ)))

theorem candidate26Aux14Rational313Piece00Good_periodic (w : Fin 3) (n : ℤ) :
    candidate26Aux14Rational313Piece00Good w (n % 10) =
      candidate26Aux14Rational313Piece00Good w n :=
  by simp only [candidate26Aux14Rational313Piece00Good, Int.emod_emod]

end Freely290
