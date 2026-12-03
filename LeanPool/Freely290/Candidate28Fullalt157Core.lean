/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularTernaryPeriodicExtra

/-! # Candidate 28 fullalt 157 core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 28 fullalt 157 computation. -/
def candidate28Fullalt157Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, 0, -2], ![0, 0, 5, -6], ![0, 0, 0, 10]]

/-- The integral matrix for the candidate 28 fullalt 157 piece 00 computation. -/
def candidate28Fullalt157Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, 0, -2], ![0, 0, 5, -6], ![0, 0, 0, 10]]

/-- The candidate 28 fullalt 157 piece 00 changes data used in the quadratic-form certificates. -/
def candidate28Fullalt157Piece00Changes (i : Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![0, 2, 2, -34], ![3, 2, 2, 2], ![0, 2, -1, -1], ![0, 1, 1, 4]],
          ![![2, 2, 1, -41], ![-1, 2, -2, -2], ![2, 2, 1, 1], ![1, 1, -1, -4]],
          ![![2, 0, 1, -41], ![-1, -3, 1, -2], ![2, 0, 1, 1], ![1, 0, 2, -4]],
          ![![0, 2, 2, 34], ![3, 2, 2, -2], ![0, 2, -1, 1], ![0, 1, 1, -4]],
          ![![2, 2, 1, 41], ![-1, 2, -2, 2], ![2, 2, 1, -1], ![1, 1, -1, 4]],
          ![![2, 0, 1, 41], ![-1, -3, 1, 2], ![2, 0, 1, -1], ![1, 0, 2, 4]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate28Fullalt157Piece00Changes_checked :
    ∀ i : Fin 6,
      scaledMatrixTransferCheck candidate28Fullalt157Piece00Matrix
          (scaledTernaryPlusMatrix (twoTwoThreeMatrix) 1 175)
          (candidate28Fullalt157Piece00Changes i) 3 =
        true :=
  by decide +kernel

/-- The candidate 28 fullalt 157 piece 00 good data used in the quadratic-form certificates. -/
def candidate28Fullalt157Piece00Good (w : Fin 4) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 3) ∈ ([(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (3, 1)] : List (ℕ × ℤ)))

theorem candidate28Fullalt157Piece00Good_periodic (w : Fin 4) (n : ℤ) :
    candidate28Fullalt157Piece00Good w (n % 3) = candidate28Fullalt157Piece00Good w n :=
  by simp only [candidate28Fullalt157Piece00Good, Int.emod_emod]

end Freely290
