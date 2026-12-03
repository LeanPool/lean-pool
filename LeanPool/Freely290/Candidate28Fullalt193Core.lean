/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.HeterogeneousRationalPeriodicTail
public import LeanPool.Freely290.RegularTernaryPeriodicExtra

/-! # Candidate 28 fullalt 193 core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 28 fullalt 193 computation. -/
def candidate28Fullalt193Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, 0, -3], ![0, 0, 5, -2], ![0, 0, 0, 10]]

/-- The integral matrix for the candidate 28 fullalt 193 piece 00 computation. -/
def candidate28Fullalt193Piece00Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -1, -2], ![0, 2, 0, -3], ![0, 0, 5, -2], ![0, 0, 0, 10]]

/-- The candidate 28 fullalt 193 piece 00 changes data used in the quadratic-form certificates. -/
def candidate28Fullalt193Piece00Changes (i : Fin 12) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![5, 0, 1, -7], ![0, 5, 4, -3], ![0, 0, -2, -6], ![0, 0, 2, -4]],
          ![![5, 0, 1, 7], ![0, 5, 4, 3], ![0, 0, -2, 6], ![0, 0, 2, 4]],
          ![![2, 3, 8, -7], ![-2, -3, 2, -3], ![1, -1, -1, -6], ![-1, 1, 1, -4]],
          ![![2, 3, 8, 7], ![-2, -3, 2, 3], ![1, -1, -1, 6], ![-1, 1, 1, 4]],
          ![![2, 3, -5, -7], ![-2, -3, -5, -3], ![1, -1, 0, -6], ![-1, 1, 0, -4]],
          ![![2, 3, -5, 7], ![-2, -3, -5, 3], ![1, -1, 0, 6], ![-1, 1, 0, 4]],
          ![![2, -3, 5, -7], ![-2, 3, 5, -3], ![1, 1, 0, -6], ![-1, -1, 0, -4]],
          ![![2, -3, 5, 7], ![-2, 3, 5, 3], ![1, 1, 0, 6], ![-1, -1, 0, 4]],
          ![![1, 7, 7, -2], ![3, -1, 1, -6], ![-1, 0, 3, -3], ![0, 1, 0, -5]],
          ![![1, 7, 7, 2], ![3, -1, 1, 6], ![-1, 0, 3, 3], ![0, 1, 0, 5]],
          ![![2, -3, -8, -7], ![-2, 3, -2, -3], ![1, 1, 1, -6], ![-1, -1, -1, -4]],
          ![![2, -3, -8, 7], ![-2, 3, -2, 3], ![1, 1, 1, 6], ![-1, -1, -1, 4]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate28Fullalt193Piece00Changes_checked :
    ∀ i : Fin 12,
      scaledMatrixTransferCheck candidate28Fullalt193Piece00Matrix
          (scaledTernaryPlusMatrix (oneTwoThreeCrossMatrix) 1 9)
          (candidate28Fullalt193Piece00Changes i) 5 =
        true :=
  by decide +kernel

/-- The candidate 28 fullalt 193 piece 00 good data used in the quadratic-form certificates. -/
def candidate28Fullalt193Piece00Good (w : Fin 3) (n : ℤ) : Bool :=
  decide ((w.val, n % 5) ∈ ([(1, 0), (1, 1), (1, 3), (2, 2), (2, 4)] : List (ℕ × ℤ)))

theorem candidate28Fullalt193Piece00Good_periodic (w : Fin 3) (n : ℤ) :
    candidate28Fullalt193Piece00Good w (n % 5) = candidate28Fullalt193Piece00Good w n :=
  by simp only [candidate28Fullalt193Piece00Good, Int.emod_emod]

end Freely290
