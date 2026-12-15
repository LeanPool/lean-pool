/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt191Core
public import LeanPool.Freely290.RationalPeriodicUnitResidueCover

/-! # Candidate 28 fullalt 191 cyclic unit normalization core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

/-- The candidate 28 fullalt 191 cyclic unit good 0 data used in the quadratic-form certificates.
-/
def candidate28Fullalt191CyclicUnitGood0 (n : ℤ) : Bool :=
  decide (n % 7 ∈ ([0] : List ℤ))

theorem candidate28Fullalt191CyclicUnitGood0_periodic (n : ℤ) :
    candidate28Fullalt191CyclicUnitGood0 (n % 7) =
      candidate28Fullalt191CyclicUnitGood0 n :=
  by simp only [candidate28Fullalt191CyclicUnitGood0, Int.emod_emod]

/-- The candidate 28 fullalt 191 cyclic unit good 1 data used in the quadratic-form certificates.
-/
def candidate28Fullalt191CyclicUnitGood1 (n : ℤ) : Bool :=
  decide (n % 7 ∈ ([0, 2, 3, 5] : List ℤ))

theorem candidate28Fullalt191CyclicUnitGood1_periodic (n : ℤ) :
    candidate28Fullalt191CyclicUnitGood1 (n % 7) =
      candidate28Fullalt191CyclicUnitGood1 n :=
  by simp only [candidate28Fullalt191CyclicUnitGood1, Int.emod_emod]

theorem candidate28Fullalt191CyclicUnitNormTransfer0 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 0 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood0 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer1 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 1 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer2 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 2 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((4 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer3 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 3 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((5 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer4 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 4 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((2 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer5 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 5 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((3 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer6 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 6 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((6 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer8 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 8 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer9 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 9 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((4 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer10 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 10 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((5 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt191CyclicUnitNormTransfer13 :
    ∀ r : Fin 7,
      candidate28Fullalt191Piece00Good 13 (r.val : ℤ) = true →
        candidate28Fullalt191CyclicUnitGood1 ((6 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

end Freely290
