/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt193Core
public import LeanPool.Freely290.RationalPeriodicUnitResidueCover

/-! # Candidate 28 fullalt 193 cyclic unit normalization core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

/-- The candidate 28 fullalt 193 cyclic unit good 1 data used in the quadratic-form certificates.
-/
def candidate28Fullalt193CyclicUnitGood1 (n : ℤ) : Bool :=
  decide (n % 5 ∈ ([0, 1, 3] : List ℤ))

theorem candidate28Fullalt193CyclicUnitGood1_periodic (n : ℤ) :
    candidate28Fullalt193CyclicUnitGood1 (n % 5) =
      candidate28Fullalt193CyclicUnitGood1 n :=
  by simp only [candidate28Fullalt193CyclicUnitGood1, Int.emod_emod]

theorem candidate28Fullalt193CyclicUnitNormTransfer1 :
    ∀ r : Fin 5,
      candidate28Fullalt193Piece00Good 1 (r.val : ℤ) = true →
        candidate28Fullalt193CyclicUnitGood1 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt193CyclicUnitNormTransfer2 :
    ∀ r : Fin 5,
      candidate28Fullalt193Piece00Good 2 (r.val : ℤ) = true →
        candidate28Fullalt193CyclicUnitGood1 ((3 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

end Freely290
