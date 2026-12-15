/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt228Core
public import LeanPool.Freely290.RationalPeriodicUnitResidueCover

/-! # Candidate 28 fullalt 228 cyclic unit normalization core

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

/-- The candidate 28 fullalt 228 cyclic unit good 0 data used in the quadratic-form certificates.
-/
def candidate28Fullalt228CyclicUnitGood0 (n : ℤ) : Bool :=
  decide (n % 1 ∈ ([0] : List ℤ))

theorem candidate28Fullalt228CyclicUnitGood0_periodic (n : ℤ) :
    candidate28Fullalt228CyclicUnitGood0 (n % 1) =
      candidate28Fullalt228CyclicUnitGood0 n :=
  by simp only [candidate28Fullalt228CyclicUnitGood0, Int.emod_emod]

theorem candidate28Fullalt228CyclicUnitNormTransfer0 :
    ∀ r : Fin 1,
      candidate28Fullalt228Piece00Good 0 (r.val : ℤ) = true →
        candidate28Fullalt228CyclicUnitGood0 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt228CyclicUnitNormTransfer1 :
    ∀ r : Fin 1,
      candidate28Fullalt228Piece00Good 1 (r.val : ℤ) = true →
        candidate28Fullalt228CyclicUnitGood0 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt228CyclicUnitNormTransfer2 :
    ∀ r : Fin 1,
      candidate28Fullalt228Piece00Good 2 (r.val : ℤ) = true →
        candidate28Fullalt228CyclicUnitGood0 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate28Fullalt228CyclicUnitNormTransfer3 :
    ∀ r : Fin 1,
      candidate28Fullalt228Piece00Good 3 (r.val : ℤ) = true →
        candidate28Fullalt228CyclicUnitGood0 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

end Freely290
