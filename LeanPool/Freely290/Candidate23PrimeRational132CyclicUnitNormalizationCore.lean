/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23PrimeRational132Core
public import LeanPool.Freely290.RationalPeriodicUnitResidueCover

/-! # Candidate 23 prime rational 132 cyclic unit normalization core

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section

namespace Freely290

/-- The candidate 23 prime rational 132 cyclic unit good 0 data used in the quadratic-form
certificates.
-/
def candidate23PrimeRational132CyclicUnitGood0 (n : ℤ) : Bool :=
  decide (n % 5 ∈ ([0, 1, 4] : List ℤ))

theorem candidate23PrimeRational132CyclicUnitGood0_periodic (n : ℤ) :
    candidate23PrimeRational132CyclicUnitGood0 (n % 5) =
      candidate23PrimeRational132CyclicUnitGood0 n :=
  by simp only [candidate23PrimeRational132CyclicUnitGood0, Int.emod_emod]

/-- The candidate 23 prime rational 132 cyclic unit good 1 data used in the quadratic-form
certificates.
-/
def candidate23PrimeRational132CyclicUnitGood1 (n : ℤ) : Bool :=
  decide (n % 5 ∈ ([0, 1, 2, 3] : List ℤ))

theorem candidate23PrimeRational132CyclicUnitGood1_periodic (n : ℤ) :
    candidate23PrimeRational132CyclicUnitGood1 (n % 5) =
      candidate23PrimeRational132CyclicUnitGood1 n :=
  by simp only [candidate23PrimeRational132CyclicUnitGood1, Int.emod_emod]

theorem candidate23PrimeRational132CyclicUnitNormTransfer0 :
    ∀ r : Fin 5,
      candidate23PrimeRational132Piece00Good 0 (r.val : ℤ) = true →
        candidate23PrimeRational132CyclicUnitGood0 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate23PrimeRational132CyclicUnitNormTransfer1 :
    ∀ r : Fin 5,
      candidate23PrimeRational132Piece00Good 1 (r.val : ℤ) = true →
        candidate23PrimeRational132CyclicUnitGood1 ((1 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

theorem candidate23PrimeRational132CyclicUnitNormTransfer2 :
    ∀ r : Fin 5,
      candidate23PrimeRational132Piece00Good 2 (r.val : ℤ) = true →
        candidate23PrimeRational132CyclicUnitGood1 ((3 : ℤ) ^ 2 * (r.val : ℤ)) = true :=
  by decide +kernel

end Freely290
