/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23PrimeRational534Core
public import LeanPool.Freely290.RationalPeriodicUnitResidueCover

/-! # Candidate 23 prime rational 534 cyclic option 1 unit normalization core

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section

namespace Freely290

/-- The candidate 23 prime rational 534 cyclic option 1 unit good 1 data used in the quadratic-form
certificates.
-/
def candidate23PrimeRational534CyclicOption1UnitGood1 (n : ℤ) : Bool :=
  decide (n % 5 ∈ ([3] : List ℤ))

theorem candidate23PrimeRational534CyclicOption1UnitGood1_periodic (n : ℤ) :
    candidate23PrimeRational534CyclicOption1UnitGood1 (n % 5) =
      candidate23PrimeRational534CyclicOption1UnitGood1 n :=
  by simp only [candidate23PrimeRational534CyclicOption1UnitGood1, Int.emod_emod]

theorem candidate23PrimeRational534CyclicOption1UnitNormTransfer1 :
    ∀ r : Fin 5,
      candidate23PrimeRational534Piece01Good 1 (r.val : ℤ) = true →
        candidate23PrimeRational534CyclicOption1UnitGood1 ((1 : ℤ) ^ 2 * (r.val : ℤ)) =
          true :=
  by decide +kernel

theorem candidate23PrimeRational534CyclicOption1UnitNormTransfer2 :
    ∀ r : Fin 5,
      candidate23PrimeRational534Piece01Good 2 (r.val : ℤ) = true →
        candidate23PrimeRational534CyclicOption1UnitGood1 ((3 : ℤ) ^ 2 * (r.val : ℤ)) =
          true :=
  by decide +kernel

theorem candidate23PrimeRational534CyclicOption1UnitNormTransfer3 :
    ∀ r : Fin 5,
      candidate23PrimeRational534Piece01Good 3 (r.val : ℤ) = true →
        candidate23PrimeRational534CyclicOption1UnitGood1 ((2 : ℤ) ^ 2 * (r.val : ℤ)) =
          true :=
  by decide +kernel

theorem candidate23PrimeRational534CyclicOption1UnitNormTransfer4 :
    ∀ r : Fin 5,
      candidate23PrimeRational534Piece01Good 4 (r.val : ℤ) = true →
        candidate23PrimeRational534CyclicOption1UnitGood1 ((4 : ℤ) ^ 2 * (r.val : ℤ)) =
          true :=
  by decide +kernel

theorem candidate23PrimeRational534CyclicOption1UnitNormTransfer6 :
    ∀ r : Fin 5,
      candidate23PrimeRational534Piece01Good 6 (r.val : ℤ) = true →
        candidate23PrimeRational534CyclicOption1UnitGood1 ((1 : ℤ) ^ 2 * (r.val : ℤ)) =
          true :=
  by decide +kernel

end Freely290
