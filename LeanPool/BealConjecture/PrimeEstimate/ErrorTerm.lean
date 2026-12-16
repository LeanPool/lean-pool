/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Error Term in the Prime Estimate development -/

@[expose] public section
noncomputable section

open Real Filter

namespace OAI.NumberTheory.Beal.PrimeEstimate

open scoped Classical in
lemma finite_log_le (x : ℝ) : {p : Nat.Primes | log p.val ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊exp x⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p (hp : log p.val ≤ x)
  exact Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp)

open scoped Classical in
/-- Primes with log ≤ x. -/
def primes (x : ℝ) : Finset Nat.Primes :=
  (finite_log_le x).toFinset

open scoped Classical in
lemma mem_primes {x : ℝ} {p : Nat.Primes} :
    p ∈ primes x ↔ log p.val ≤ x := by
  simp [primes]

open scoped Classical in
/-- PNT estimates. Endpoint-flexible convention in `mertens`: `s` the primes
in [x,y] on log scale, possibly omitting either or both endpoints. -/
structure Result : Prop where
  theta : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ primes x, log p.val) - exp x| ≤ exp (x - c * √x)
  mertens : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
      (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
      (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
      |(∑ p ∈ s, log p.val / p.val) - (y - x)| ≤ exp (-c * √x)
  exists_prime : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ p : Nat.Primes, x < log p.val ∧ log p.val < x + exp (-c * √x)

end OAI.NumberTheory.Beal.PrimeEstimate
