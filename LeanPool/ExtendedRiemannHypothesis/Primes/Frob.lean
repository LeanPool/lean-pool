/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Primes.Dirichlet
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Below

/-!
# Frobenius and prime weights

The `mass` used here is the place sum on the left of (a:placeweight).
We'll directly express its Dirichlet series in terms of *abelian*
characters over a cyclic subextension. In particular there's no
need to choose a representative of a conjugacy class here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The place is unramified, and `g` acts as *arithmetic* Frobenius.
Thus to get `h(x)^p ≡ x`, use `g = h⁻¹`. -/
def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal

open scoped Classical in
/-- The places above `p` with prescribed Frobenius. -/
def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)

open scoped Classical in
theorem mem_frobPlaces {g : Gal(K/ℚ)} {p : Nat.Primes} {v : FinPlace K} :
    v ∈ frobPlaces g p ↔ v.resPrime = p ∧ IsFrob v g := by
  rw [frobPlaces, Finset.mem_filter, mem_pPlaces]
  exact and_congr_left fun _ => Nat.Primes.coe_nat_injective.eq_iff

open scoped Classical in
/-- Total place weight with prescribed Frobenius. -/
def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight

open scoped Classical in
/-- `mass` times the local weight `d_p log p`. -/
def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p

variable (K)

open scoped Classical in
/-- Completely split in `K`. -/
def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1

open scoped Classical in
/-- Analytic properties of all prime weights over `K`. -/
def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
