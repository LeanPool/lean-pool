/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPrimeValuations
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Cubic Ground Finite Field -/

@[expose] public section

namespace U1.Chi
open Finset Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharP K 2]

/-- Three specialized monomials giving the actual cubic ground constraints. -/
def groundSpecialization (t : K) (p : Site) : K :=
  t ^ p.1 * (t + 1) ^ p.2.1 * (t ^ 2 + t + 1) ^ p.2.2

omit [CharP K 2] in
theorem groundSpecialization_add (t : K) (ht : t ≠ 0) (hx : t + 1 ≠ 0)
    (hy : t ^ 2 + t + 1 ≠ 0) (p q : Site) :
    groundSpecialization t (p + q) = groundSpecialization t p * groundSpecialization t q :=
  by
  simp only [groundSpecialization, Prod.fst_add, Prod.snd_add, zpow_add₀ ht, zpow_add₀ hx,
    zpow_add₀ hy]
  ring

/-- A binary linear readout of the specialized monomials is a valid ground word. -/
def specializedGroundWord [Module (ZMod 2) K] (t : K) (ℓ : K →ₗ[ZMod 2] ZMod 2) (p : Site) :
    ZMod 2 :=
  ℓ (groundSpecialization t p)

/-- Two original translated cubic spin checks, in binary coordinates. -/
def cubicGroundChecks (h : Site → ZMod 2) : Prop :=
  ∀ p,
    h p + h (p + (1, 0, 0)) + h (p + (0, 1, 0)) = 0 ∧
      h p + h (p + (1, 1, 0)) + h (p + (0, 0, 1)) = 0

/-- Periodicity in each of the three coordinate directions of the original torus. -/
def cubicPeriod (N : ℕ) (h : Site → ZMod 2) : Prop :=
  ∀ p,
    h (p + ((N : ℤ), 0, 0)) = h p ∧
      h (p + (0, (N : ℤ), 0)) = h p ∧ h (p + (0, 0, (N : ℤ))) = h p

/--
Specialization actually satisfies both cubic checks, not just a selected observed relation. -/
theorem specializedGroundWord_checks [Module (ZMod 2) K] (t : K) (ht : t ≠ 0) (hx : t + 1 ≠ 0)
    (hy : t ^ 2 + t + 1 ≠ 0) (ℓ : K →ₗ[ZMod 2] ZMod 2) :
    cubicGroundChecks (specializedGroundWord t ℓ) :=
  by
  intro p
  have h₂ : (2 : K) = 0 := CharP.cast_eq_zero K 2
  simp only [specializedGroundWord, groundSpecialization_add t ht hx hy, ← map_add,
    ← map_zero ℓ]
  have h0 : groundSpecialization t (1, 0, 0) = t := by simp [groundSpecialization]
  have h1 : groundSpecialization t (0, 1, 0) = t + 1 := by simp [groundSpecialization]
  have h2 : groundSpecialization t (1, 1, 0) = t * (t + 1) := by simp [groundSpecialization]
  have h3 : groundSpecialization t (0, 0, 1) = t ^ 2 + t + 1 := by simp [groundSpecialization]
  rw [h0, h1, h2, h3]
  constructor
  · congr 1
    linear_combination (groundSpecialization t p * (t + 1)) * h₂
  · congr 1
    linear_combination (groundSpecialization t p * (t ^ 2 + t + 1)) * h₂

omit [CharP K 2] in
/-- Fermat's finite-field identity gives exactly the torus period q−1. -/
theorem specializedGroundWord_period [Fintype K] [Module (ZMod 2) K] (t : K) (ht : t ≠ 0)
    (hx : t + 1 ≠ 0) (hy : t ^ 2 + t + 1 ≠ 0) (ℓ : K →ₗ[ZMod 2] ZMod 2) :
    cubicPeriod (Fintype.card K - 1) (specializedGroundWord t ℓ) :=
  by
  intro p
  simp only [specializedGroundWord, groundSpecialization_add t ht hx hy]
  have e0 : groundSpecialization t (((Fintype.card K - 1 : ℕ) : ℤ), 0, 0) = 1 := by
    simp [groundSpecialization, FiniteField.pow_card_sub_one_eq_one _ ht]
  have e1 : groundSpecialization t (0, ((Fintype.card K - 1 : ℕ) : ℤ), 0) = 1 := by
    simp [groundSpecialization, FiniteField.pow_card_sub_one_eq_one _ hx]
  have e2 : groundSpecialization t (0, 0, ((Fintype.card K - 1 : ℕ) : ℤ)) = 1 := by
    simp [groundSpecialization, FiniteField.pow_card_sub_one_eq_one _ hy]
  simp [e0, e1, e2]

end
end U1.Chi
