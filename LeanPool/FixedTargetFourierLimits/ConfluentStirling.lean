/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ConfluentNorm
public import LeanPool.FixedTargetFourierLimits.ConfluentSampling
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Combinatorics.Enumerative.Stirling

/-! # Stirling change of basis at the confluent samples -/

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace C153.ConfluentDual

noncomputable section

private theorem power_eq_desc_sum (j n ell : ℕ) (hn : n < ell) :
    (j : ℂ) ^ n = ∑ k ∈ Finset.range ell, (Nat.stirlingSecond n k : ℂ) * j.descFactorial k := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℂ) * j.descFactorial k := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j n
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hn)
      intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The Stirling transform before multiplication by the phase `a_r^k`. -/
def stirlingCoeff (ell : ℕ) (γ : ℂ) (b : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range ell, b n * γ ^ n * Nat.stirlingSecond n k

/-- The power basis and its Stirling transform have identical natural-point values. -/
theorem power_sample_eq_stirling (ell : ℕ) (γ : ℂ) (b : ℕ → ℂ) (j : ℕ) :
    (∑ n ∈ Finset.range ell, b n * (γ * j) ^ n) =
      ∑ k ∈ Finset.range ell, stirlingCoeff ell γ b k * j.descFactorial k := by
  simp only [stirlingCoeff, mul_pow]
  calc
    _ = ∑ n ∈ Finset.range ell, ∑ k ∈ Finset.range ell,
        b n * (γ ^ n * ((Nat.stirlingSecond n k : ℂ) * j.descFactorial k)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [power_eq_desc_sum j n ell (Finset.mem_range.mp hn), Finset.mul_sum, Finset.mul_sum]
    _ = ∑ k ∈ Finset.range ell, ∑ n ∈ Finset.range ell,
        b n * (γ ^ n * ((Nat.stirlingSecond n k : ℂ) * j.descFactorial k)) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro n _
      ring

private theorem power_poly_eq_stirling (ell : ℕ) (γ : ℂ) (b : ℕ → ℂ) :
    ofFn ell (fun n => b n * γ ^ (n : ℕ)) = ∑ k ∈ Finset.range ell,
      C (stirlingCoeff ell γ b k) * descPochhammer ℂ k := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  rintro _ ⟨j, rfl⟩
  change evalRingHom (j : ℂ) (ofFn ell (fun n => b n * γ ^ (n : ℕ))) =
    evalRingHom (j : ℂ) (∑ k ∈ Finset.range ell,
      C (stirlingCoeff ell γ b k) * descPochhammer ℂ k)
  rw [ofFn_eq_sum_monomial, map_sum, map_sum]
  simp only [coe_evalRingHom, eval_monomial, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => b n * γ ^ n * (j : ℂ) ^ n)]
  simpa only [mul_pow, mul_assoc] using power_sample_eq_stirling ell γ b j

/-- Reversing the triangular Stirling transform has the factorial coefficient cost. -/
theorem sum_norm_weighted_le_stirling (ell : ℕ) (hell : 0 < ell) (γ : ℂ) (b : ℕ → ℂ) :
    (∑ n ∈ Finset.range ell, ‖b n‖ * ‖γ‖ ^ n) ≤
      ∑ k ∈ Finset.range ell, ‖stirlingCoeff ell γ b k‖ * k.factorial := by
  let p := ofFn ell (fun n => b n * γ ^ (n : ℕ))
  have hp : coeffL1 p = ∑ n ∈ Finset.range ell, ‖b n‖ * ‖γ‖ ^ n := by
    rw [coeffL1_eq_range (ofFn_natDegree_lt hell _)]
    apply Finset.sum_congr rfl
    intro n hn
    simp [ofFn_coeff_eq_val_of_lt _ (Finset.mem_range.mp hn)]
  rw [← hp, show p = _ from power_poly_eq_stirling ell γ b]
  refine (coeffL1_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (coeffL1_mul _ _).trans ?_
  rw [coeffL1_C]
  exact mul_le_mul_of_nonneg_left (coeffL1_descPochhammer_le k) (norm_nonneg _)

variable {ι : Type*}

/-- The sample of the original coefficient representation in Eq. (A6). For Fourier
nodes `a_r = exp(i r h)` and `γ = i h`, this equals `G(exp(i j h), i j h)`. -/
def powerSample (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (b : ι → ℕ → ℂ) (γ : ℂ)
    (j : ℕ) : ℂ :=
  ∑ i ∈ s, (a i) ^ j * ∑ n ∈ Finset.range (μ i), b i n * (γ * j) ^ n

/-- Eq. (A6) for all nonnegative sample indices, including derivative order greater than `j`. -/
theorem powerSample_eq_sample (s : Finset ι) (a : ι → ℂ) (μ : ι → ℕ) (b : ι → ℕ → ℂ)
    (γ : ℂ) (j : ℕ) : powerSample s a μ b γ j =
      sample s a μ (fun i k => (a i) ^ k * stirlingCoeff (μ i) γ (b i) k) j := by
  unfold powerSample sample
  apply Finset.sum_congr rfl
  intro i _
  rw [power_sample_eq_stirling, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [jet_X_pow_eq_descFactorial]
  by_cases h : k ≤ j
  · have hj : j = k + (j - k) := by omega
    have hjpow : a i ^ j = a i ^ k * a i ^ (j - k) := by
      conv_lhs => rw [hj, pow_add]
    rw [hjpow]
    ring
  · have hjk : j < k := by omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hjk]

end

end C153.ConfluentDual
