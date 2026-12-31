/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Rows.Flags
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single residue in the comparison of row moments

Along a row, a large prime can mark at most one site. Replacing that exclusive
choice by independent choices at the sites costs at most an exponential factor
with logarithm of order the number of sites divided by the square of the prime.
The local factors need not be monotone in their prime flags.
-/

@[expose] public section
open Finset Real
open scoped BigOperators
noncomputable section
namespace Chowla.Rows

variable {p : ℕ} {ι : Type*} {s : Finset ι}

private theorem exp_ratio {x : ℝ} (hp : 8 ≤ p) (hx : |x| ≤ 3) :
    exp (x / p) ≤ exp (18 / (p : ℝ) ^ 2) * (1 + x / p) := by
  have h : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have ht : (0 : ℝ) < p := by linarith
  have ha : |x / p| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    linarith
  have hq := (abs_le.mp (abs_exp_sub_one_sub_id_le (le_trans ha (by norm_num)))).2
  have hs : x ^ 2 ≤ 9 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  have hmin : (1 : ℝ) / 2 ≤ 1 + x / p := by linarith [(abs_le.mp ha).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (show 0 ≤ 1 + x / p by linarith))
  have hs' := div_le_div_of_nonneg_right hs (sq_nonneg (p : ℝ))
  have hl := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 18 / (p : ℝ) ^ 2)
  rw [div_pow] at hq
  rw [show 18 / (p : ℝ) ^ 2 * (1 / 2) = 9 / (p : ℝ) ^ 2 by ring] at hl
  linarith only [hq, hs', hl]

private theorem spike_product (s : Finset ι) (active : ι → Prop)
    [DecidablePred active] (a : ι → ℝ)
    (hu : ∀ i ∈ s, active i → ∀ j ∈ s, active j → j = i) :
    (∏ i ∈ s, (1 + if active i then a i else 0)) =
      1 + ∑ i ∈ s, if active i then a i else 0 := by
  by_cases h : ∃ i ∈ s, active i
  · obtain ⟨i, hi, ha⟩ := h
    have h0 : ∀ j ∈ s, j ≠ i → ¬ active j :=
      fun j hj hne ht => hne (hu i hi ha j hj ht)
    rw [prod_eq_single_of_mem i hi, sum_eq_single_of_mem i hi]
    · intro j hj hne; simp [h0 j hj hne]
    · intro j hj hne; simp [h0 j hj hne]
  push Not at h
  rw [prod_eq_one (fun i hi => by simp [h i hi]),
      sum_eq_zero (fun i hi => by simp [h i hi]), add_zero]

theorem mean_hit (hp : 0 < p) (v : ℕ) (a : ℝ) :
    (𝔼 j ∈ range p, if p ∣ v + j then a else 0) = a / p := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have e (j) : (if p ∣ v + j then a else (0 : ℝ)) = Erase.mark p (v + j) * (a / p) := by
    unfold Erase.mark
    split
    · field_simp
    · simp
  simp_rw [e]
  rw [expect_eq_sum_div_card, ← sum_mul, Erase.sum_mark_comm hp, card_range]
  field_simp

/-- Marginal product bound for arbitrary one-hit choices. -/
theorem single_moment (hp : 8 ≤ p) (v : ι → ℕ)
    (hu : ∀ j, ∀ i ∈ s, p ∣ v i + j → ∀ k ∈ s, p ∣ v k + j → k = i)
    (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 1 / 2 ≤ x i ∧ x i ≤ 2)
    (hy : ∀ i ∈ s, 1 / 2 ≤ y i ∧ y i ≤ 2) :
    (𝔼 j ∈ range p, ∏ i ∈ s, (if p ∣ v i + j then x i else y i)) ≤
      exp (s.card * (18 / (p : ℝ) ^ 2)) *
        ∏ i ∈ s, (y i + (x i - y i) / p) := by
  let a (i) := x i / y i - 1
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hya (i) (hi : i ∈ s) : 0 < y i := by linarith [(hy i hi).1]
  have ab (i) (hi : i ∈ s) : |a i| ≤ 3 := by
    obtain ⟨h₁, h₂⟩ := hx i hi
    obtain ⟨h₃, h₄⟩ := hy i hi
    have hb : x i / y i ≤ 4 := (div_le_iff₀ (hya i hi)).mpr (by linarith)
    have hc := div_nonneg (show 0 ≤ x i by linarith) (hya i hi).le
    unfold a
    rw [abs_le]
    constructor <;> linarith
  have hj (j : ℕ) : (∏ i ∈ s, (if p ∣ v i + j then x i else y i)) =
      (∏ i ∈ s, y i) * (1 + ∑ i ∈ s, if p ∣ v i + j then a i else 0) := by
    rw [← spike_product s (fun i => p ∣ v i + j) a (hu j), ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    split
    · unfold a
      rw [add_sub_cancel, mul_div_cancel₀ _ (hya i hi).ne']
    · simp
  simp_rw [hj]
  rw [← mul_expect, expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
      expect_sum_comm]
  simp_rw [mean_hit (by omega : 0 < p)]
  calc
    _ ≤ (∏ i ∈ s, y i) * exp (∑ i ∈ s, a i / p) := by
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i hi => (hya i hi).le))
      rw [add_comm]
      exact add_one_le_exp _
    _ = ∏ i ∈ s, y i * exp (a i / p) := by rw [exp_sum, prod_mul_distrib]
    _ ≤ ∏ i ∈ s, exp (18 / (p : ℝ) ^ 2) * (y i + (x i - y i) / p) := by
      apply prod_le_prod₀
      · exact fun i hi => mul_nonneg (hya i hi).le (exp_pos _).le
      intro i hi
      apply le_trans (mul_le_mul_of_nonneg_left (exp_ratio hp (ab i hi)) (hya i hi).le)
      unfold a
      have hn := (hya i hi).ne'
      exact le_of_eq (by field_simp)
    _ = _ := by rw [prod_mul_distrib, prod_const, exp_natCast_mul]

end Chowla.Rows
