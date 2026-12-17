/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Scale

/-! # Dictionaries and CRT periods at the common polynomial scale -/

@[expose] public section
noncomputable section

open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band Erase

variable {W : Waves} {H ℓ k j : ℕ} {Z d ξ : ℝ}

/-- The fixed wave family has polynomial-size nets at mesh 1/m. -/
def Nets (W : Waves) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop, ∃ D : Finset Word,
    Gram.Net W m D (1 / (m : ℝ)) ∧ Real.log (4 * (D.card : ℝ) ^ 2) ≤ d * Real.log m

theorem Nets.windows (hn : Nets W) :
    ∀ᶠ H : ℕ in atTop, ∀ ℓ : ℕ, Gap H ℓ → ∀ Z : ℝ, 64 * (H : ℝ) ≤ Z →
      Gram.Windows W Z ((2 : ℝ) ^ ℓ * Z) H (2 ^ ℓ * H) (scale H) := by
  obtain ⟨d, hd, hnet⟩ := hn
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hnet
  filter_upwards [room_eventually, eventually_ge_atTop m₀,
    smaller_power d (by norm_num : (29 / 400 : ℝ) < 1 / 10)] with H r hH hsmall
  intro ℓ g Z hz
  have hp := r.pos
  have hle : H ≤ 2 ^ ℓ * H := Nat.le_mul_of_pos_left _ (by positivity)
  have ht : Real.log (↑(3 * (2 ^ ℓ * H)) : ℝ) ≤ left H := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [r.gap, r.log, g.bounds.2, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3),
      mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hlog, Nat.cast_nonneg (α := ℝ) ℓ]
  have hD (m : ℕ) (hl : H ≤ m) (hu : m ≤ 3 * (2 ^ ℓ * H)) :
      Gram.SmallNet W m (scale H) := by
    obtain ⟨D, hn', hcard⟩ := hm₀ m (hH.trans hl)
    have hpos := hp.trans_le hl
    refine ⟨D, 1 / (m : ℝ), hn', one_div_le_one_div_of_le
      (zero_lt_one.trans_le r.scale_one) ((widths hp).2.2.trans (Nat.cast_le.mpr hl)),
      hcard.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left
      ((Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)).trans ht) hd.le).trans hsmall
  refine ⟨r.scale_one, le_min r.fit (r.fit.trans (Nat.cast_le.mpr hle)), hz, ?_,
    hD _ (by omega) (by omega), hD _ (by omega) le_rfl⟩
  push_cast
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem log_modulus {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hl : ∀ p ∈ P, p ≤ j) : Real.log (modulus P) ≤ 2 * j := by
  have hs : P ⊆ Nat.primesLE j :=
    fun p h => Nat.mem_primesLE.mpr ⟨hl p h, hp p h⟩
  calc
    _ = ∑ p ∈ P, Real.log p := by
      rw [modulus, Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
    _ ≤ ∑ p ∈ Nat.primesLE j, Real.log p := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun p h _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le))
    _ = Chebyshev.theta j := (Chebyshev.theta_eq_sum_primesLE_log j).symm
    _ ≤ Real.log 4 * (j : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem period_small (hz : 1 < Z) (hR : 100 ≤ Real.log Z)
    (hB : (2 : ℝ) ^ k ≤ Real.sqrt (Real.log Z)) (hj : j ≤ k) :
    (modulus (row ξ j) : ℝ) ^ 2 ≤ Z / 32 := by
  have hv := log_modulus (strip_prime (2 ^ j) ξ) (j := 2 * 2 ^ j)
    (fun p hp => (strip_dyadic _ _ p hp).2.le)
  push_cast at hv
  change Real.log (modulus (row ξ j)) ≤ _ at hv
  have ht := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans hB
  have h₁ : 10 ≤ Real.sqrt (Real.log Z) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₂ : Real.log 32 ≤ 5 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₃ := Real.sq_sqrt (Real.log_pos hz).le
  have hm : 0 < modulus (row ξ j) := modulus_pos (strip_prime _ _)
  have hp : 0 < Z := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_div hp.ne' (by norm_num)]
  push_cast
  nlinarith

theorem uniform_scale :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64 * (H : ℝ) ≤ Z →
      (H : ℝ) ≤ 2 * (R Z) ^ 12 →
      100 ≤ Real.log Z ∧ fence H ≤ R Z / 2 := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (fence_exp (by norm_num : (0 : ℝ) < 1 / 2))
  let B := max A 100
  have hb : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) (le_max_right ..)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2 * B ^ 12)] with H hH
  intro Z hz hr _ ht
  change 2 * B ^ 12 ≤ (H : ℝ) at hH
  have hl : B ≤ R Z := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hr.le (by decide : 12 ≠ 0)
    linarith
  have hf := hA _ ((le_max_left ..).trans hl) _ ht
  have h₀ : 100 ≤ R Z := (le_max_right ..).trans hl
  exact ⟨h₀.trans (Real.log_le_self (Real.log_pos hz).le), by linarith⟩

end Chowla.Ladder
