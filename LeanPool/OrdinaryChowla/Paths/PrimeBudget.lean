/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Scale
public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeCount

/-! # The logarithmic iteration budget for dyadic primes -/

@[expose] public section
noncomputable section
open Finset Filter
namespace Chowla.Paths

open Chowla.PrimeTwist ErdosGRH

variable {N Y Q a A C : ℝ}

/-- Even rounding the number of lifts upwards fits the cumulative budget. -/
theorem lift_count_ceil (hN : 0 < N) (hY : 2 ≤ Real.log Y)
    (hl : Real.log Y ^ 440000 ≤ N) :
    (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hy : 1 ≤ Real.log Y := by linarith
  have hh : Real.log Y ^ 11 ≤ N ^ ((1 : ℝ) / 40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hy) 440000) hl
      (show (0 : ℝ) ≤ 1 / 40000 by norm_num)
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hy),
      show ((440000 : ℕ) : ℝ) * (1 / 40000) = (11 : ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have hc : (⌈Real.log Y ^ 10⌉₊ : ℝ) ≤ Real.log Y ^ 11 := by
    refine (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hy) 10)).le.trans ?_
    rw [pow_succ _ 10]
    have h₁ := one_le_pow₀ hy (n := 10)
    linarith [mul_le_mul_of_nonneg_left hY (zero_le_one.trans h₁)]
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right (hc.trans hh)
    (by positivity : 0 ≤ N ^ (-(1 : ℝ) / 20000))).trans ?_
  rw [← Real.rpow_add hN, show (1 : ℝ) / 40000 + -1 / 20000 = -1 / 40000 by norm_num]

theorem scale_card_lower (hy : 8 ≤ Real.log Y)
    (hq : Real.log Y ^ 1000000 ≤ Q) (hup : Q ≤ Y)
    (hcount : Q / Real.log Q ≤ 8 * N) : Real.log Y ^ 440000 ≤ N := by
  have h1 : 1 ≤ Real.log Y := by linarith
  have h0 := zero_le_one.trans h1
  have hqy : Real.log Y ≤ Q := by
    exact (show Real.log Y ≤ Real.log Y ^ 1000000 by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 1000000 by decide)).trans hq
  have hq1 : 1 < Q := by linarith
  have hlog := Real.log_le_log (zero_lt_one.trans hq1) hup
  have h2 : 8 * Real.log Y ^ 440000 * Real.log Q ≤ Q := by
    calc
      _ ≤ Real.log Y * Real.log Y ^ 440000 * Real.log Y := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hy (pow_nonneg h0 _)) hlog
          (Real.log_pos hq1).le (mul_nonneg h0 (pow_nonneg h0 _))
      _ = Real.log Y ^ 440002 := by
        rw [pow_succ _ 440001, pow_succ _ 440000, mul_comm (Real.log Y)]
      _ ≤ _ := (pow_le_pow_right₀ h1 (show 440002 ≤ 1000000 by decide)).trans hq
  have h3 := (le_div_iff₀ (Real.log_pos hq1)).mpr h2
  exact le_of_mul_le_mul_left (h3.trans hcount) (by norm_num)

theorem dyadic_upper (hq : 2 ≤ Q) (hy : Q ^ 3 ≤ Y) :
    ((dyadicPrimes Q).card : ℝ) ≤ Y := by
  have hp : 0 < Q := by linarith
  have hcard : (dyadicPrimes Q).card ≤ ⌈2 * Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  refine (Nat.cast_le.mpr hcard).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  have hh : 4 ≤ Q ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

/-- Uniform in Q and in both the scalar and central choices of σ. -/
theorem eventually_dyadic_budget (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16 * k : ℕ) : ℝ) < 1 / 40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let N : ℝ := (dyadicPrimes Q).card
    0 < N ∧ N ≤ Y ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N ∧
      ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8 * d →
        Admissible (1 / Y) C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_admissible hc hA k ha)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop N₀)] with Y hy hq hn
  intro Q hQ hub
  let N : ℝ := (dyadicPrimes Q).card
  have h1 : 1 ≤ Real.log Y := by linarith
  have hpow (i : ℕ) (hi : 1 ≤ i) : Real.log Y ≤ Real.log Y ^ i := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 hi
  have hl : Real.log Y ≤ Q := (hpow _ (by decide)).trans hQ
  have hq2 : 2 ≤ Q := by linarith
  have hqy : Q ≤ Y := by
    have hq1 : 1 ≤ Q := by linarith
    exact (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ 3 by decide)).trans hub
  have hL : Real.log Y ^ 440000 ≤ N :=
    scale_card_lower hy hQ hqy (hQ₀ Q (hq.trans hl))
  have hN' : Real.log Y ≤ N := (hpow _ (by decide)).trans hL
  have hN : 0 < N := by linarith
  have hNY : N ≤ Y := dyadic_upper hq2 hub
  refine ⟨hN, hNY, lift_count_ceil hN (by linarith) hL, ?_⟩
  intro d σ hR hd
  apply hN₀ N (hn.trans hN') _ _ _ _ hR hd
  rw [← one_div]
  exact one_div_le_one_div_of_le hN hNY

end Chowla.Paths
