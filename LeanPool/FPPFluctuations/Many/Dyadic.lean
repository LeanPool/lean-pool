/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Exp.Defs
import LeanPool.FPPFluctuations.Many.Rise
import LeanPool.FPPFluctuations.Record.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting dyadic intervals with records

The logarithm of the normalized envelope is nondecreasing. Along dyadic lengths,
the growth bound controls each increment, and the polynomial lower bound forces a
total increase proportional to the logarithm of the allowance.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Record FPPFluctuations.Exp
open scoped ENNReal BigOperators

namespace FPPFluctuations.Many

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem one_le_envelope_ratio (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ envelope X s / s ^ rhoExp := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _), one_mul]
  exact (trialScale_envelope X hs).2.1

private theorem log_envelope_ratio (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    Real.log (envelope X s / s ^ rhoExp) = Real.log (envelope X s) - rhoExp * Real.log s := by
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) rhoExp
  have hE := hp.trans_le (trialScale_envelope X hs).2.1
  rw [Real.log_div hE.ne' hp.ne', Real.log_rpow (zero_lt_one.trans_le hs)]

private theorem dyadic_log_increment_le (X : Setting.{u} 1) {CR : ℝ} (hR : EnvelopeGrowth X CR)
    (hCR : 0 < CR) {s : ℝ} (hs : 1 ≤ s) :
    Real.log (envelope X (s * 2) / (s * 2) ^ rhoExp) -
      Real.log (envelope X s / s ^ rhoExp) ≤ Real.log CR + (69 / 100 : ℝ) * Real.log 2 := by
  have hs₀ := zero_lt_one.trans_le hs
  have hst : s ≤ s * 2 := by linarith
  have ht := hs.trans hst
  have hE := (Real.rpow_pos_of_pos hs₀ rhoExp).trans_le (trialScale_envelope X hs).2.1
  have hEt := (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) rhoExp).trans_le
    (trialScale_envelope X ht).2.1
  have h := hR s (s * 2) hs hst
  have hratio : s * 2 / s = 2 := by rw [mul_comm s, mul_div_cancel_right₀ _ hs₀.ne']
  rw [hratio] at h
  have hlog := Real.log_le_log hEt h
  have hpow : 0 < (2 : ℝ) ^ ((7 : ℝ) / 10) := by positivity
  rw [Real.log_mul (mul_pos hCR hpow).ne' hE.ne', Real.log_mul hCR.ne' hpow.ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  rw [log_envelope_ratio X ht, log_envelope_ratio X hs, Real.log_mul hs₀.ne' (by norm_num)]
  unfold rhoExp
  linarith only [hlog]

private theorem sub_le_mul_card_pos_increments (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) {D : ℝ}
    (hD : ∀ j, f (j + 1) - f j ≤ D) :
    f b - f a ≤ D * ((Finset.Ico a b).filter fun j => f j < f (j + 1)).card := by
  classical
  rw [← Finset.sum_Ico_sub f hab, mul_comm D, ← nsmul_eq_mul,
    ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · exact hD j
  · exact sub_nonpos.mpr (le_of_not_gt hj)

private theorem dyadic_endpoint_logs {h : ℝ} (hh : 1 ≤ h) :
    let a := ⌈100 * Real.log h / Real.log 2⌉₊
    let b := ⌊4000 * Real.log h / Real.log 2⌋₊
    100 * Real.log h ≤ Real.log ((2 : ℝ) ^ a) ∧
    Real.log ((2 : ℝ) ^ a) < 100 * Real.log h + Real.log 2 ∧
    4000 * Real.log h - Real.log 2 < Real.log ((2 : ℝ) ^ b) ∧
    Real.log ((2 : ℝ) ^ b) ≤ 4000 * Real.log h := by
  dsimp only
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ := Real.log_nonneg hh
  rw [Real.log_pow, Real.log_pow]
  refine ⟨(div_le_iff₀ h₂).mp (Nat.le_ceil _), ?_, ?_,
    (le_div_iff₀ h₂).mp (Nat.floor_le (by positivity))⟩
  · have hceil := Nat.ceil_lt_add_one (a := 100 * Real.log h / Real.log 2) (by positivity)
    have hmul := (lt_div_iff₀ h₂).mp (show
      (⌈100 * Real.log h / Real.log 2⌉₊ : ℝ) - 1 < 100 * Real.log h / Real.log 2 by
      linarith only [hceil])
    linarith only [hmul]
  · have hfloor := (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one (4000 * Real.log h / Real.log 2))
    linarith only [hfloor]

/-- Corollary `many` conditional on (lower) and (growth) (l.493–498). -/
theorem many_of_growth (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M) {CR c n₀ : ℝ}
    (hR : EnvelopeGrowth X CR) (hc : 0 < c)
    (hlow : ∀ n : ℝ, n₀ ≤ n → c * n ^ ((1 : ℝ) / 20) ≤ qScale X n) :
    ∃ c₀ h₀ : ℝ, 0 < c₀ ∧ ∀ h : ℝ, h₀ ≤ h → ∃ S : Finset ℕ, c₀ * Real.log h ≤ S.card ∧
      ∀ j ∈ S, h ^ (100 : ℝ) ≤ 2 ^ j ∧ (2 : ℝ) ^ (j + 1) ≤ h ^ (4000 : ℝ) ∧
        ∃ s : ℝ, 2 ^ j < s ∧ s ≤ 2 ^ (j + 1) ∧ IsRecord X s := by
  classical
  have hone (j : ℕ) : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hE {s : ℝ} (hs : 1 ≤ s) : 0 < envelope X s :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) rhoExp).trans_le (trialScale_envelope X hs).2.1
  have hCR : 0 < CR := by
    have h := hR 1 1 le_rfl le_rfl
    rw [div_self one_ne_zero, Real.one_rpow, mul_one] at h
    exact zero_lt_one.trans_le ((le_mul_iff_one_le_left (hE le_rfl)).mp h)
  let D := max 1 (Real.log CR + (69 / 100 : ℝ) * Real.log 2)
  have hD₀ : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let B := Real.log (CR * envelope X 1) - Real.log c + (73 / 100 : ℝ) * Real.log 2
  let L := max 1 (max B (Real.log 2))
  refine ⟨90 / D, max n₀ (Real.exp L), div_pos (by norm_num) hD₀, ?_⟩
  intro h hh
  have hhL : Real.exp L ≤ h := (le_max_right _ _).trans hh
  have hh₀ : 0 < h := (Real.exp_pos _).trans_le hhL
  have hL : L ≤ Real.log h := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hhL
  have hlog₁ : 1 ≤ Real.log h := (le_max_left _ _).trans hL
  have hlog₂ : Real.log 2 ≤ Real.log h := (le_max_right B _).trans
    ((le_max_right 1 _).trans hL)
  have hB : B ≤ Real.log h := (le_max_left B _).trans ((le_max_right 1 _).trans hL)
  have hh₁ : 1 ≤ h := (Real.log_nonneg_iff hh₀).mp (zero_le_one.trans hlog₁)
  let a := ⌈100 * Real.log h / Real.log 2⌉₊
  let b := ⌊4000 * Real.log h / Real.log 2⌋₊
  obtain ⟨ha, ha', hb', hb⟩ := dyadic_endpoint_logs hh₁
  change 100 * Real.log h ≤ Real.log ((2 : ℝ) ^ a) at ha
  change Real.log ((2 : ℝ) ^ a) < 100 * Real.log h + Real.log 2 at ha'
  change 4000 * Real.log h - Real.log 2 < Real.log ((2 : ℝ) ^ b) at hb'
  change Real.log ((2 : ℝ) ^ b) ≤ 4000 * Real.log h at hb
  have hpow_a : h ^ (100 : ℝ) ≤ (2 : ℝ) ^ a := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hh₀ _) (by positivity)).mp
    rwa [Real.log_rpow hh₀]
  have hpow_b : (2 : ℝ) ^ b ≤ h ^ (4000 : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hh₀ _)).mp
    rwa [Real.log_rpow hh₀]
  have habpow : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    linarith only [ha', hb', hlog₁, hlog₂]
  have hab : a ≤ b := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp habpow
  have hn : n₀ ≤ (2 : ℝ) ^ b := by
    have hhpow : h ≤ h ^ (100 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num :
        (1 : ℝ) ≤ 100)
    exact (le_max_left n₀ _).trans (hh.trans (hhpow.trans (hpow_a.trans habpow)))
  let f (j : ℕ) := Real.log (envelope X (2 ^ j) / ((2 : ℝ) ^ j) ^ rhoExp)
  have hinc (j : ℕ) : f (j + 1) - f j ≤ D := by
    dsimp only [f]
    rw [pow_succ]
    exact (dyadic_log_increment_le X hR hCR (hone j)).trans (le_max_right _ _)
  have hupper : f a ≤ Real.log (CR * envelope X 1) + (69 / 100 : ℝ) * Real.log ((2 : ℝ) ^ a) := by
    have h := hR 1 (2 ^ a) le_rfl (hone a)
    rw [div_one, mul_right_comm CR] at h
    have hlog := Real.log_le_log (hE (hone a)) h
    rw [Real.log_mul (mul_pos hCR (hE le_rfl)).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_rpow (by positivity)] at hlog
    dsimp only [f]
    rw [log_envelope_ratio X (hone a)]
    unfold rhoExp
    linarith only [hlog]
  have hlower : Real.log c + (4 / 100 : ℝ) * Real.log ((2 : ℝ) ^ b) ≤ f b := by
    have h := (hlow _ hn).trans (qScale_le_envelope X (hone b))
    have hlog := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) h
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity)] at hlog
    dsimp only [f]
    rw [log_envelope_ratio X (hone b)]
    unfold rhoExp
    linarith only [hlog]
  let S := (Finset.Ico a b).filter fun j => f j < f (j + 1)
  have htotal : 90 * Real.log h ≤ f b - f a := by
    dsimp only [B] at hB
    linarith only [ha', hb', hupper, hlower, hB]
  have hcard : 90 * Real.log h ≤ D * S.card :=
    htotal.trans (sub_le_mul_card_pos_increments f hab hinc)
  refine ⟨S, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hD₀).mpr (by simpa only [mul_comm] using hcard)
  · intro j hj
    obtain ⟨hj, hjrise⟩ := Finset.mem_filter.mp hj
    obtain ⟨haj, hjb⟩ := Finset.mem_Ico.mp hj
    refine ⟨hpow_a.trans (pow_le_pow_right₀ (by norm_num) haj),
      (pow_le_pow_right₀ (by norm_num) hjb).trans hpow_b, ?_⟩
    have hstep : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    apply exists_isRecord_of_lt X hM (hone j) hstep
    dsimp only [f] at hjrise
    exact lt_of_not_ge fun hge =>
      (not_le_of_gt hjrise) (Real.log_le_log (zero_lt_one.trans_le (one_le_envelope_ratio X
        (hone (j + 1)))) hge)

end FPPFluctuations.Many
