/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Dyadic indices and bounds for the determining annuli in Lemma `usable`. -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open scoped ENNReal

namespace FPPFluctuations.Usable

open BoundJ

/-- The dyadic shell containing a length at least one. -/
noncomputable def usableDyadicIndex (x : ℝ) : ℕ := ⌊Real.logb 2 x⌋₊

theorem usable_dyadicIndex_bounds {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ usableDyadicIndex x ≤ x ∧ x < 2 ^ (usableDyadicIndex x + 1) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  constructor
  · rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hb hx₀]
    exact Nat.floor_le (Real.logb_nonneg hb hx)
  · rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow hb hx₀, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _

theorem usable_le_dyadicIndex {x : ℝ} (hx : 1 ≤ x) {j : ℕ} (hj : (2 : ℝ) ^ j ≤ x) :
    j ≤ usableDyadicIndex x := by
  have h := (usable_dyadicIndex_bounds hx).2
  have hp : (2 : ℝ) ^ j < 2 ^ (usableDyadicIndex x + 1) := hj.trans_lt h
  exact Nat.lt_succ_iff.mp ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).lt_iff_lt.mp hp)

theorem usable_dyadicIndex_mono_of_two_mul {x y : ℝ} (hx : 1 ≤ x) (hxy : 2 * x ≤ y) :
    usableDyadicIndex x < usableDyadicIndex y := by
  have hy : 1 ≤ y := by linarith
  apply Nat.lt_of_succ_le
  apply usable_le_dyadicIndex hy
  rw [pow_succ, mul_comm]
  exact (mul_le_mul_of_nonneg_left (usable_dyadicIndex_bounds hx).1 (by norm_num)).trans hxy

/-- All occupied dyadic radii are in this finite range, trimmed to ensure containment. -/
noncomputable def usableRadialIndices (h : ℝ) : Finset ℕ :=
  (Finset.range (usableDyadicIndex (h ^ (5000 : ℝ)) + 1)).filter
    fun j => 4 * (2 : ℝ) ^ j ≤ h ^ (5000 : ℝ)

theorem usable_mem_radialIndices {h : ℝ} (hh : 1 ≤ h) {j : ℕ}
    (hj : 4 * (2 : ℝ) ^ j ≤ h ^ (5000 : ℝ)) : j ∈ usableRadialIndices h := by
  have hh' : 1 ≤ h ^ (5000 : ℝ) := Real.one_le_rpow hh (by norm_num)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    (usable_le_dyadicIndex hh' ?_)), hj⟩
  exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans hj

theorem usable_radialIndices_card {h : ℝ} (hh : 1 ≤ h) (hl : 1 ≤ Real.log h) :
    ((usableRadialIndices h).card : ℝ) ≤ (5000 / Real.log 2 + 1) * Real.log h := by
  have hc : (usableRadialIndices h).card ≤ usableDyadicIndex (h ^ (5000 : ℝ)) + 1 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hc' : ((usableRadialIndices h).card : ℝ) ≤
      (usableDyadicIndex (h ^ (5000 : ℝ)) : ℝ) + 1 := by exact_mod_cast hc
  have hb : (1 : ℝ) < 2 := by norm_num
  have hpow : 1 ≤ h ^ (5000 : ℝ) := Real.one_le_rpow hh (by norm_num)
  have hd : (usableDyadicIndex (h ^ (5000 : ℝ)) : ℝ) ≤ 5000 / Real.log 2 * Real.log h := by
    refine (Nat.floor_le (Real.logb_nonneg hb hpow)).trans_eq ?_
    rw [Real.logb, Real.log_rpow (zero_lt_one.trans_le hh)]
    ring
  linarith only [hc', hd, hl]

theorem usable_unitsK_bounds {A h : ℝ} (hA : 1 ≤ A) (hl : 1 ≤ Real.log h) (hh : 1 ≤ h) :
    1 ≤ (unitsK A h : ℝ) ∧ A * Real.log h ≤ (unitsK A h : ℝ) ∧
      (unitsK A h : ℝ) ≤ (A + 1) * h := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hlog : Real.log h ≤ h := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hh)).trans (by
    linarith)
  have hk : A * Real.log h ≤ (unitsK A h : ℝ) := Nat.le_ceil _
  have hk' : (unitsK A h : ℝ) < A * Real.log h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hprod := mul_le_mul_of_nonneg_left hl hA₀
  have hprod' := mul_le_mul_of_nonneg_left hlog hA₀
  constructor
  · linarith only [hk, hprod, hA]
  · refine ⟨hk, ?_⟩
    rw [add_mul, one_mul]
    linarith only [hk', hprod', hh]

theorem usable_selected_length_bounds {A h s C : ℝ} (hA : 1 ≤ A) (hl : 1 ≤ Real.log h)
    (hh : 2 ≤ h) (hC : 1 ≤ C) (hCh : 4 * C * (A + 1) ≤ h)
    (hs : h ^ (100 : ℝ) ≤ s) (hs' : s ≤ h ^ (4000 : ℝ)) :
    2 * h ≤ unitsK A h * s ∧ 4 * (C * (unitsK A h * s)) ≤ h ^ (5000 : ℝ) := by
  have hh₁ : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 2).trans hh
  have hh₀ : 0 ≤ h := zero_le_one.trans hh₁
  obtain ⟨hk, _, hk'⟩ := usable_unitsK_bounds hA hl hh₁
  have hs₀ : 0 ≤ s := (Real.rpow_nonneg hh₀ _).trans hs
  constructor
  · calc
      2 * h ≤ h ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hh hh₀]
      _ = h ^ (2 : ℝ) := by norm_cast
      _ ≤ h ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num)
      _ ≤ s := hs
      _ ≤ unitsK A h * s := le_mul_of_one_le_left hs₀ hk
  · have hC₀ : 0 ≤ C := zero_le_one.trans hC
    calc
      4 * (C * (unitsK A h * s)) ≤ 4 * (C * (((A + 1) * h) * h ^ (4000 : ℝ))) := by gcongr
      _ = (4 * C * (A + 1)) * (h * h ^ (4000 : ℝ)) := by ring
      _ ≤ h * (h * h ^ (4000 : ℝ)) := by gcongr
      _ = h ^ (4002 : ℝ) := by
        calc
          _ = h ^ (1 : ℝ) * (h ^ (1 : ℝ) * h ^ (4000 : ℝ)) := by simp only [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hh₁),
            ← Real.rpow_add (zero_lt_one.trans_le hh₁)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num)

theorem usable_rpow_ge_linear {x α : ℝ} (hα : 0 ≤ α) {d : ℕ} (hx : (2 : ℝ) ^ d ≤ x) :
    min (1 / 2) (α * Real.log 2) * ((d : ℝ) + 2) ≤ x ^ α := by
  let q := min (1 / 2) (α * Real.log 2)
  have hq₁ : q ≤ 1 / 2 := min_le_left _ _
  have hq₂ : q ≤ α * Real.log 2 := min_le_right _ _
  have hq₃ := mul_le_mul_of_nonneg_right hq₂ (Nat.cast_nonneg d)
  have hpos : 0 < (2 : ℝ) ^ d := by positivity
  calc
    _ ≤ 1 + α * Real.log 2 * d := by
      change q * ((d : ℝ) + 2) ≤ _
      linarith only [hq₁, hq₃]
    _ ≤ Real.exp (α * Real.log ((2 : ℝ) ^ d)) := by
      rw [Real.log_pow]
      rw [show α * Real.log 2 * (d : ℝ) = α * ((d : ℝ) * Real.log 2) by ring, add_comm]
      exact Real.add_one_le_exp _
    _ = ((2 : ℝ) ^ d) ^ α := by rw [Real.rpow_def_of_pos hpos, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow hpos.le hx hα

theorem usable_absorb_chernoff {A h θ density D L cardJ : ℝ} {k : ℕ}
    (hθ : 0 < θ) (hdensity : 0 < density) (hl : 1 ≤ Real.log h)
    (hL : density * Real.log h ≤ L) (hJ : cardJ ≤ D * Real.log h)
    (hk : A * Real.log h ≤ (k : ℝ))
    (hA : 4 / θ * (2 * D + (Real.log 4 + 1) / density) ≤ A) :
    4 * Real.exp (-(θ * k * L / 4) + cardJ * (2 * L)) ≤
      Real.exp (-(Real.log h ^ 2)) := by
  let B := (Real.log 4 + 1) / density
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hlog : 0 ≤ Real.log h := zero_le_one.trans hl
  have hL₀ : 0 ≤ L := (mul_nonneg hdensity.le hlog).trans hL
  have hcoef : 2 * D + B ≤ θ * A / 4 := by
    have hc := mul_le_mul_of_nonneg_left hA (div_nonneg hθ.le (by norm_num : (0 : ℝ) ≤ 4))
    have he : θ / 4 * (4 / θ * (2 * D + B)) = 2 * D + B := by
      field_simp
    change θ / 4 * (4 / θ * (2 * D + B)) ≤ θ / 4 * A at hc
    rw [he] at hc
    linarith only [hc]
  have hcoef' : 2 * cardJ + B * Real.log h ≤ θ * k / 4 := by
    have h₁ := mul_le_mul_of_nonneg_right hcoef hlog
    have h₂ := mul_le_mul_of_nonneg_left hk (div_nonneg hθ.le (by norm_num : (0 : ℝ) ≤ 4))
    linarith only [h₁, h₂, hJ]
  have hneg : -(θ * k * L / 4) + cardJ * (2 * L) ≤ -(B * Real.log h * L) := by
    have hh := mul_le_mul_of_nonneg_right hcoef' hL₀
    linarith only [hh]
  have hB : B * density = Real.log 4 + 1 := div_mul_cancel₀ _ hdensity.ne'
  have hL' := mul_le_mul_of_nonneg_left hL (mul_nonneg hb hlog)
  have hsq : 1 ≤ Real.log h ^ 2 := one_le_pow₀ hl
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsq' := mul_le_mul_of_nonneg_left hsq hlog4
  have hsq'' : B * Real.log h * (density * Real.log h) =
      (Real.log 4 + 1) * Real.log h ^ 2 := by
    rw [show B * Real.log h * (density * Real.log h) = (B * density) * Real.log h ^ 2 by ring, hB]
  rw [hsq''] at hL'
  conv_lhs =>
    congr
    · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    · skip
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hneg, hL', hsq']

end FPPFluctuations.Usable
