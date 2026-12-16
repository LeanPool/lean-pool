/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Marginal bounds at the grid thresholds -/

public section

namespace FPPLattice

open MeasureTheory
open scoped ENNReal

theorem scLargeUpper_threshold_le {ρ C c : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hC : 0 < C) (hc : 0 < c) {n k s z Q b u : ℝ} (hk : 2 ≤ k) (hn : 4 ≤ n / k)
    (hs : 1 ≤ s) (hsk : s ≤ n / k + 1) (hz : 1 ≤ z) (hQ : c * z ^ 2 * n ^ ρ ≤ Q)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbC : C * (2 ^ ρ + 1 / c) * b ≤ 1) (hu : 0 ≤ u) :
    let m := min (k ^ ρ * u) (Real.sqrt (k ^ ρ * u))
    C * max (b * m) ((b * m) ^ 2) *
      (scPairWeight ρ (s / n) 0 * Q + z * max 1 ((s / n) ^ ((1 - ρ) / 4))) ≤ u * Q := by
  intro m
  have hk₀ : 0 < k := by linarith only [hk]
  have hnk : k ≤ n := by
    have := (le_div_iff₀ hk₀).mp hn
    linarith only [this, hk]
  have hn₀ := hk₀.trans_le hnk
  have hs₀ : 0 ≤ s / n := div_nonneg (by linarith only [hs]) hn₀.le
  have hsn : s / n ≤ 1 := by
    apply (div_le_iff₀ hn₀).mpr
    have hh := (div_le_iff₀ hk₀).mpr (show n ≤ (n / 2) * k by nlinarith only [hk, hn₀])
    rw [one_mul]
    linarith only [hsk, hh, hn, hnk, hk]
  have hks : s / n ≤ 2 / k := by
    rw [div_le_div_iff₀ hn₀ hk₀]
    have hn' := (le_div_iff₀ hk₀).mp hn
    have h := mul_le_mul_of_nonneg_right hsk hk₀.le
    rw [add_mul, div_mul_cancel₀ _ hk₀.ne'] at h
    linarith only [hn', h, hk]
  have hexp : 0 ≤ (1 - ρ) / 4 := by linarith only [hρ']
  have hm₁ : max 1 ((s / n) ^ ((1 - ρ) / 4)) = 1 :=
    max_eq_left (Real.rpow_le_one hs₀ hsn hexp)
  have hW : scPairWeight ρ (s / n) 0 ≤ 2 ^ ρ / k ^ ρ := by
    simp only [scPairWeight, scTimeFactor, ite_eq_left hsn, abs_zero, Real.sqrt_zero,
      mul_zero, add_zero]
    rw [← Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hk₀.le]
    exact Real.rpow_le_rpow hs₀ hks hρ.le
  have hkρ : 0 < k ^ ρ := Real.rpow_pos_of_pos hk₀ _
  have hnρ : k ^ ρ ≤ n ^ ρ := Real.rpow_le_rpow hk₀.le hnk hρ.le
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hQ₀ : 0 < Q := (show 0 < c * z ^ 2 * n ^ ρ by positivity).trans_le hQ
  have hzQ : z ≤ (1 / c) / k ^ ρ * Q := by
    have he : (1 / c) / k ^ ρ * Q = Q / (c * k ^ ρ) := by
      field_simp
    rw [he, le_div_iff₀ (mul_pos hc hkρ)]
    have hz' : z ≤ z ^ 2 := by nlinarith only [hz, sq_nonneg (z - 1)]
    calc
      _ = c * z * k ^ ρ := by ring
      _ ≤ c * z ^ 2 * k ^ ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' hc.le) hkρ.le
      _ ≤ c * z ^ 2 * n ^ ρ := mul_le_mul_of_nonneg_left hnρ (by positivity)
      _ ≤ _ := hQ
  have hbase : scPairWeight ρ (s / n) 0 * Q + z * max 1 ((s / n) ^ ((1 - ρ) / 4)) ≤
      ((2 ^ ρ + 1 / c) / k ^ ρ) * Q := by
    rw [hm₁, mul_one, add_div, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hW hQ₀.le) hzQ
  let r := k ^ ρ * u
  have hr : 0 ≤ r := mul_nonneg hkρ.le hu
  have hm : 0 ≤ m := le_min hr (Real.sqrt_nonneg _)
  have hbm : max (b * m) ((b * m) ^ 2) ≤ b * r := by
    have hms : m ^ 2 ≤ r := by
      rw [← Real.sq_sqrt hr]
      exact pow_le_pow_left₀ hm (min_le_right _ _) _
    have hb' : (b * m) ^ 2 ≤ b * m ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        nlinarith only [hb, hb₁, mul_le_mul_of_nonneg_left hb₁ hb.le])
        (sq_nonneg _)
    exact max_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le)
      (hb'.trans (mul_le_mul_of_nonneg_left hms hb.le))
  have hpos : 0 ≤ ((2 ^ ρ + 1 / c) / k ^ ρ) * Q := by positivity
  calc
    _ ≤ C * max (b * m) ((b * m) ^ 2) * (((2 ^ ρ + 1 / c) / k ^ ρ) * Q) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ C * (b * r) * (((2 ^ ρ + 1 / c) / k ^ ρ) * Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbm hC.le) hpos
    _ = (C * (2 ^ ρ + 1 / c) * b) * (u * Q) := by dsimp [r]; field_simp
    _ ≤ u * Q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hbC (mul_nonneg hu hQ₀.le)

theorem scLargeUpper_transfer_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T U : Ω → ℝ) {a B D v : ℝ} (hD : 0 < D) (hv : 2 * (1 + D) ≤ v) (hvB : v ≤ B)
    (hT : P {ω | a < T ω} ≤ ENNReal.ofReal (Real.exp (-v)))
    (hU : P {ω | U ω ≠ T ω} ≤ ENNReal.ofReal (D * Real.exp (-B))) :
    P {ω | a < U ω} ≤ ENNReal.ofReal (Real.exp (-(v / 2))) := by
  have hsub : {ω | a < U ω} ⊆ {ω | a < T ω} ∪ {ω | U ω ≠ T ω} := by
    intro ω hω
    by_cases he : U ω = T ω
    · left
      change a < U ω at hω
      change a < T ω
      exact he ▸ hω
    · exact Or.inr he
  have hB := Real.exp_le_exp.mpr (neg_le_neg hvB)
  have hE : 1 + D ≤ Real.exp (v / 2) := by linarith only [hv, Real.add_one_le_exp (v / 2)]
  calc
    _ ≤ P {ω | a < T ω} + P {ω | U ω ≠ T ω} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-v)) + ENNReal.ofReal (D * Real.exp (-B)) := add_le_add hT hU
    _ = ENNReal.ofReal (Real.exp (-v) + D * Real.exp (-B)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (-(v / 2))) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (1 + D) * Real.exp (-v) := by
          rw [add_mul, one_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hB hD.le) _
        _ ≤ Real.exp (v / 2) * Real.exp (-v) := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

end FPPLattice
