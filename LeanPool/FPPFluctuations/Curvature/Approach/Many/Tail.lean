/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Conversion of the spaced-list bound to a power of the system size. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPCurvature

theorem many_step_constant (C δ : ℝ) (hC : 0 < C) :
    ∃ ξ : ℝ, 0 < ξ ∧
      (1 / 2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal C ^ (1 / 2 : ℝ) * ENNReal.ofReal ξ ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.exp (-(4 * Real.log 4 / δ))) := by
  let q := Real.exp (-(4 * Real.log 4 / δ))
  let a := 2 * Real.sqrt C
  have ha : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr hC)
  have hq : 0 < q := Real.exp_pos _
  let v := q / a
  have hv : 0 < v := div_pos hq ha
  have hsqrt (u : ℝ) (hu : 0 ≤ u) :
      ENNReal.ofReal u ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt u) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hu (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_eq_rpow]
  refine ⟨v ^ 2, sq_pos_of_pos hv, ?_⟩
  rw [hsqrt C hC.le, hsqrt _ (sq_nonneg _), Real.sqrt_sq hv.le,
    show (1 / 2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul ha.le]
  change ENNReal.ofReal (a * v) = ENNReal.ofReal q
  rw [show a * v = q by dsimp [v]; field_simp]

theorem many_log_tendsto : Tendsto (fun k : ℕ => Real.log ((k ^ 20 : ℕ) : ℝ)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  simpa only [Nat.cast_pow, Real.rpow_natCast, Function.comp_def] using
    (tendsto_rpow_atTop (show (0 : ℝ) < (20 : ℕ) by norm_num)).comp
      tendsto_natCast_atTop_atTop

theorem many_tail_decay (δ a : ℝ) (hδ : 0 < δ) (ha : 0 < a) {b : ℕ} (hb : 0 < b) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 20 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ R : ℕ,
      a * Real.log ((k ^ 20 : ℕ) : ℝ) ≤ R →
      1 ≤ δ / 4 * (δ * R / (4 * b)) ∧
      Real.exp (-(δ * R / (4 * b)) * Real.log 2) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (-e) := by
  let β := δ * a / (4 * b) * Real.log 2
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < β := by dsimp only [β]; positivity
  let e := min 20 β
  have hq : 0 < δ / 4 * (δ * a / (4 * b)) := by positivity
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (many_log_tendsto.eventually_ge_atTop (1 / (δ / 4 * (δ *
    a / (4 * b)))))
  refine ⟨e, lt_min (by norm_num) hβ, min_le_left _ _, max 1 k₀, ?_⟩
  intro k hk R hR
  have hkn : 1 ≤ k := (le_max_left ..).trans hk
  let n : ℝ := ((k ^ 20 : ℕ) : ℝ)
  have hn : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast (Nat.one_le_pow 20 k (by omega))
  have hl := Real.log_nonneg hn
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hδ.le)
    (show (0 : ℝ) ≤ 4 * b by positivity)
  have he : δ * (a * Real.log n) / (4 * b) = δ * a / (4 * b) * Real.log n := by ring
  change δ * (a * Real.log n) / (4 * b) ≤ _ at hm
  rw [he] at hm
  constructor
  · have h₁ := (div_le_iff₀ hq).mp (hk₀ k ((le_max_right ..).trans hk))
    change (1 : ℝ) ≤ Real.log n * (δ / 4 * (δ * a / (4 * b))) at h₁
    calc
      (1 : ℝ) ≤ δ / 4 * (δ * a / (4 * b) * Real.log n) := by linarith only [h₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  · rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -β * Real.log n := by
        dsimp only [β]
        nlinarith only [mul_le_mul_of_nonneg_right hm hlog.le]
      _ ≤ _ := by
        rw [mul_comm (Real.log n)]
        exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right 20 β)) hl

open Classical in
/-- A filtered count is controlled by the original count integrated over any event containing
the occurrence of a positive filtered count, almost surely. -/
theorem many_lintegral_filter_card_le {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Finset α) (test : Ω → α → Prop) (B : Set Ω) (hB : MeasurableSet B)
    (h : ∀ᵐ ω ∂P, (∃ z ∈ Z ω, test ω z) → ω ∈ B) :
    (∫⁻ ω, ((Z ω).filter (test ω)).card ∂P) ≤ ∫⁻ ω in B, (Z ω).card ∂P := by
  rw [← lintegral_indicator hB]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  by_cases hmem : x ∈ B
  · rw [indicator_of_mem hmem]
    exact_mod_cast (Finset.card_filter_le (Z x) (test x))
  · have he : (Z x).filter (test x) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun z hz ht => hmem (hx ⟨z, hz, ht⟩)
    simp only [he, Finset.card_empty, Nat.cast_zero, indicator_of_notMem hmem, le_refl]

end FPPCurvature
