/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # DV airy rank tail mean -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

/-- The layer-cake first moment bound for the exponential tail in
Dauvergne–Virág Corollary 5.3. -/
theorem integrable_of_nonneg_exp_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (htail : ∀ t : ℝ, M < t → μ.real {ω | t < Y ω} ≤ C * Real.exp (-t / 5)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ M + 5 * C := by
  let f : ℝ → ℝ := fun t => Real.exp (-(1 : ℝ) / 5 * t) * C
  let H : ℝ → ℝ := (Ioc (0 : ℝ) M).indicator (fun _ => (1 : ℝ)) +
    (Ioi M).indicator f
  have hf : IntegrableOn f (Ioi M) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-(1 : ℝ) / 5) < 0) M).mul_const C
  have hfirst : Integrable ((Ioc (0 : ℝ) M).indicator (fun _ => (1 : ℝ))) :=
    (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  have hH : Integrable H := hfirst.add (hf.integrable_indicator measurableSet_Ioi)
  have hH0 : ∀ t, 0 ≤ H t := by
    intro t
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) t)
      (indicator_nonneg (fun x _ => mul_nonneg (Real.exp_nonneg _) hC) t)
  -- Layer cake compares the tail to the two pieces of the majorant.
  have hbound : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (H t) := by
    rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hY0) hY.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (H t) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        by_cases hm : t ≤ M
        · have htmem : t ∈ Ioc (0 : ℝ) M := ⟨ht, hm⟩
          have hHt : 1 ≤ H t := by
            simp only [H, indicator_of_mem htmem, Pi.add_apply]
            exact le_add_of_nonneg_right (indicator_nonneg (fun x _ => mul_nonneg (Real.exp_nonneg
              _) hC) t)
          exact (measure_mono (subset_univ _) |>.trans_eq measure_univ).trans (by
            simpa using ENNReal.ofReal_le_ofReal hHt)
        · have htmem : t ∈ Ioi M := lt_of_not_ge hm
          have htail' := ENNReal.ofReal_le_ofReal (htail t htmem)
          rw [ofReal_measureReal (measure_ne_top μ _)] at htail'
          apply htail'.trans
          apply ENNReal.ofReal_le_ofReal
          simp only [H, Pi.add_apply, indicator_of_mem htmem, f]
          have he : -(1 : ℝ) / 5 * t = -t / 5 := by ring
          rw [he, mul_comm C]
          exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => zero_le_one) t)
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  -- The majorant has finite integral, so the layer-cake integral is finite.
  have hfinite : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) < ∞ :=
    lt_of_le_of_lt hbound ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hH0)).1 hH.2)
  have hYint : Integrable Y μ := ⟨hY.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hY0)).2 hfinite⟩
  -- Convert the finite nonnegative integrals back to real expectations.
  have hreal : (∫ ω, Y ω ∂μ) ≤ ∫ t, H t := by
    apply ENNReal.ofReal_le_ofReal_iff (integral_nonneg hH0) |>.mp
    rw [ofReal_integral_eq_lintegral_ofReal hYint (Filter.Eventually.of_forall hY0),
      ofReal_integral_eq_lintegral_ofReal hH (Filter.Eventually.of_forall hH0)]
    exact hbound
  -- Integrate the bounded interval and exponential pieces separately.
  have hHint : (∫ t, H t) = M + 5 * C * Real.exp (-M / 5) := by
    change (∫ t, (Ioc (0 : ℝ) M).indicator (fun _ => (1 : ℝ)) t + (Ioi M).indicator f t) = _
    rw [
      integral_add hfirst (hf.integrable_indicator measurableSet_Ioi),
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi]
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hM, smul_eq_mul, mul_one]
    dsimp [f]
    rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num : (-(1 : ℝ) / 5) < 0)]
    have he : -(1 : ℝ) / 5 * M = -M / 5 := by ring
    rw [he]
    ring
  have hexp : Real.exp (-M / 5) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨hYint, hreal.trans ?_⟩
  rw [hHint]
  nlinarith [mul_nonneg hC (Real.exp_nonneg (-M / 5)), mul_nonneg hC (sub_nonneg.mpr hexp)]

/-- The normalized rank tail in Dauvergne–Virág Corollary 5.3 implies the
corresponding conditional mean bound. -/
theorem dv_airy_rank_mean_of_normalized_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (i : ℕ+) (Z : Ω → ℝ) (hZ : Measurable Z) (κ β C : ℝ)
    (_hκ : 0 ≤ κ) (hβ : 0 < β) (hC : 0 < C)
    (htail : ∀ m : ℝ, β * Real.log (i.val + 1) < m →
      μ.real {ω | m * (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
        |Z ω + κ * (i.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ C * Real.exp (-m / 5)) :
    Integrable Z μ ∧ |(∫ ω, Z ω ∂μ) + κ * (i.val : ℝ) ^ ((2 : ℝ) / 3)| ≤
      (β * Real.log (i.val + 1) + 5 * C) * (i.val : ℝ) ^ (-(1 : ℝ) / 3) := by
  let q : ℝ := (i.val : ℝ) ^ (-(1 : ℝ) / 3)
  let a : ℝ := κ * (i.val : ℝ) ^ ((2 : ℝ) / 3)
  let W : Ω → ℝ := fun ω => Z ω + a
  let Y : Ω → ℝ := fun ω => |W ω| / q
  have hi : 0 < (i.val : ℝ) := by exact_mod_cast i.pos
  have hq : 0 < q := Real.rpow_pos_of_pos hi _
  have hW : Measurable W := hZ.add measurable_const
  have hY : Measurable Y := (by simpa only [Y, Real.norm_eq_abs] using hW.norm.div_const q)
  have hM : 0 ≤ β * Real.log (i.val + 1) := by
    apply mul_nonneg hβ.le
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ i.val := by exact_mod_cast i.pos
    linarith
  -- Divide the error by its positive rank scale and apply the scalar bound.
  have hYtail (m : ℝ) (hm : β * Real.log (i.val + 1) < m) :
      μ.real {ω | m < Y ω} ≤ C * Real.exp (-m / 5) := by
    apply (measureReal_mono (μ := μ) (s₂ := {ω | m * q ≤ |W ω|}) ?_).trans
    · exact htail m hm
    · intro ω hω
      exact le_of_lt ((lt_div_iff₀ hq).mp hω)
  obtain ⟨hYint, hYmean⟩ := integrable_of_nonneg_exp_tail μ Y hY
    (fun ω => div_nonneg (abs_nonneg _) hq.le) _ C hM hC.le hYtail
  -- Restore the scale and use integrability of the absolute error.
  have habs : Integrable (fun ω => |W ω|) μ := by
    convert hYint.mul_const q using 1
    ext ω
    simp [Y, ne_of_gt hq]
  have hWint : Integrable W μ := (integrable_norm_iff hW.aestronglyMeasurable).mp (by
    simpa only [Real.norm_eq_abs] using habs)
  have hZint : Integrable Z μ := by
    convert hWint.sub (integrable_const a) using 1
    ext ω
    simp [W]
  -- Restore the scale in the bound and apply the integral norm inequality.
  have hmean : (∫ ω, |W ω| ∂μ) ≤ (β * Real.log (i.val + 1) + 5 * C) * q := by
    have hm := mul_le_mul_of_nonneg_right hYmean hq.le
    rw [← integral_mul_const] at hm
    simpa [Y, ne_of_gt hq] using hm
  refine ⟨hZint, ?_⟩
  have hn := norm_integral_le_integral_norm (μ := μ) W
  rw [show (∫ ω, W ω ∂μ) = (∫ ω, Z ω ∂μ) + a by
    simp [W, integral_add hZint (integrable_const a)]] at hn
  simpa only [Real.norm_eq_abs, W, a, q] using hn.trans hmean
