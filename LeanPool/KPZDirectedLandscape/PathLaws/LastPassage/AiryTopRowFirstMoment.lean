/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Airy top row first moment -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

/-- The one-point tail input of DOV T:TW-airy implies the first absolute moment
needed for the Birkhoff argument in DOV P:uniq-sheet. -/
theorem integrable_of_abs_tail_rpow_three_halves {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (htail : ∀ t : ℝ, 1 ≤ t →
      μ.real {ω | t < |f ω|} ≤ K * Real.exp (-c * t ^ ((3 : ℝ) / 2))) :
    Integrable f μ := by
  let g : ℝ → ℝ := fun t => (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t +
    K * Real.exp (-c * t)
  -- The bounded initial interval and exponential tail have finite integrals.
  have hg : IntegrableOn g (Ioi 0) := by
    have hi : Integrable (fun t : ℝ => (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) :=
      (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    exact hi.integrableOn.add ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul K)
  have hg0 : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
      (mul_nonneg hK.le (Real.exp_nonneg _))
  -- Layer cake reduces the first moment to the integral of the tail.
  have hbound : (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) := by
    rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall fun ω => abs_nonneg _)
      (continuous_abs.measurable.comp hf).aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t ≤ 1
    · have hprob : μ {ω | t < |f ω|} ≤ 1 := by
        calc
          μ {ω | t < |f ω|} ≤ μ univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      have hg1 : 1 ≤ g t := by
        have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, h⟩
        simp only [g, indicator_of_mem hmem]
        linarith [mul_nonneg hK.le (Real.exp_nonneg (-c * t))]
      exact hprob.trans (by simpa using ENNReal.ofReal_le_ofReal hg1)
    · have ht1 : 1 ≤ t := le_of_not_ge h
      have hp : t ≤ t ^ ((3 : ℝ) / 2) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 (show (1 : ℝ) ≤ 3 / 2
          by norm_num)
      have he : K * Real.exp (-c * t ^ ((3 : ℝ) / 2)) ≤ K * Real.exp (-c * t) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        apply Real.exp_le_exp.mpr
        nlinarith
      have hm : μ {ω | t < |f ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * t)) := by
        rw [← ofReal_measureReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal ((htail t ht1).trans he)
      apply hm.trans
      apply ENNReal.ofReal_le_ofReal
      dsimp [g]
      linarith [Set.indicator_nonneg (s := Icc (0 : ℝ) 1) (f := fun _ => (1 : ℝ)) (fun _ _
        => zero_le_one) t]
  -- The finite majorant yields a finite norm integral for the original function.
  have hfinite : (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) < ∞ :=
    lt_of_le_of_lt hbound ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg0)).1 hg.2)
  have habs : Integrable (fun ω => |f ω|) μ :=
    ⟨(continuous_abs.measurable.comp hf).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω => abs_nonneg _)).2 hfinite⟩
  exact (integrable_norm_iff hf.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using
    habs)

/-- At time zero the DOV T:TW-airy one-point bound supplies the integrability
required for the Birkhoff call in DOV P:uniq-sheet, for any probability law on
continuous real curves satisfying that bound. -/
theorem continuousCurve_time_zero_integrable_of_abs_tail
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ] {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c)
    (htail : ∀ t : ℝ, 1 ≤ t →
      μ.real {f | t < |f 0|} ≤ K * Real.exp (-c * t ^ ((3 : ℝ) / 2))) :
    Integrable (fun f : C(ℝ, ℝ) => f 0) μ := by
  -- Evaluation at zero is measurable, so the general tail lemma applies.
  exact integrable_of_abs_tail_rpow_three_halves μ _
    (ContinuousMap.measurable_eval 0) hK hc htail
