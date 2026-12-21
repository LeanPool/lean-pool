/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Lemma45Dyadic
import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.GaussianRegimes

/-! # The bounded-parameter case of [DZ, Lemma 4.5]

If the drifts are bounded by `D₀` and the `Y`-event `M₀` has mass at least `η`, then
`X(1) < Y(1) + 1` holds on `M₀` with conditional probability at most `1 - c`, for some
`c = c(v, D₀, η) > 0`. This handles `ε` bounded away from `0`, where the dyadic argument gives
nothing. -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

open KPZDirectedLandscape.Brownian

/-- The value at time `1` in terms of the standardized half. -/
private theorem large_eval_one {v : ℝ≥0} (hv : 0 < v) (a : ℝ) (f : C(ℝ, ℝ)) :
    f 1 = a + √(v : ℝ) * posHalf v a f 1 := by
  have h := eq_posHalf hv a f 1
  simpa using h

private theorem large_measurable_eval (v : ℝ≥0) (a : ℝ) :
    Measurable fun f : C(ℝ, ℝ) => posHalf v a f 1 :=
  (show Measurable fun w : C(ℝ≥0, ℝ) => w 1 from (continuous_eval_const _).measurable).comp
    (measurable_posHalf v a)

/-- **Bounded-parameter estimate.** -/
theorem lemma45_large_bound {v : ℝ≥0} (hv : 0 < v) {D0 η : ℝ} (hD0 : 0 ≤ D0) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (aX aY : ℝ) (M0 : Set C(ℝ, ℝ)), MeasurableSet M0 →
      |aX| ≤ D0 → |aY| ≤ D0 → ENNReal.ofReal η ≤ (brownianLaw v aY : Measure C(ℝ, ℝ)) M0 →
      ((brownianLaw v aX : Measure C(ℝ, ℝ)).prod (brownianLaw v aY : Measure C(ℝ, ℝ)))
        ({p | p.1 1 < p.2 1 + 1} ∩ univ ×ˢ M0) ≤
        ENNReal.ofReal (1 - c) * (brownianLaw v aY : Measure C(ℝ, ℝ)) M0 := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  set x : ℝ := 1 / 2 + log (2 / η) with hx_def
  have hx0 : 0 ≤ x := by
    have : 0 ≤ log (2 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    linarith
  set K : ℝ := D0 + √(v : ℝ) * x with hK_def
  set y : ℝ := (K + 1 + D0) / √(v : ℝ) with hy_def
  have hy0 : 0 ≤ y := by
    rw [hy_def]
    have : 0 ≤ K := by positivity
    positivity
  set p : ℝ := exp (-2 * (1 - -y) ^ 2) / 3 with hp_def
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp_def, div_le_one (by norm_num)]
    have : exp (-2 * (1 - -y) ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    linarith
  refine ⟨p / 2, by positivity, by linarith, ?_⟩
  intro aX aY M0 hM0 hX hY hνM0
  set μ : Measure C(ℝ, ℝ) := (brownianLaw v aX : Measure C(ℝ, ℝ)) with hμ_def
  set ν : Measure C(ℝ, ℝ) := (brownianLaw v aY : Measure C(ℝ, ℝ)) with hν_def
  -- Upper tail of `Y(1)`.
  have hYtail : ν {g | K < g 1} ≤ ENNReal.ofReal (η / 2) := by
    have hlaw := (isPreBrownianReal_posHalf hv aY).hasLaw_eval 1
    calc ν {g | K < g 1} ≤ ν ((fun g => posHalf v aY g 1) ⁻¹' Ici x) := by
          refine measure_mono fun g (hg : K < g 1) => ?_
          simp only [mem_preimage, mem_Ici]
          rw [large_eval_one hv aY g, hK_def] at hg
          have : aY ≤ D0 := (abs_le.1 hY).2
          by_contra h
          rw [not_le] at h
          nlinarith
      _ = gaussianReal 0 1 (Ici x) := by
          rw [← Measure.map_apply (large_measurable_eval v aY) measurableSet_Ici, hlaw.map_eq]
      _ ≤ ENNReal.ofReal (exp (-x + 1 / 2)) := gaussianReal_Ici_le_exp (by simp) x
      _ = ENNReal.ofReal (η / 2) := by
          congr 1
          rw [hx_def, show -(1 / 2 + log (2 / η)) + 1 / 2 = -log (2 / η) by ring, exp_neg,
            exp_log (by positivity), inv_div]
  -- Lower bound for the upper tail of `X(1)`.
  have hXtail : ENNReal.ofReal p ≤ μ {f | K + 1 ≤ f 1} := by
    have hlaw : HasLaw (fun f : C(ℝ, ℝ) => -posHalf v aX f 1) (gaussianReal 0 1) μ :=
      (isPreBrownianReal_posHalf hv aX).neg.hasLaw_eval 1
    have hm : Measurable fun f : C(ℝ, ℝ) => -posHalf v aX f 1 := (large_measurable_eval v aX).neg
    have hS : MeasurableSet {f : C(ℝ, ℝ) | -y ≤ -posHalf v aX f 1} :=
      measurableSet_le measurable_const hm
    have hup : μ {f : C(ℝ, ℝ) | -y ≤ -posHalf v aX f 1} ≤ ENNReal.ofReal (1 - p) := by
      calc μ {f : C(ℝ, ℝ) | -y ≤ -posHalf v aX f 1}
          = μ ((fun f : C(ℝ, ℝ) => -posHalf v aX f 1) ⁻¹' Ici (-y)) := rfl
        _ = gaussianReal 0 1 (Ici (-y)) := by
            rw [← Measure.map_apply hm measurableSet_Ici, hlaw.map_eq]
        _ ≤ ENNReal.ofReal (1 - p) :=
            gaussianReal_Ici_le_one_sub (by simp) (by simp; norm_num) (by linarith)
    calc ENNReal.ofReal p = 1 - ENNReal.ofReal (1 - p) := by
          rw [ENNReal.ofReal_sub _ hp0.le, ENNReal.ofReal_one,
            ENNReal.sub_sub_cancel ENNReal.one_ne_top (by simpa using hp1)]
      _ ≤ 1 - μ {f : C(ℝ, ℝ) | -y ≤ -posHalf v aX f 1} := tsub_le_tsub_left hup 1
      _ = μ {f : C(ℝ, ℝ) | -y ≤ -posHalf v aX f 1}ᶜ := (prob_compl_eq_one_sub hS).symm
      _ ≤ μ {f | K + 1 ≤ f 1} := by
          refine measure_mono fun f hf => ?_
          simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hf
          simp only [mem_ofPred_eq]
          rw [large_eval_one hv aX f]
          have : -D0 ≤ aX := (abs_le.1 hX).1
          have hyv : √(v : ℝ) * y = K + 1 + D0 := by
            rw [hy_def]
            field_simp
          nlinarith
  -- Sections of the product event.
  have hA : MeasurableSet ({p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 1 < p.2 1 + 1} ∩ univ ×ˢ M0) := by
    refine (measurableSet_lt ?_ ?_).inter (MeasurableSet.univ.prod hM0)
    · exact (continuous_eval_const (1 : ℝ)).measurable.comp measurable_fst
    · exact ((continuous_eval_const (1 : ℝ)).measurable.comp measurable_snd).add_const _
  have hKm : MeasurableSet {g : C(ℝ, ℝ) | K < g 1} :=
    measurableSet_lt measurable_const (continuous_eval_const (1 : ℝ)).measurable
  have hsec : ∀ g : C(ℝ, ℝ),
      μ ((fun f => (f, g)) ⁻¹' ({p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 1 < p.2 1 + 1} ∩ univ ×ˢ M0)) ≤
        M0.indicator (fun _ => ENNReal.ofReal (1 - p)) g +
          {g : C(ℝ, ℝ) | K < g 1}.indicator (fun _ => ENNReal.ofReal p) g := by
    intro g
    by_cases hg : g ∈ M0
    · rw [indicator_of_mem hg]
      by_cases hK : K < g 1
      · rw [indicator_of_mem (show g ∈ {g : C(ℝ, ℝ) | K < g 1} from hK),
          ← ENNReal.ofReal_add (by linarith) hp0.le, sub_add_cancel, ENNReal.ofReal_one]
        exact prob_le_one
      · rw [indicator_of_notMem (show g ∉ {g : C(ℝ, ℝ) | K < g 1} from hK), add_zero]
        have hKm' : MeasurableSet {f : C(ℝ, ℝ) | K + 1 ≤ f 1} :=
          measurableSet_le measurable_const (continuous_eval_const (1 : ℝ)).measurable
        calc μ ((fun f => (f, g)) ⁻¹'
              ({p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 1 < p.2 1 + 1} ∩ univ ×ˢ M0))
            ≤ μ {f : C(ℝ, ℝ) | K + 1 ≤ f 1}ᶜ := by
              refine measure_mono fun f hf => ?_
              simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq] at hf
              simp only [mem_compl_iff, mem_ofPred_eq, not_le]
              rw [not_lt] at hK
              linarith [hf.1]
          _ = 1 - μ {f : C(ℝ, ℝ) | K + 1 ≤ f 1} := prob_compl_eq_one_sub hKm'
          _ ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left hXtail 1
          _ = ENNReal.ofReal (1 - p) := by
              rw [ENNReal.ofReal_sub _ hp0.le, ENNReal.ofReal_one]
    · refine le_trans (le_of_eq ?_) (zero_le)
      refine measure_mono_null (fun f hf => ?_) measure_empty
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and] at hf
      exact absurd hf.2 hg
  calc (μ.prod ν) ({p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 1 < p.2 1 + 1} ∩ univ ×ˢ M0)
      = ∫⁻ g, μ ((fun f => (f, g)) ⁻¹'
          ({p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.1 1 < p.2 1 + 1} ∩ univ ×ˢ M0)) ∂ν :=
        Measure.prod_apply_symm hA
    _ ≤ ∫⁻ g, (M0.indicator (fun _ => ENNReal.ofReal (1 - p)) g +
          {g : C(ℝ, ℝ) | K < g 1}.indicator (fun _ => ENNReal.ofReal p) g) ∂ν :=
        lintegral_mono hsec
    _ = ENNReal.ofReal (1 - p) * ν M0 + ENNReal.ofReal p * ν {g : C(ℝ, ℝ) | K < g 1} := by
        rw [lintegral_add_left (measurable_const.indicator hM0), lintegral_indicator_const hM0,
          lintegral_indicator_const hKm]
    _ ≤ ENNReal.ofReal (1 - p) * ν M0 + ENNReal.ofReal (p / 2) * ν M0 := by
        refine add_le_add_right ?_ _
        calc ENNReal.ofReal p * ν {g : C(ℝ, ℝ) | K < g 1}
            ≤ ENNReal.ofReal p * ENNReal.ofReal (η / 2) := by gcongr
          _ = ENNReal.ofReal (p / 2) * ENNReal.ofReal η := by
              rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
          _ ≤ ENNReal.ofReal (p / 2) * ν M0 := by gcongr
    _ = ENNReal.ofReal (1 - p / 2) * ν M0 := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity)]
        congr 2
        ring

end KPZIdentification.DZ.Brownian
