/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit

/-! Exact decomposition of real signed terminal data in the bounded path action. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace C187.PassB

private theorem bounded_action_neg_le {L : ℕ} {W : KatoConfiguration L → ℝ}
    (hW : Measurable W) {B : ℝ} (hbound : ∀ x, |W x| ≤ B)
    (a : KatoConfiguration L) (ω : BrownianConfigurationPaths L) {t : ℝ} (ht : 0 ≤ t) :
    -continuousConfigBrownianAction a t W ω ≤ B * t := by
  let μ : Measure ℝ := volume.restrict (Icc 0 t)
  let w (s : ℝ) := W (continuousConfigBrownian a s.toNNReal ω)
  have hμ : μ univ = ENNReal.ofReal t := by
    rw [show μ univ = volume (Icc 0 t) from Measure.restrict_apply_univ _,
      Real.volume_Icc, sub_zero]
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable w := hW.comp
    ((continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal).measurable
  have hi : Integrable w μ := (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hbound _)
  have hle : (∫ _ : ℝ, -B ∂μ) ≤ ∫ s, w s ∂μ :=
    integral_mono (integrable_const _) hi (fun s => (abs_le.mp (hbound _)).1)
  rw [integral_const, measureReal_def, hμ, ENNReal.toReal_ofReal ht, smul_eq_mul] at hle
  change -(∫ s, w s ∂μ) ≤ B * t
  linarith only [hle, mul_comm t B]

private theorem integrable_bounded_weighted_terminal {L : ℕ} {W F : KatoConfiguration L → ℝ}
    (hW : Measurable W) {B A : ℝ} (hbound : ∀ x, |W x| ≤ B)
    (hF : Measurable F) (hFbound : ∀ x, |F x| ≤ A)
    (a : KatoConfiguration L) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => Real.exp (-continuousConfigBrownianAction a t W ω) *
      F (continuousConfigBrownian a t.toNNReal ω)) (configBrownianMeasure L) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 t)
  let μ := configBrownianMeasure L
  let path (z : BrownianConfigurationPaths L × ℝ) :=
    continuousConfigBrownian a z.2.toNNReal z.1
  have hp : Measurable path := (measurable_continuousConfigBrownian a).comp
    (measurable_snd.real_toNNReal.prodMk measurable_fst)
  have hA : Measurable (continuousConfigBrownianAction a t W) :=
    (hW.comp hp).stronglyMeasurable.integral_prod_right' (ν := ν) |>.measurable
  have hT : Measurable (fun ω => continuousConfigBrownian a t.toNNReal ω) :=
    hp.comp (measurable_id.prodMk (measurable_const (a := t)))
  refine (integrable_const (Real.exp (B * t) * A) : Integrable _ μ).mono'
    ((hA.neg.exp).mul (hF.comp hT)).aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by
    change ‖Real.exp (-continuousConfigBrownianAction a t W ω) *
      F (continuousConfigBrownian a t.toNNReal ω)‖ ≤ Real.exp (B * t) * A
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul (Real.exp_le_exp.mpr (bounded_action_neg_le hW hbound a ω ht))
      (hFbound _) (abs_nonneg _) (Real.exp_pos _).le

/-- The actual native weighted expectation for a bounded signed terminal
is exactly the difference of its positive and negative terminal parts. -/
theorem continuousConfigBrownianFeynmanKacValue_signedParts {L : ℕ}
    {W F : KatoConfiguration L → ℝ} (hW : Measurable W) {B A : ℝ}
    (hbound : ∀ x, |W x| ≤ B) (hF : Measurable F) (hFbound : ∀ x, |F x| ≤ A)
    (a : KatoConfiguration L) {t : ℝ} (ht : 0 ≤ t) :
    continuousConfigBrownianFeynmanKacValue a t W F =
      continuousConfigBrownianFeynmanKacValue a t W (fun x => max (F x) 0) -
      continuousConfigBrownianFeynmanKacValue a t W (fun x => max (-F x) 0) := by
  have hplus (x : KatoConfiguration L) : |max (F x) 0| ≤ A := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hFbound x)
  have hminus (x : KatoConfiguration L) : |max (-F x) 0| ≤ A := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hFbound x)
  have hp := integrable_bounded_weighted_terminal hW hbound (hF.max measurable_const) hplus a ht
  have hm := integrable_bounded_weighted_terminal hW hbound (hF.neg.max measurable_const)
      hminus a ht
  unfold continuousConfigBrownianFeynmanKacValue
  refine Eq.trans ?_ (integral_sub hp hm)
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    let b := F (continuousConfigBrownian a t.toNNReal ω)
    let q := Real.exp (-continuousConfigBrownianAction a t W ω)
    change q * b = q * max b 0 - q * max (-b) 0
    by_cases hb : 0 ≤ b
    · rw [max_eq_left hb, max_eq_right (neg_nonpos.mpr hb), mul_zero, sub_zero]
    · have hb' : b ≤ 0 := le_of_not_ge hb
      rw [max_eq_right hb', max_eq_left (neg_nonneg.mpr hb'), mul_zero, mul_neg, zero_sub, neg_neg]

end C187.PassB
