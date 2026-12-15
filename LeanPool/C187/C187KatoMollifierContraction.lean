/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.C187.C187KatoLift
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging translations against a probability measure contracts the
absolute planar Kato modulus at every time. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

/-- The convolution of the potential with the given averaging measure. -/
noncomputable def probabilityTranslateAverage (ν : Measure KatoPlane)
    (w : KatoPlane → ℝ) (x : KatoPlane) : ℝ :=
  ∫ a, w (x-a) ∂ν

theorem measurable_probabilityTranslateAverage (ν : Measure KatoPlane)
    [IsProbabilityMeasure ν] {w : KatoPlane → ℝ} (hw : Measurable w) :
    Measurable (probabilityTranslateAverage ν w) := by
  have h : Measurable (fun p : KatoPlane × KatoPlane => w (p.1-p.2)) :=
    hw.comp (measurable_fst.sub measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem translated_heat_average (w : KatoPlane → ℝ) (s : ℝ)
    (c a : KatoPlane) :
    (∫⁻ z : KatoPlane, relativeHeat s (c-z) * ENNReal.ofReal |w (z-a)|) =
      pairHeatAverage w s (c-a) := by
  let F (z : KatoPlane) := relativeHeat s ((c-a)-z) * ENNReal.ofReal |w z|
  have he : MeasurableEmbedding (fun z : KatoPlane => z + -a) :=
    (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding
  have hm := measurePreserving_add_right (volume : Measure KatoPlane) (-a)
  have h := hm.lintegral_comp_emb he F
  change (∫⁻ z : KatoPlane, F (z + -a)) = pairHeatAverage w s (c-a) at h
  simpa only [F, ← sub_eq_add_neg, sub_sub_sub_cancel_right] using h

theorem pairHeatAverage_probabilityTranslate_le
    (ν : Measure KatoPlane) [IsProbabilityMeasure ν]
    {w : KatoPlane → ℝ} (hw : Measurable w) (s : ℝ) (c : KatoPlane) :
    pairHeatAverage (probabilityTranslateAverage ν w) s c ≤
      ∫⁻ a, pairHeatAverage w s (c-a) ∂ν := by
  let A (z a : KatoPlane) := ENNReal.ofReal |w (z-a)|
  let H (z : KatoPlane) := relativeHeat s (c-z)
  have hA : Measurable (Function.uncurry A) := by
    unfold Function.uncurry A
    fun_prop
  have hH : Measurable H := by
    unfold H relativeHeat
    fun_prop
  have hProb (z : KatoPlane) : ENNReal.ofReal |probabilityTranslateAverage ν w z| ≤
      ∫⁻ a, A z a ∂ν := by
    simpa only [probabilityTranslateAverage, A, Real.eNorm_eq_ofReal_abs] using
      (eNorm_integral_le_lintegral_eNorm (μ := ν) (fun a => w (z-a)))
  have hHA : Measurable (Function.uncurry (fun z a => H z * A z a)) :=
    (hH.comp measurable_fst).mul hA
  calc
    _ ≤ ∫⁻ z, H z * (∫⁻ a, A z a ∂ν) :=
      lintegral_mono (fun z => mul_le_mul_right (hProb z) (H z))
    _ = ∫⁻ z, ∫⁻ a, H z * A z a ∂ν :=
      lintegral_congr (fun z => (lintegral_const_mul (H z) (hA.of_uncurry_left)).symm)
    _ = ∫⁻ a, (∫⁻ z, H z * A z a) ∂ν := lintegral_lintegral_swap hHA.aemeasurable
    _ = _ := lintegral_congr (translated_heat_average w s c)

theorem planarKato_probabilityTranslateAverage_le
    (ν : Measure KatoPlane) [IsProbabilityMeasure ν] {w : KatoPlane → ℝ}
    (hw : Measurable w) (T : ℝ) :
    planarKato (probabilityTranslateAverage ν w) T ≤ planarKato w T := by
  refine iSup_le fun c => ?_
  have hPair : Measurable (fun p : (ℝ × KatoPlane) × KatoPlane =>
      relativeHeat p.1.1 ((c-p.1.2)-p.2) * ENNReal.ofReal |w p.2|) := by
    unfold relativeHeat
    fun_prop
  have hM : Measurable (Function.uncurry (fun s a => pairHeatAverage w s (c-a))) :=
    hPair.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ s in Ioc 0 T, ∫⁻ a, pairHeatAverage w s (c-a) ∂ν :=
      lintegral_mono (fun s => pairHeatAverage_probabilityTranslate_le ν hw s c)
    _ = ∫⁻ a, (∫⁻ s in Ioc 0 T, pairHeatAverage w s (c-a)) ∂ν :=
      lintegral_lintegral_swap hM.aemeasurable
    _ ≤ ∫⁻ _, planarKato w T ∂ν := lintegral_mono fun a =>
      le_iSup (fun c => ∫⁻ s in Ioc 0 T, pairHeatAverage w s c) (c-a)
    _ = _ := by simp

theorem probabilityTranslateAverage_mem_planarKato
    (ν : Measure KatoPlane) [IsProbabilityMeasure ν] {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (planarKato (probabilityTranslateAverage ν w)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKato
    (fun _ => bot_le) (planarKato_probabilityTranslateAverage_le ν hw)

end C187.PassB
