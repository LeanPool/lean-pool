/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.Pdf
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.TestIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Gaussian smoothing of the lagged minimum and the second and fourth derivative formulas. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private noncomputable def densityLowerMass (v : ℝ≥0) (t : ℝ) : ℝ :=
  ∫ y in Iic t, gaussianPDFReal 0 v y

private theorem density_hasDerivAt_lowerMass (v : ℝ≥0) (t : ℝ) :
    HasDerivAt (densityLowerMass v) (gaussianPDFReal 0 v t) t := by
  have hi := integrable_gaussianPDFReal 0 v
  have hc := (contDiff_gaussianPDFReal v).continuous
  have h := intervalIntegral.integral_hasDerivAt_right (a := t) (b := t) hi.intervalIntegrable
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (s : ℝ) : densityLowerMass v s =
      (∫ y in t..s, gaussianPDFReal 0 v y) + densityLowerMass v t := by
    dsimp only [densityLowerMass]
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    exact (sub_add_cancel _ _).symm
  exact (h.add_const _).congr_of_eventuallyEq (Eventually.of_forall he)

private theorem density_lowerMass_continuous (v : ℝ≥0) : Continuous (densityLowerMass v) :=
  continuous_iff_continuousAt.mpr fun t => (density_hasDerivAt_lowerMass v t).continuousAt

private theorem density_lowerMass_eq (v : ℝ≥0) (hv : v ≠ 0) (t : ℝ) :
    ∫ y, (Iio t).indicator (fun _ => (1 : ℝ)) y ∂gaussianReal 0 v = densityLowerMass v t := by
  let := nullSingletonClass_gaussianReal (μ := 0) hv
  change (∫ y, (Iio t).indicator (1 : ℝ → ℝ) y ∂gaussianReal 0 v) = _
  rw [integral_indicator_one measurableSet_Iio, measureReal_def]
  rw [measure_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 v)),
    gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg (f := gaussianPDFReal 0 v)
      (measurableSet_Iic (a := t)) (fun y _ => gaussianPDFReal_nonneg 0 v y)

private theorem density_lowerMass_abs_le (v : ℝ≥0) (hv : v ≠ 0) (t : ℝ) :
    |densityLowerMass v t| ≤ 1 := by
  rw [← density_lowerMass_eq v hv t, ← Real.norm_eq_abs]
  calc
    ‖∫ y, (Iio t).indicator (fun _ => (1 : ℝ)) y ∂gaussianReal 0 v‖ ≤
        ∫ _y : ℝ, (1 : ℝ) ∂gaussianReal 0 v := by
      exact norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y => by
        by_cases hy : y ∈ Iio t <;> simp [hy])
    _ = 1 := by simp

private theorem density_hasDerivAt_min (a b c y : ℝ) (hy : y ≠ a - b - c) :
    HasDerivAt (fun s => min a (b + (s + y)))
      ((Iio (a - b - c)).indicator (fun _ => (1 : ℝ)) y) c := by
  rcases lt_or_gt_of_ne hy with h | h
  · rw [indicator_of_mem (show y ∈ Iio (a - b - c) from h)]
    have hb : b + (c + y) < a := by linarith
    have hc : ∀ᶠ s in 𝓝 c, b + (s + y) < a :=
      (show ContinuousAt (fun s => b + (s + y)) c by fun_prop).eventually_lt
        continuousAt_const hb
    exact (((hasDerivAt_id c).add_const y).const_add b).congr_of_eventuallyEq
      (hc.mono fun s hs => min_eq_right hs.le)
  · rw [indicator_of_notMem (show y ∉ Iio (a - b - c) from not_lt.mpr h.le)]
    have hb : a < b + (c + y) := by linarith
    have hc : ∀ᶠ s in 𝓝 c, a < b + (s + y) :=
      continuousAt_const.eventually_lt
        (show ContinuousAt (fun s => b + (s + y)) c by fun_prop) hb
    exact (hasDerivAt_const c a).congr_of_eventuallyEq (hc.mono fun s hs => min_eq_left hs.le)

private theorem density_hasDerivAt_integral_min (v : ℝ≥0) (hv : v ≠ 0) (a b c : ℝ) :
    HasDerivAt (fun s => ∫ y, min a (b + (s + y)) ∂gaussianReal 0 v)
      (densityLowerMass v (a - b - c)) c := by
  let μ := gaussianReal 0 v
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  have hF (s : ℝ) : Continuous (fun y => min a (b + (s + y))) := by fun_prop
  have hy : Integrable (fun y : ℝ => y) μ :=
    (memLp_id_gaussianReal' 1 (by simp) (μ := 0) (v := v)).integrable le_rfl
  have hi : Integrable (fun y => min a (b + (c + y))) μ :=
    (integrable_const a).inf (integrable_const_add_iff.mpr (integrable_const_add_iff.mpr hy))
  have hlip (y : ℝ) : LipschitzWith 1 (fun s => min a (b + (s + y))) :=
    (LipschitzWith.of_dist_le_mul fun x z => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      rw [show b + (x + y) - (b + (z + y)) = x - z by ring] : LipschitzWith 1 (fun s =>
        b + (s + y))).const_min a
  rw [← density_lowerMass_eq v hv]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (s := univ) (bound := fun _ => (1 : ℝ)) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hi
    ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable) ?_
    (integrable_const _) ((μ.ae_ne _).mono (density_hasDerivAt_min a b c))).2
  exact ae_of_all _ fun y => by simpa using hlip y

private theorem density_bounded_integral_deriv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f f' : ℝ → Ω → ℝ} (B : ℝ)
    (hm : ∀ c, AEStronglyMeasurable (f c) P) (hm' : ∀ c, AEStronglyMeasurable (f' c) P)
    (hi : ∀ c, Integrable (f c) P) (hb : ∀ c ω, |f' c ω| ≤ B)
    (hd : ∀ c ω, HasDerivAt (fun s => f s ω) (f' c ω) c) (c : ℝ) :
    HasDerivAt (fun s => ∫ ω, f s ω ∂P) (∫ ω, f' c ω ∂P) c :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => B)
    univ_mem (Eventually.of_forall hm) (hi c) (hm' c)
    (ae_of_all _ fun ω s _ => by simpa only [Real.norm_eq_abs] using hb s ω)
    (integrable_const _) (ae_of_all _ fun ω s _ => hd s ω)).2

private theorem density_pdf_even (v : ℝ≥0) (t : ℝ) :
    gaussianPDFReal 0 v (-t) = gaussianPDFReal 0 v t := by
  simp only [gaussianPDFReal_def, sub_zero, neg_sq]

private theorem density_hasDerivAt_smoothed_minLag {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {UA UB : Ω → ℝ} (hA : Integrable UA P)
    (hB : Integrable UB P) (v : ℝ≥0) (hv : v ≠ 0) (c : ℝ) :
    HasDerivAt (fun s => ∫ y, minLagMean P UA UB (s + y) ∂gaussianReal 0 v)
      (∫ ω, densityLowerMass v (UA ω - UB ω - c) ∂P) c := by
  let μ := gaussianReal 0 v
  let f : ℝ → Ω → ℝ := fun s ω => ∫ y, min (UA ω) (UB ω + (s + y)) ∂μ
  let f' : ℝ → Ω → ℝ := fun s ω => densityLowerMass v (UA ω - UB ω - s)
  have hy : Integrable (fun y : ℝ => y) μ :=
    (memLp_id_gaussianReal' 1 (by simp) (μ := 0) (v := v)).integrable le_rfl
  have hp (s : ℝ) : Integrable (Function.uncurry (fun ω y => min (UA ω) (UB ω + (s + y))))
      (P.prod μ) := by
    change Integrable (fun z : Ω × ℝ => min (UA z.1) (UB z.1 + (s + z.2))) _
    simpa only [mul_one] using integrable_minLag_mul_prod hA hB s (integrable_const (1 : ℝ))
      (show Integrable (fun y : ℝ => y * 1) μ by simpa only [mul_one] using hy)
  have hi (s : ℝ) : Integrable (f s) P := (hp s).integral_prod_left
  have hm' (s : ℝ) : AEStronglyMeasurable (f' s) P :=
    (density_lowerMass_continuous v).comp_aestronglyMeasurable
        ((hA.aemeasurable.sub hB.aemeasurable).sub aemeasurable_const).aestronglyMeasurable
  have hd := density_bounded_integral_deriv (f := f) (f' := f') 1
    (fun s => (hi s).aestronglyMeasurable) hm' hi
    (fun s ω => density_lowerMass_abs_le v hv (UA ω - UB ω - s))
    (fun s ω => density_hasDerivAt_integral_min v hv (UA ω) (UB ω) s) c
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => (integral_integral_swap (hp s)).symm

private theorem density_hasDerivAt_average_lowerMass {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : Ω → ℝ} (hΔ : AEMeasurable Δ P)
    (v : ℝ≥0) (hv : v ≠ 0) (c : ℝ) :
    HasDerivAt (fun s => ∫ ω, densityLowerMass v (Δ ω - s) ∂P)
      (-∫ ω, gaussianPDFReal 0 v (c - Δ ω) ∂P) c := by
  let f := fun s ω => densityLowerMass v (Δ ω - s)
  let f' := fun s ω => -gaussianPDFReal 0 v (s - Δ ω)
  have hm (s : ℝ) : AEStronglyMeasurable (f s) P :=
    (density_lowerMass_continuous v).comp_aestronglyMeasurable (hΔ.sub
      aemeasurable_const).aestronglyMeasurable
  have hm' (s : ℝ) : AEStronglyMeasurable (f' s) P :=
    (contDiff_gaussianPDFReal v).continuous.neg.comp_aestronglyMeasurable
      (aemeasurable_const.sub hΔ).aestronglyMeasurable
  have hi (s : ℝ) : Integrable (f s) P :=
    (integrable_const (1 : ℝ)).mono' (hm s) (ae_of_all _ fun ω => by
      exact density_lowerMass_abs_le v hv (Δ ω - s))
  obtain ⟨B, _, hB⟩ := exists_abs_iteratedDeriv_gaussianPDFReal_le 0
  rw [← integral_neg]
  refine density_bounded_integral_deriv (f := f) (f' := f') (B * (v : ℝ) ^ (-((0 : ℝ) + 1) / 2))
    hm hm' hi (fun s ω => ?_) (fun s ω => ?_) c
  · simpa only [f', abs_neg, iteratedDeriv_zero, Nat.cast_zero] using hB v hv (s - Δ ω)
  · have hd := (density_hasDerivAt_lowerMass v (Δ ω - s)).comp s
      ((hasDerivAt_id s).const_sub (Δ ω))
    have he : Δ ω - s = -(s - Δ ω) := by ring
    simpa only [f, f', Function.comp_def, id_eq, mul_neg, mul_one, he, density_pdf_even] using hd

private theorem density_hasDerivAt_average_pdf {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : Ω → ℝ} (hΔ : AEMeasurable Δ P)
    (v : ℝ≥0) (hv : v ≠ 0) (k : ℕ) (c : ℝ) :
    HasDerivAt (fun s => ∫ ω, iteratedDeriv k (gaussianPDFReal 0 v) (s - Δ ω) ∂P)
      (∫ ω, iteratedDeriv (k + 1) (gaussianPDFReal 0 v) (c - Δ ω) ∂P) c := by
  let f := fun k s ω => iteratedDeriv k (gaussianPDFReal 0 v) (s - Δ ω)
  have hs := contDiff_iff_iteratedDeriv.mp (contDiff_gaussianPDFReal v)
  have hm (j : ℕ) (s : ℝ) : AEStronglyMeasurable (f j s) P :=
    (hs.1 j le_top).comp_aestronglyMeasurable (aemeasurable_const.sub hΔ).aestronglyMeasurable
  obtain ⟨A, _, hA⟩ := exists_abs_iteratedDeriv_gaussianPDFReal_le k
  obtain ⟨B, _, hB⟩ := exists_abs_iteratedDeriv_gaussianPDFReal_le (k + 1)
  have hi (s : ℝ) : Integrable (f k s) P :=
    (integrable_const _).mono' (hm k s) (ae_of_all _ fun ω => hA v hv (s - Δ ω))
  refine density_bounded_integral_deriv (B * (v : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) + 1) / 2))
    (hm k) (hm (k + 1)) hi (fun s ω => hB v hv (s - Δ ω)) (fun s ω => ?_) c
  have hd := (hs.2 k (WithTop.coe_lt_top _) (s - Δ ω)).hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const (Δ ω))
  simpa only [f, Function.comp_def, id_eq, mul_one, iteratedDeriv_succ] using hd

theorem exists_minLagMean_gaussian_smoothing :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (UA UB : Ω → ℝ), Integrable UA P → Integrable UB P → ∀ v : ℝ≥0, v ≠ 0 →
      ContDiff ℝ 4 (fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v) ∧
      (∀ c, iteratedDeriv 2 (fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v) c =
        -∫ ω, gaussianPDFReal 0 v (c - (UA ω - UB ω)) ∂P) ∧
      (∀ c, |iteratedDeriv 4 (fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v) c| ≤
        C * (v : ℝ) ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDeriv_gaussianPDFReal_le 2
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ UA UB hA hB v hv
  let S := fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v
  let Δ := fun ω => UA ω - UB ω
  let F := fun c => ∫ ω, densityLowerMass v (Δ ω - c) ∂P
  let G := fun k c => -∫ ω, iteratedDeriv k (gaussianPDFReal 0 v) (c - Δ ω) ∂P
  have hΔ : AEMeasurable Δ P := hA.aemeasurable.sub hB.aemeasurable
  have hS (c) : HasDerivAt S (F c) c := density_hasDerivAt_smoothed_minLag P hA hB v hv c
  have hF (c) : HasDerivAt F (G 0 c) c := by
    simpa only [G, iteratedDeriv_zero] using density_hasDerivAt_average_lowerMass hΔ v hv c
  have hG (k c) : HasDerivAt (G k) (G (k + 1) c) c :=
    (density_hasDerivAt_average_pdf hΔ v hv k c).neg
  have hdS : deriv S = F := funext fun c => (hS c).deriv
  have hdF : deriv F = G 0 := funext fun c => (hF c).deriv
  have hdG (k) : deriv (G k) = G (k + 1) := funext fun c => (hG k c).deriv
  have hcG : ContDiff ℝ 1 (G 1) := by
    rw [contDiff_one_iff_deriv, hdG]
    exact ⟨fun c => (hG 1 c).differentiableAt,
      continuous_iff_continuousAt.mpr fun c => (hG 2 c).continuousAt⟩
  have hstep {n : ℕ} {f g : ℝ → ℝ} (hd : ∀ c, HasDerivAt f (g c) c) (hg : ContDiff ℝ n g) :
      ContDiff ℝ ((n : WithTop ℕ∞) + 1) f := by
    rw [contDiff_succ_iff_deriv, show deriv f = g from funext fun c => (hd c).deriv]
    exact ⟨fun c => (hd c).differentiableAt, by simp, hg⟩
  refine ⟨hstep hS (hstep hF (hstep (hG 0) hcG)), ?_, ?_⟩
  · intro c
    change iteratedDeriv 2 S c = _
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hdS, hdF]
    simp only [G, iteratedDeriv_zero, Δ]
  · intro c
    change |iteratedDeriv 4 S c| ≤ _
    rw [iteratedDeriv_succ (n := 3), iteratedDeriv_succ (n := 2),
      iteratedDeriv_succ (n := 1), iteratedDeriv_one, hdS, hdF, hdG, hdG]
    dsimp only [G]
    rw [abs_neg, ← Real.norm_eq_abs]
    have hscale : -((↑(2 : ℕ) : ℝ) + 1) / 2 = -(3 : ℝ) / 2 := by norm_num
    have hb (ω) := hbound v hv (c - Δ ω)
    rw [hscale] at hb
    simpa only [integral_const, probReal_univ, one_smul] using
      (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all P fun ω => by
        simpa only [Real.norm_eq_abs] using hb ω))

end FPPCurvature
