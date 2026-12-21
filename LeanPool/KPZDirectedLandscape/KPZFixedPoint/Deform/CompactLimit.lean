/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.DeformBar
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.FarArc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The compact phase error and the common cubic ray majorant give a uniform
integral error. Dominated convergence removes the cutoff in this error
estimate, and the residual circular arc vanishes independently.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private noncomputable def contourDen : ℂ := 2 * Real.pi * Complex.I

private theorem contourDen_norm : ‖contourDen‖ = 2 * Real.pi := by
  simp [contourDen, Complex.norm_real, abs_of_nonneg Real.pi_pos.le]

private theorem contourDen_ne : contourDen ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [contourDen_norm]; exact Real.two_pi_pos.ne')

private noncomputable def rayAiry (r : TASEP.Positive) (x H : ℝ) (upper : Bool) (u : ℝ) : ℂ :=
  deformAiryExp r x H ((u : ℂ) * deformRayDir upper) * deformRayDir upper

private theorem rayAiry_eq (r : TASEP.Positive) (x H : ℝ) (upper : Bool) {u : ℝ} (hu : 0 < u) :
    rayAiry r x H upper u / contourDen =
      if upper then airyIntegrand r x H 0 u else -airyIntegrand r x H 0 (-u) := by
  rw [rayAiry, deformRayDir_airyRay upper hu.le]
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mqrAiryIntegrand_eq_contour]
    simp only [airyRayTangent, neg_lt_zero.mpr hu, ↓reduceIte]
    unfold deformAiryExp deformRayDir mqrContour contourDen deformCircleRadius
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Complex.ofReal_neg]
    ring
  · simp only [↓reduceIte]
    rw [mqrAiryIntegrand_eq_contour]
    simp only [airyRayTangent, not_lt.mpr hu.le, ↓reduceIte]
    unfold deformAiryExp deformRayDir mqrContour contourDen deformCircleRadius
    simp only [↓reduceIte, sub_zero]
    ring

private theorem rayAiry_norm (r : TASEP.Positive) (x H : ℝ) (upper : Bool) (u : ℝ) :
    ‖rayAiry r x H upper u‖ = Real.exp (-(r.val / 3) * u ^ 3 -
      x / 2 * u ^ 2 + H / 2 * u) := by
  let v : ℝ := if upper then deformCircleRadius else -deformCircleRadius
  have hv : v ^ 2 = 3 / 4 := by cases upper <;> simpa [v] using deformCircleRadius_sq
  have hw : (u : ℂ) * deformRayDir upper =
      ((u / 2 : ℝ) : ℂ) + ((v * u : ℝ) : ℂ) * Complex.I := by
    unfold deformRayDir
    dsimp only [v]
    push_cast
    ring
  have hn : deformAiryExp r x H ((u : ℂ) * deformRayDir upper) =
      mqrContour r x H 0 ((u : ℂ) * deformRayDir upper) * contourDen := by
    unfold deformAiryExp mqrContour contourDen
    rw [sub_zero, div_mul_cancel₀ _ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 from contourDen_ne)]
  rw [rayAiry, norm_mul, deformRayDir_norm, mul_one, hn, norm_mul, contourDen_norm, hw,
    mqrContour_norm, div_mul_cancel₀ _ Real.two_pi_pos.ne', mul_pow, hv]
  congr 1
  ring

private theorem rayAiry_le (r : TASEP.Positive) {R x H : ℝ} (hR : 0 ≤ R)
    (hx : |x| ≤ R) (hH : |H| ≤ R) (upper : Bool) {u : ℝ} (hu : 0 ≤ u) :
    ‖rayAiry r x H upper u‖ ≤ deformRayMajorant r R u := by
  rw [rayAiry_norm, deformRayMajorant]
  apply Real.exp_le_exp.mpr
  have hx' := mul_le_mul_of_nonneg_right ((abs_le.mp hx).1) (sq_nonneg u)
  have hH' := mul_le_mul_of_nonneg_right ((abs_le.mp hH).2) hu
  nlinarith only [hx', hH', mul_nonneg hR (sq_nonneg u), mul_nonneg hR hu, sq_nonneg u, hu,
    mul_nonneg r.property.le (pow_nonneg hu 3)]

private theorem rayMajorant_integrable (r : TASEP.Positive) (R : ℝ) :
    IntegrableOn (deformRayMajorant r R) (Ioi 0) := by
  let r' : TASEP.Positive := ⟨r.val / 2, div_pos r.property (by norm_num)⟩
  let x := -2 * (R + 1)
  let H := 2 * (R + 1)
  have hi := ((integrable_mqr_airyIntegrand r' x H 0).integrableOn (s := Ioi 0)).norm.const_mul
    (2 * Real.pi)
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  have hs := rayAiry_eq r' x H true (show 0 < u from hu)
  simp only [↓reduceIte] at hs
  rw [← hs, norm_div, contourDen_norm, mul_div_cancel₀ _ Real.two_pi_pos.ne', rayAiry_norm,
    deformRayMajorant]
  congr 1
  dsimp only [r', x, H]
  ring

private theorem rayAiry_integrable (r : TASEP.Positive) (x H : ℝ) (upper : Bool) :
    IntegrableOn (rayAiry r x H upper) (Ioi 0) := by
  let R := max |x| |H|
  apply (rayMajorant_integrable r R).mono'
  · have hg : Continuous (rayAiry r x H upper) := by unfold rayAiry deformAiryExp; fun_prop
    exact hg.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    exact rayAiry_le r ((abs_nonneg x).trans (le_max_left _ _)) (le_max_left _ _)
      (le_max_right _ _) upper (mem_Ioi.mp hu).le

private theorem airyKernel_eq_rays (r : TASEP.Positive) (x H : ℝ) :
    airyKernel r x H 0 =
      (( (∫ u in Ioi 0, rayAiry r x H true u) -
          (∫ u in Ioi 0, rayAiry r x H false u)) / contourDen).re := by
  unfold airyKernel
  congr 1
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ)))
    (integrable_mqr_airyIntegrand r x H 0), compl_Ioi,
    sub_div, ← integral_div, ← integral_div, sub_eq_add_neg, ← integral_neg]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simpa only [↓reduceIte] using (rayAiry_eq r x H true (mem_Ioi.mp hu)).symm
  · have hneg :
        (∫ u in Ioi (0 : ℝ), airyIntegrand r x H 0 (-u)) =
          ∫ u in Iic (0 : ℝ), airyIntegrand r x H 0 u := by
      simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) (airyIntegrand r x H 0)
    rw [← hneg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hh := rayAiry_eq r x H false (mem_Ioi.mp hu)
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    dsimp only
    rw [hh, neg_neg]

private noncomputable def rayErrorEnvelope (r : TASEP.Positive) (R : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  if u ≤ m then min ((m : ℝ) + 1)⁻¹ (2 * deformRayMajorant r R u) else 2 * deformRayMajorant r R u

private theorem rayErrorEnvelope_nonneg (r : TASEP.Positive) (R : ℝ) (m : ℕ) (u : ℝ) :
    0 ≤ rayErrorEnvelope r R m u := by
  unfold rayErrorEnvelope deformRayMajorant
  split_ifs
  · exact le_min (by positivity) (by positivity)
  · positivity

private theorem rayErrorEnvelope_le (r : TASEP.Positive) (R : ℝ) (m : ℕ) (u : ℝ) :
    rayErrorEnvelope r R m u ≤ 2 * deformRayMajorant r R u := by
  unfold rayErrorEnvelope
  split_ifs
  · exact min_le_right _ _
  · rfl

private theorem rayErrorEnvelope_measurable (r : TASEP.Positive) (R : ℝ) (m : ℕ) :
    Measurable (rayErrorEnvelope r R m) := by
  have hb : Measurable (fun u => 2 * deformRayMajorant r R u) := by
    unfold deformRayMajorant
    fun_prop
  unfold rayErrorEnvelope
  exact Measurable.ite (p := fun u : ℝ => u ≤ (m : ℝ)) measurableSet_Iic
    (measurable_const.min hb) hb

private theorem rayError_integral_tendsto (r : TASEP.Positive) (R : ℝ) :
    Tendsto (fun m : ℕ => ∫ u in Ioi 0, rayErrorEnvelope r R m u) atTop (𝓝 0) := by
  have ht (u : ℝ) : Tendsto (fun m : ℕ => rayErrorEnvelope r R m u) atTop (𝓝 0) := by
    have hc : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall (fun m => rayErrorEnvelope_nonneg r R m u)) ?_ hc
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop u] with m hm
    simp only [rayErrorEnvelope, ite_eq_left hm]
    exact min_le_left _ _
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun _ => (0 : ℝ)) (fun u => 2 * deformRayMajorant r R u)
      (Eventually.of_forall fun m => (rayErrorEnvelope_measurable r R m).aestronglyMeasurable)
      (Eventually.of_forall fun m => ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (rayErrorEnvelope_nonneg r R m u)]
        exact rayErrorEnvelope_le r R m u)
      ((rayMajorant_integrable r R).const_mul 2) (ae_of_all _ ht))

private theorem rayIntegral_compact_limit (r : TASEP.Positive) (R τ : ℝ)
    (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∀ᶠ ε in positiveAtZero, ∀ (bar upper : Bool) (n : ℕ+) (y p : ℤ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      ‖deformRayIntegral (discreteAiryWeight bar ε r n y p) upper (deformRayCutoff ε) -
        ∫ u in Ioi 0, rayAiry r ((if bar then -1 else 1) * airySpatialCoord ε y p)
          (airyHeightCoord ε r n y p) upper u‖ ≤ τ := by
  obtain ⟨m, hm⟩ := ((rayError_integral_tendsto r R).eventually_le_const hτ).exists
  have hmpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  filter_upwards [deformWeight_compact_error r R m ((m : ℝ) + 1)⁻¹ hR hmpos,
    deformRayCutoff_eventually_ge m, deformRay_discrete_bound r R hR] with ε hlocal hcut hglobal
  intro bar upper n y p hX hH
  let f : ℝ → ℂ := fun u => discreteAiryWeight bar ε r n y p ((u : ℂ) * deformRayDir upper) *
    deformRayDir upper
  let T := deformRayCutoff ε
  let fT := (Iic T).indicator f
  let x := (if bar then -1 else 1 : ℝ) * airySpatialCoord ε y p
  let H := airyHeightCoord ε r n y p
  let g := rayAiry r x H upper
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hT : 0 < T := div_pos (by norm_num) (Real.sqrt_pos_of_pos ε.property)
  have hx : |x| ≤ R := by cases bar <;> simpa [x] using hX
  have hnorm (u : ℝ) (hu : 0 < u) : ‖fT u‖ ≤ deformRayMajorant r R u := by
    by_cases h : u ∈ Iic T
    · rw [show fT u = f u from indicator_of_mem h _, show ‖f u‖ =
        ‖discreteAiryWeight bar ε r n y p ((u : ℂ) * deformRayDir upper)‖ by
          simp [f, deformRayDir_norm]]
      exact hglobal bar upper n y p u hX hH ⟨hu.le, h⟩
    · rw [show fT u = 0 from indicator_of_notMem h _, norm_zero]
      exact (Real.exp_pos _).le
  have herror (u : ℝ) (hu : 0 < u) :
      ‖fT u - g u‖ ≤ rayErrorEnvelope r R m u := by
    have hwhole : ‖fT u - g u‖ ≤ 2 * deformRayMajorant r R u := by
      have hh := add_le_add (hnorm u hu) (rayAiry_le r hR hx hH upper hu.le)
      exact (norm_sub_le _ _).trans (hh.trans_eq (by ring))
    unfold rayErrorEnvelope
    split_ifs with hum
    · refine le_min ?_ hwhole
      have hf : fT u = f u := indicator_of_mem (s := Iic T) (hum.trans hcut) _
      have hz : ‖(u : ℂ) * deformRayDir upper‖ ≤ (m : ℝ) := by
        simpa [norm_mul, deformRayDir_norm, Real.norm_eq_abs, abs_of_pos hu] using hum
      rw [hf]
      simpa only [f, g, rayAiry, ← sub_mul, norm_mul, deformRayDir_norm, mul_one] using
        hlocal bar n y p _ hX hH hz
    · exact hwhole
  have hfi : Integrable fT μ := by
    apply (rayMajorant_integrable r R).mono'
    · apply Measurable.aestronglyMeasurable
      apply Measurable.indicator _ measurableSet_Iic
      unfold f discreteAiryWeight
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      exact hnorm u hu
  have hgi : Integrable g μ := rayAiry_integrable r x H upper
  have hconvert :
      deformRayIntegral (discreteAiryWeight bar ε r n y p) upper T = ∫ u, fT u ∂μ := by
    rw [show (∫ u, fT u ∂μ) = ∫ u in Iic T, f u ∂μ from integral_indicator measurableSet_Iic]
    unfold deformRayIntegral
    rw [intervalIntegral.integral_of_le hT.le]
    change (∫ u in Ioc 0 T, f u) = ∫ u, f u ∂(volume.restrict (Ioi 0) |>.restrict (Iic T))
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  rw [hconvert, ← integral_sub hfi hgi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hfi.sub hgi).norm ?_ ?_).trans
    hm)
  · apply ((rayMajorant_integrable r R).const_mul 2).mono'
    · exact (rayErrorEnvelope_measurable r R m).aestronglyMeasurable
    · exact ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (rayErrorEnvelope_nonneg r R m u)]
        exact rayErrorEnvelope_le r R m u
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    exact herror u hu

theorem scaledDiscreteAiry_compact_limit (r : TASEP.Positive) (R η : ℝ)
    (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ ε in positiveAtZero, ∀ (bar : Bool) (n : ℕ+) (y p : ℤ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      |scaledDiscreteAiry bar ε r n y p -
        airyKernel r ((if bar then -1 else 1) * airySpatialCoord ε y p)
          (airyHeightCoord ε r n y p) 0| ≤ η := by
  let τ := η * (2 * Real.pi) / 3
  have hτ : 0 < τ := div_pos (mul_pos hη Real.two_pi_pos) (by norm_num)
  filter_upwards [rayIntegral_compact_limit r R τ hR hτ, deformFar_scaled_small r R τ hR hτ]
    with ε hray hfar
  intro bar n y p hX hH
  let f := deformWeight bar ε r n y p
  let d := discreteAiryWeight bar ε r n y p
  let g := rayAiry r ((if bar then -1 else 1) * airySpatialCoord ε y p)
    (airyHeightCoord ε r n y p)
  let δ : ℂ := (Real.sqrt ε.val : ℂ)
  let U := deformRayIntegral d true (deformRayCutoff ε) - ∫ u in Ioi 0, g true u
  let L := deformRayIntegral d false (deformRayCutoff ε) - ∫ u in Ioi 0, g false u
  let A := δ⁻¹ * deformFarIntegral f
  have hform : (scaledDiscreteAiry bar ε r n y p : ℂ) =
      (deformRayIntegral d true (deformRayCutoff ε) -
        deformRayIntegral d false (deformRayCutoff ε) - A) / contourDen := by
    rw [deform_finite_contour]
    change δ⁻¹ * (deformRayIntegral f true (1 / 2) - deformRayIntegral f false (1 / 2) -
      deformFarIntegral f) / contourDen = _
    rw [mul_sub, mul_sub, deformRayIntegral_rescale, deformRayIntegral_rescale]
  have he : scaledDiscreteAiry bar ε r n y p -
      airyKernel r ((if bar then -1 else 1) * airySpatialCoord ε y p)
        (airyHeightCoord ε r n y p) 0 = ((U - L - A) / contourDen).re := by
    rw [← Complex.ofReal_re (scaledDiscreteAiry bar ε r n y p), hform, airyKernel_eq_rays,
      ← Complex.sub_re, ← sub_div]
    congr 2
    dsimp only [U, L, g]
    abel
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, contourDen_norm, div_le_iff₀ Real.two_pi_pos]
  have hU : ‖U‖ ≤ τ := hray bar true n y p hX hH
  have hL : ‖L‖ ≤ τ := hray bar false n y p hX hH
  have hA : ‖A‖ ≤ τ := hfar bar n y p hX hH
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add hU hL)) hA).trans_eq (by dsimp [τ]; ring))

end KPZDirectedLandscape.KPZFixedPoint
