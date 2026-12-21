/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.ContourSections
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Absolute contour sections and Fubini with the anchor and Gaussian variables. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
local instance (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

open Classical in
/-- One oriented Airy exponential on the scattering contour. -/
noncomputable def scatterAiryFactor (r : TASEP.Positive) (x z v t : ℝ) : ℂ :=
  let w := (scatterContour t : ℂ)
  Complex.exp ((r.val : ℂ) * w ^ 3 / 3 + (x : ℂ) * w ^ 2 + ((z : ℂ) - v) * w) *
    scatterTangent t / (2 * Real.pi * Complex.I)

open Classical in
theorem continuous_scatterAiryFactor (r : TASEP.Positive) (x z v : ℝ) :
    Continuous (scatterAiryFactor r x z v) := by
  unfold scatterAiryFactor
  dsimp only
  exact ((Complex.continuous_exp.comp
    (((continuous_const.mul (continuous_scatterContour_complex.pow 3)).div_const _).add
      (continuous_const.mul (continuous_scatterContour_complex.pow 2)) |>.add
      (continuous_const.mul continuous_scatterContour_complex))).mul
    continuous_scatterTangent).div_const _

open Classical in
/-- The two free contour factors at anchor zero. -/
noncomputable def scatterPhase {m : ℕ} (r : TASEP.Positive) (ξ : Fin m → ℝ)
    (u v : Fin m × ℝ) (a b : ℝ) : ℂ :=
  scatterAiryFactor r (-ξ u.1) 0 u.2 a * scatterAiryFactor r (ξ v.1) 0 v.2 b

open Classical in
theorem wedgeScatterIntegrand_eq_phase {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a b : ℝ) :
    wedgeScatterIntegrand h r ξ u v a b =
      scatterPhase r ξ u v a b * wedgeTransform h (scatterContour a) (scatterContour b) := by
  unfold wedgeScatterIntegrand scatterPhase scatterAiryFactor
  dsimp only
  push_cast
  simp only [zero_sub]
  let l := (scatterContour a : ℂ)
  let m := (scatterContour b : ℂ)
  have he : (r.val : ℂ) * (l ^ 3 + m ^ 3) / 3 - (ξ u.1 : ℂ) * l ^ 2 +
      (ξ v.1 : ℂ) * m ^ 2 - (u.2 : ℂ) * l - (v.2 : ℂ) * m =
      ((r.val : ℂ) * l ^ 3 / 3 + -(ξ u.1 : ℂ) * l ^ 2 + -(u.2 : ℂ) * l) +
      ((r.val : ℂ) * m ^ 3 / 3 + (ξ v.1 : ℂ) * m ^ 2 + -(v.2 : ℂ) * m) := by ring
  dsimp only [l, m] at he
  rw [he, Complex.exp_add]
  ring

open Classical in
private theorem norm_scatterAiryFactor_le (r : TASEP.Positive) (x z v t : ℝ) :
    ‖scatterAiryFactor r x z v t‖ ≤ (1 / Real.pi) *
      Real.exp (|x| + ((r.val / 3 + |z - v|) * (2 + t ^ 2) - (2 * r.val / 3) * |t| ^ 3)) := by
  have hr : 0 < r.val := r.property
  have hre : 0 ≤ ((scatterContour t : ℂ)).re := (scatterContour_re_ge_one t).trans' zero_le_one
  have ht : 1 + |t| ≤ 2 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hcub := scatterContour_cube_re_le t
  have hcub' := mul_le_mul_of_nonneg_left (hcub.trans (sub_le_sub_right ht _))
    (show 0 ≤ r.val / 3 by positivity)
  have hlin := mul_le_mul (le_abs_self (z - v)) ((scatterContour_re_le t).trans ht) hre
    (abs_nonneg (z - v))
  have h : ((r.val : ℂ) * (scatterContour t : ℂ) ^ 3 / 3 +
      (x : ℂ) * (scatterContour t : ℂ) ^ 2 + ((z : ℂ) - v) * (scatterContour t : ℂ)).re ≤
      |x| + ((r.val / 3 + |z - v|) * (2 + t ^ 2) - (2 * r.val / 3) * |t| ^ 3) := by
    rw [← Complex.ofReal_sub]
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero,
      Complex.div_ofReal_re, scatterContour_sq_re, mul_one]
    linarith only [hcub', hlin, le_abs_self x]
  unfold scatterAiryFactor
  dsimp only
  rw [norm_div, norm_mul, Complex.norm_exp, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Complex.norm_ofNat, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (Real.exp _ * 2) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (Real.exp_le_exp.mpr h) (norm_scatterTangent_le t) (norm_nonneg _)
          (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

open Classical in
/-- The cubic term dominates every fixed quadratic bound by a Gaussian. -/
theorem scatter_cubic_absorb (P B : ℝ) (hP : 0 < P) (hB : 0 ≤ B) (t : ℝ) :
    -P * |t| ^ 3 + B * t ^ 2 ≤
      (B + 1) * ((B + 1) / P) ^ 2 - t ^ 2 := by
  let T := (B + 1) / P
  have hT : 0 ≤ T := div_nonneg (by positivity) hP.le
  have hPT : P * T = B + 1 := by dsimp [T]; exact mul_div_cancel₀ _ hP.ne'
  by_cases ht : T ≤ |t|
  · have h₀ : B + 1 ≤ P * |t| := hPT ▸ mul_le_mul_of_nonneg_left ht hP.le
    have h₁ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg t)
    have h₂ : 0 ≤ (B + 1) * T ^ 2 := by positivity
    have hc : |t| ^ 3 = |t| * t ^ 2 := by rw [pow_succ, sq_abs]; ring
    rw [hc]
    linarith only [h₁, h₂]
  · have hsq := pow_le_pow_left₀ (abs_nonneg t) (le_of_not_ge ht) 2
    rw [sq_abs] at hsq
    have h₁ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ B + 1 by positivity)
    have h₂ : 0 ≤ P * |t| ^ 3 := by positivity
    linarith only [h₁, h₂]

open Classical in
private noncomputable def scatterGaussian (a : ℝ) : ℝ := Real.exp (-(a ^ 2))

open Classical in
private theorem integrable_scatterGaussian : Integrable scatterGaussian := by
  unfold scatterGaussian
  simpa only [neg_one_mul] using
    integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)

open Classical in
/-- Each Airy factor is absolutely integrable on the scattering contour. -/
theorem integrable_scatterAiryFactor (r : TASEP.Positive) (x z v : ℝ) :
    Integrable (scatterAiryFactor r x z v) := by
  let P := 2 * r.val / 3
  let B := r.val / 3 + |z - v|
  let M := (B + 1) * ((B + 1) / P) ^ 2
  have hr : 0 < r.val := r.property
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine (integrable_scatterGaussian.const_mul ((1 / Real.pi) * Real.exp (|x| + 2 * B + M))).mono'
    (continuous_scatterAiryFactor r x z v).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  refine (norm_scatterAiryFactor_le r x z v t).trans ?_
  unfold scatterGaussian
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  have he := scatter_cubic_absorb P B hP hB t
  change |x| + (B * (2 + t ^ 2) - P * |t| ^ 3) ≤ |x| + 2 * B + M - t ^ 2
  linarith only [he]

open Classical in
/-- A Gaussian product bound for the contour factor times the integrated anchor majorant. -/
theorem exists_scatterContour_majorant {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      ‖scatterPhase r ξ u v a b‖ *
        (∫ p, scatterAnchorEnvelope h (scatterContour a) (scatterContour b) p
          ∂volume.prod (gridGaussian (wedgeGrid h))) ≤
        C * Real.exp (-(a ^ 2)) * Real.exp (-(b ^ 2)) := by
  let P := 2 * r.val / 3
  let Q := 27 * (scatterHeightScale h + scatterGaussianScale h)
  let U := r.val / 3 + |u.2|
  let V := r.val / 3 + |v.2|
  let B := U + Q
  let D := V + Q
  let K := |ξ u.1| + |ξ v.1| + 2 * U + 2 * V + |2 * wedgeRadius h| + Q
  let E (B : ℝ) := (B + 1) * ((B + 1) / P) ^ 2
  let N := (1 / Real.pi) ^ 2 * (1 + h.sites.card : ℝ)
  have hr : 0 < r.val := r.property
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    have := scatterHeightScale_nonneg h
    have := scatterGaussianScale_nonneg h
    positivity
  have hB : 0 ≤ B := by dsimp [B, U]; positivity
  have hD : 0 ≤ D := by dsimp [D, V]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨N * Real.exp (K + E B + E D), by positivity, fun a b => ?_⟩
  let L := Real.exp (|ξ u.1| + (U * (2 + a ^ 2) - P * |a| ^ 3))
  let R := Real.exp (|ξ v.1| + (V * (2 + b ^ 2) - P * |b| ^ 3))
  have hL : ‖scatterAiryFactor r (-ξ u.1) 0 u.2 a‖ ≤ (1 / Real.pi) * L := by
    simpa only [L, U, P, abs_neg, zero_sub] using norm_scatterAiryFactor_le r (-ξ u.1) 0 u.2 a
  have hR : ‖scatterAiryFactor r (ξ v.1) 0 v.2 b‖ ≤ (1 / Real.pi) * R := by
    simpa only [R, V, P, abs_neg, zero_sub] using norm_scatterAiryFactor_le r (ξ v.1) 0 v.2 b
  have henv := integral_scatterAnchorEnvelope_contour_le h a b
  have hnon : 0 ≤ ∫ p, scatterAnchorEnvelope h (scatterContour a) (scatterContour b) p
      ∂volume.prod (gridGaussian (wedgeGrid h)) :=
    integral_nonneg fun p => scatterAnchorEnvelope_nonneg h (scatterContour a) (scatterContour b) p
  calc
    _ ≤ ((1 / Real.pi) * L * ((1 / Real.pi) * R)) *
        ((1 + h.sites.card : ℝ) *
          Real.exp (|2 * wedgeRadius h| + Q * (1 + a ^ 2 + b ^ 2))) := by
      rw [scatterPhase, norm_mul]
      exact mul_le_mul (mul_le_mul hL hR (norm_nonneg _) (by positivity)) henv hnon (by positivity)
    _ = N * Real.exp (K + (-P * |a| ^ 3 + B * a ^ 2) + (-P * |b| ^ 3 + D * b ^ 2)) := by
      have he : (|ξ u.1| + (U * (2 + a ^ 2) - P * |a| ^ 3) +
          (|ξ v.1| + (V * (2 + b ^ 2) - P * |b| ^ 3)) +
          (|2 * wedgeRadius h| + Q * (1 + a ^ 2 + b ^ 2))) =
          |ξ u.1| + |ξ v.1| + 2 * U + 2 * V + |2 * wedgeRadius h| + Q +
            (-P * |a| ^ 3 + (U + Q) * a ^ 2) + (-P * |b| ^ 3 + (V + Q) * b ^ 2) := by ring
      dsimp only [L, R, N, K, B, D]
      rw [← he]
      simp only [Real.exp_add]
      ring
    _ ≤ N * Real.exp (K + E B + E D + (-(a ^ 2) + -(b ^ 2))) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hN
      have ha := scatter_cubic_absorb P B hP hB a
      have hb := scatter_cubic_absorb P D hP hD b
      linarith only [ha, hb]
    _ = _ := by
      rw [Real.exp_add (K + E B + E D), Real.exp_add (-(a ^ 2))]
      ring

open Classical in
/-- Joint integrability before carrying out either the contour integral or the transform. -/
theorem integrable_scatterBeforeTransform {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × (wedgeGrid h → ℝ)) =>
      scatterPhase r ξ u v p.1.1 p.1.2 *
        wedgeTransformIntegrand h (scatterContour p.1.1) (scatterContour p.1.2) p.2.1 p.2.2)
      ((volume.prod volume).prod (volume.prod (gridGaussian (wedgeGrid h)))) := by
  let g := (volume : Measure ℝ).prod (gridGaussian (wedgeGrid h))
  let f (p : (ℝ × ℝ) × (ℝ × (wedgeGrid h → ℝ))) :=
    scatterPhase r ξ u v p.1.1 p.1.2 *
      wedgeTransformIntegrand h (scatterContour p.1.1) (scatterContour p.1.2) p.2.1 p.2.2
  have hp : Measurable (Function.uncurry (scatterPhase r ξ u v)) :=
    ((continuous_scatterAiryFactor r (-ξ u.1) 0 u.2).measurable.comp measurable_fst).mul
      ((continuous_scatterAiryFactor r (ξ v.1) 0 v.2).measurable.comp measurable_snd)
  have hf : Measurable f := (hp.comp measurable_fst).mul
    (measurable_scatterTransform_of h
      (continuous_scatterContour_complex.measurable.comp (measurable_fst.comp measurable_fst))
      (continuous_scatterContour_complex.measurable.comp (measurable_snd.comp measurable_fst))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  have hs (p : ℝ × ℝ) : Integrable (fun q => f (p, q)) g := by
    simpa only [f, Function.uncurry] using
      (integrable_wedgeTransform_prod h (scatterContour p.1) (scatterContour p.2)).const_mul
        (scatterPhase r ξ u v p.1 p.2)
  refine ⟨Eventually.of_forall hs, ?_⟩
  obtain ⟨C, hC, hbound⟩ := exists_scatterContour_majorant h r ξ u v
  refine ((integrable_scatterGaussian.mul_prod integrable_scatterGaussian).const_mul C).mono'
    (hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hk : 0 < scatterAnchorRate (scatterContour p.1) (scatterContour p.2) :=
    add_pos (scatterContour p.1).property (scatterContour p.2).property
  calc
    _ ≤ ∫ q, ‖scatterPhase r ξ u v p.1 p.2‖ *
        scatterAnchorEnvelope h (scatterContour p.1) (scatterContour p.2) q ∂g :=
      integral_mono (hs p).norm ((integrable_scatterAnchorEnvelope h _ _ hk).const_mul _)
        (fun q => by
          unfold f
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_wedgeTransformIntegrand_le_scatterEnvelope h _ _ _ _) (norm_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul]
      simpa only [scatterGaussian, mul_assoc] using hbound p.1 p.2

open Classical in
private theorem norm_wedgeTransform_le_contourEnvelope (h : FiniteWedge) (a b : ℝ) :
    ‖wedgeTransform h (scatterContour a) (scatterContour b)‖ ≤
      ∫ p, scatterAnchorEnvelope h (scatterContour a) (scatterContour b) p
        ∂volume.prod (gridGaussian (wedgeGrid h)) := by
  let lam := scatterContour a
  let mu := scatterContour b
  have hi := integrable_wedgeTransform_prod h lam mu
  have hk : 0 < scatterAnchorRate lam mu := add_pos lam.property mu.property
  have he : wedgeTransform h lam mu =
      ∫ p, Function.uncurry (wedgeTransformIntegrand h lam mu) p
        ∂volume.prod (gridGaussian (wedgeGrid h)) := (integral_prod _ hi).symm
  change ‖wedgeTransform h lam mu‖ ≤ _
  rw [he]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm (integrable_scatterAnchorEnvelope h _ _ hk)
      (fun p => norm_wedgeTransformIntegrand_le_scatterEnvelope h _ _ p.1 p.2))

open Classical in
theorem measurable_wedgeScatter_uncurry {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    Measurable (Function.uncurry (wedgeScatterIntegrand h r ξ u v)) := by
  have hf : Measurable (fun p : (ℝ × ℝ) × ℝ × (wedgeGrid h → ℝ) =>
      wedgeTransformIntegrand h (scatterContour p.1.1) (scatterContour p.1.2) p.2.1 p.2.2) :=
    measurable_scatterTransform_of h
      (continuous_scatterContour_complex.measurable.comp (measurable_fst.comp measurable_fst))
      (continuous_scatterContour_complex.measurable.comp (measurable_snd.comp measurable_fst))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have ht (p : ℝ × ℝ) : wedgeTransform h (scatterContour p.1) (scatterContour p.2) =
      ∫ q : ℝ × (wedgeGrid h → ℝ),
        wedgeTransformIntegrand h (scatterContour p.1) (scatterContour p.2) q.1 q.2
          ∂volume.prod (gridGaussian (wedgeGrid h)) := by
    symm
    exact integral_prod _ (integrable_wedgeTransform_prod h _ _)
  change Measurable (fun p : ℝ × ℝ => wedgeScatterIntegrand h r ξ u v p.1 p.2)
  have hp : Measurable (fun p : ℝ × ℝ => scatterPhase r ξ u v p.1 p.2) :=
    ((continuous_scatterAiryFactor r (-ξ u.1) 0 u.2).measurable.comp measurable_fst).mul
      ((continuous_scatterAiryFactor r (ξ v.1) 0 v.2).measurable.comp measurable_snd)
  simp_rw [wedgeScatterIntegrand_eq_phase, ht]
  exact hp.mul hf.stronglyMeasurable.integral_prod_right'.measurable

open Classical in
private theorem norm_wedgeScatter_le_gaussian {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      ‖wedgeScatterIntegrand h r ξ u v a b‖ ≤ C * scatterGaussian a * scatterGaussian b := by
  obtain ⟨C, hC, hbound⟩ := exists_scatterContour_majorant h r ξ u v
  refine ⟨C, hC, fun a b => ?_⟩
  rw [wedgeScatterIntegrand_eq_phase, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_wedgeTransform_le_contourEnvelope h a b)
    (norm_nonneg _)).trans (hbound a b)

open Classical in
/-- Absolute integrability along the second contour for each fixed point of the first. -/
theorem integrable_wedgeScatter_section {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a : ℝ) :
    Integrable (wedgeScatterIntegrand h r ξ u v a) := by
  obtain ⟨C, _hC, hbound⟩ := norm_wedgeScatter_le_gaussian h r ξ u v
  exact (integrable_scatterGaussian.const_mul (C * scatterGaussian a)).mono'
    ((measurable_wedgeScatter_uncurry h r ξ u v).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (hbound a))

open Classical in
/-- The two scattering contours carry an absolutely integrable kernel. -/
theorem integrable_wedgeScatter_prod {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) :
    Integrable (Function.uncurry (wedgeScatterIntegrand h r ξ u v))
      (volume.prod (volume : Measure ℝ)) := by
  obtain ⟨C, _hC, hbound⟩ := norm_wedgeScatter_le_gaussian h r ξ u v
  refine ((integrable_scatterGaussian.mul_prod integrable_scatterGaussian).const_mul C).mono'
    (measurable_wedgeScatter_uncurry h r ξ u v).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  change ‖wedgeScatterIntegrand h r ξ u v p.1 p.2‖ ≤
    C * (scatterGaussian p.1 * scatterGaussian p.2)
  simpa only [mul_assoc] using hbound p.1 p.2

end KPZDirectedLandscape.KPZFixedPoint
