/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright 2026 Yuchen Liao
SPDX-License-Identifier: Apache-2.0
Adapted from SixVertexJams/AiryGaussianComplement.lean at commit
f8bbc66a5d513a59247c13ac9effc37bc0d7af61. Local changes: use the
Hermite physical contour and local contour-shift estimates.
License: docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourShift
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryModeLimit
public import Mathlib.Analysis.Fourier.Inversion

/-! # Airy kernel gaussian complement -/

@[expose] public section

namespace PathLaws
open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Topology ComplexConjugate
noncomputable section

-- This abbreviation is the existing Hermite contour expression.
private def ai (x : ℝ) : ℝ :=
  let contour : {f : ℝ → ℂ // Integrable f} := ⟨airyVertical x 1,
    integrable_airyVertical x zero_lt_one⟩
  (∫ t : ℝ, contour.val t).re / (2 * Real.pi)

private theorem ai_eq_physical (x : ℝ) : Integrable (airyVertical x 1) ∧
    Integrable (fun t : ℝ => (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
      (x : ℂ)*(1 + (t : ℂ)*Complex.I))).re) ∧
    ai x = (2 * Real.pi)⁻¹ *
    ∫ t : ℝ, (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
      (x : ℂ)*(1 + (t : ℂ)*Complex.I))).re := by
  refine ⟨integrable_airyVertical x zero_lt_one, airyContour_integrable x, ?_⟩
  -- Transfer the real part through the absolutely convergent contour integral.
  have hv : airyVertical x 1 = fun t : ℝ => Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (x : ℂ)*(1 + (t : ℂ)*Complex.I)) := by
    funext t
    simp only [airyVertical, airyEntire, Complex.ofReal_one]
    congr 1
    norm_num
    ring
  unfold ai
  dsimp only
  rw [hv]
  change RCLike.re (∫ t : ℝ, Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
      (x : ℂ)*(1 + (t : ℂ)*Complex.I))) / (2 * Real.pi) = _
  rw [← integral_re (airyContour_exponential_integrable x)]
  change (∫ t : ℝ, (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
      (x : ℂ)*(1 + (t : ℂ)*Complex.I))).re) / (2 * Real.pi) = _
  ring

private theorem measurable_ai : Measurable ai := by
  -- Transfer continuity of the accepted physical contour.
  have h : ai = fun x : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (x : ℂ)*(1 + (t : ℂ)*Complex.I))).re := funext (fun x => (ai_eq_physical x).2.2)
  rw [h]
  exact continuous_airyContour.2.measurable

private theorem ai_eq_vertical (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (airyVertical x 1) ∧ Integrable (airyVertical x c) ∧
    ai x = (∫ t : ℝ, airyVertical x c t).re / (2 * Real.pi) := by
  refine ⟨integrable_airyVertical x zero_lt_one, integrable_airyVertical x hc, ?_⟩
  change (∫ t : ℝ, airyVertical x 1 t).re / (2 * Real.pi) = _
  rw [(integral_airyVertical_eq x zero_lt_one hc).2.2]

private theorem exists_ai_exp_bound {c : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, Integrable (airyVertical x 1) ∧ Integrable (airyVertical x c)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |ai x| ≤ K * Real.exp (-c * x) :=
  (exists_airyContour_exp_bound hc).2

private def airyFourierShape (c x t : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-(c * (2*Real.pi*t)^2)) +
    Complex.ofReal ((c^2-x)*(2*Real.pi*t) - (2*Real.pi*t)^3/3) * Complex.I)

private def airyDamped (c x s : ℝ) : ℂ :=
  (Real.exp (c*(x+s) - c^3/3) * ai (x+s) : ℝ)

private theorem continuous_airyFourierShape (c x : ℝ) : Continuous (airyFourierShape c x) := by
  -- The Fourier shape is a continuous complex exponential.
  unfold airyFourierShape
  fun_prop

private theorem integrable_airyFourierShape {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (airyFourierShape c x) := by
  -- Its modulus is a rescaled Gaussian.
  have hNorm (t : ℝ) : ‖airyFourierShape c x t‖ = Real.exp (-c*(2*Real.pi*t)^2) := by
    rw [airyFourierShape, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, neg_mul]
  have hInt := (integrable_exp_neg_mul_sq hc).comp_mul_left' (by positivity : 2*Real.pi ≠ 0)
  exact hInt.mono' (continuous_airyFourierShape c x).aestronglyMeasurable
    (ae_of_all _ fun t => le_of_eq (hNorm t))

private theorem integral_airyVertical_eq_real (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (airyVertical x 1) ∧ Integrable (airyVertical x c) ∧
    (∫ t : ℝ, airyVertical x c t) = ((2 * Real.pi * ai x : ℝ) : ℂ) := by
  refine ⟨integrable_airyVertical x zero_lt_one, integrable_airyVertical x hc, ?_⟩
  -- Conjugate symmetry makes the vertical integral real.
  let H := airyVertical x c
  have hneg (t : ℝ) : H (-t) = conj (H t) := by
    unfold H airyVertical airyEntire
    simp only [← Complex.exp_conj, map_sub, map_pow, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]
    ring_nf
  have he : (∫ t : ℝ, H (-t)) = ∫ t : ℝ, H t := by
    have h := Measure.integral_comp_mul_left H (-1 : ℝ)
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using h
  simp_rw [hneg, integral_conj] at he
  have hi : (∫ t : ℝ, H t).im = 0 := by
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h
    linarith
  have hr := (ai_eq_vertical x hc).2.2
  change ai x = (∫ t : ℝ, H t).re / (2 * Real.pi) at hr
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact ((eq_div_iff (show 2 * Real.pi ≠ 0 by positivity)).mp hr).symm.trans (mul_comm _ _)
  · exact hi

private theorem fourier_airyFourierShape {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (airyFourierShape c x) ∧ 𝓕 (airyFourierShape c x) = airyDamped c x := by
  refine ⟨integrable_airyFourierShape hc x, ?_⟩
  -- Rescale the Fourier integral to the shifted vertical contour.
  funext s
  let A := Real.exp (c*(x+s)-c^3/3)
  let H := airyVertical (x+s) c
  have he (t : ℝ) :
      Complex.exp (((-2 * Real.pi * inner ℝ t s : ℝ) : ℂ) * Complex.I) • airyFourierShape c x t =
        (A : ℂ) * H (2*Real.pi*t) := by
    unfold H A airyVertical airyEntire airyFourierShape
    rw [smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [RCLike.inner_apply']
    push_cast
    -- Expanding the real and imaginary parts avoids choosing a branch.
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, pow_succ]
      ring
    · simp [Complex.mul_re, Complex.mul_im, pow_succ]
      ring
  rw [Real.fourier_eq']
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (by positivity : 0
    < 2*Real.pi))]
  have hH : (∫ t : ℝ, H t) = ((2*Real.pi*ai (x+s) : ℝ) : ℂ) :=
    (integral_airyVertical_eq_real (x+s) hc).2.2
  rw [hH]
  unfold airyDamped A
  rw [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem integrable_airyDamped {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (airyDamped c x) := by
  -- Use two contour offsets to bound both tails of the damped profile.
  have hM : Measurable (airyDamped c x) := by
    apply Complex.continuous_ofReal.measurable.comp
    exact (by fun_prop : Measurable (fun s => Real.exp (c*(x+s)-c^3/3))).mul
      (measurable_ai.comp (by fun_prop))
  have hB {d : ℝ} (hd : 0 < d) :
      ∃ C, 0 ≤ C ∧ ∀ s, ‖airyDamped c x s‖ ≤ C * Real.exp ((c-d)*s) := by
    obtain ⟨K,hK,hK'⟩ := (exists_ai_exp_bound hd).2
    refine ⟨K*Real.exp ((c-d)*x-c^3/3), by positivity, fun s => ?_⟩
    rw [airyDamped, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (hK' (x+s)) (Real.exp_pos _).le).trans_eq
    calc
      _ = K * Real.exp ((c*(x+s)-c^3/3) + -d*(x+s)) := by rw [Real.exp_add]; ring
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  obtain ⟨R, _, hR⟩ := hB (show 0 < 2*c by positivity)
  obtain ⟨S, _, hS⟩ := hB (half_pos hc)
  have hr : IntegrableOn (airyDamped c x) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (show c-2*c < 0 by linarith) 0).const_mul R).mono'
      hM.aestronglyMeasurable
    exact ae_of_all _ hR
  have hs : IntegrableOn (airyDamped c x) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (show 0 < c-c/2 by linarith) 0).const_mul S).mono'
      hM.aestronglyMeasurable
    exact ae_of_all _ hS
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hs.union hr

private theorem weighted_product_bound (d x y : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ,
    ‖Real.exp (d*s) * ai (x+s) * ai (y+s)‖ ≤ C * Real.exp ((d-2*c)*s) := by
  -- Apply the same positive-offset contour estimate to both factors.
  obtain ⟨K, hK, hbound⟩ := (exists_ai_exp_bound hc).2
  refine ⟨K*K*Real.exp (-c*(x+y)), by positivity, fun s => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (d*s) * (K * Real.exp (-c*(x+s))) * (K * Real.exp (-c*(y+s))) := by
      gcongr <;> exact hbound _
    _ = _ := by
      calc
        _ = (K*K) * (Real.exp (d*s) * Real.exp (-c*(x+s)) * Real.exp (-c*(y+s))) := by ring
        _ = (K*K) * Real.exp (-c*(x+y) + (d-2*c)*s) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        _ = _ := by rw [Real.exp_add]; ring

private theorem integrable_exp_mul_ai_mul_ai {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    Integrable (fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)) := by
  -- Bounds with two offsets control the positive and negative half-lines.
  have hm : Measurable (fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)) := by
    exact ((by fun_prop : Measurable (fun s : ℝ => Real.exp (d*s))).mul
      (measurable_ai.comp (by fun_prop))).mul (measurable_ai.comp (by fun_prop))
  obtain ⟨R, _, hR⟩ := weighted_product_bound d x y hd
  obtain ⟨S, _, hS⟩ := weighted_product_bound d x y (show 0 < d / 4 by positivity)
  have hr : IntegrableOn (fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (show d-2*d < 0 by linarith) 0).const_mul R).mono'
      hm.aestronglyMeasurable
    exact ae_of_all _ hR
  have hs : IntegrableOn (fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (show 0 < d-2*(d/4) by linarith) 0).const_mul S).mono'
      hm.aestronglyMeasurable
    exact ae_of_all _ hS
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hs.union hr

/-- The full-line exponentially weighted Airy pairing is a Gaussian,
with the spatial and cubic gauge in closed form. -/
private theorem integral_exp_mul_ai_mul_ai {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    (∀ u : ℝ, Integrable (airyVertical u 1)) ∧
    Integrable (fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)) ∧
    (∫ s : ℝ, Real.exp (d*s) * ai (x+s) * ai (y+s)) =
      (Real.sqrt (Real.pi / d) / (2*Real.pi)) *
        Real.exp (d^3/12 - d*(x+y)/2 - (x-y)^2/(4*d)) := by
  refine ⟨fun u => integrable_airyVertical u zero_lt_one,
    integrable_exp_mul_ai_mul_ai hd x y, ?_⟩
  -- Pair the two damped waves at half the clock difference.
  let c := d/2
  have hc : 0 < c := half_pos hd
  let B := Real.exp (c*(x+y)-2*c^3/3)
  have hB : 0 < B := Real.exp_pos _
  have hLeft (s : ℝ) : airyDamped c x s * airyDamped c y s =
      ((B * (Real.exp (d*s) * ai (x+s) * ai (y+s)) : ℝ) : ℂ) := by
    unfold airyDamped B
    rw [← Complex.ofReal_mul]
    congr 1
    rw [show c*(x+s)-c^3/3 = (c*x-c^3/3)+c*s by ring,
      show c*(y+s)-c^3/3 = (c*y-c^3/3)+c*s by ring, Real.exp_add, Real.exp_add,
      show c*(x+y)-2*c^3/3 = (c*x-c^3/3)+(c*y-c^3/3) by ring, Real.exp_add,
      show d*s = c*s+c*s by unfold c; ring, Real.exp_add]
    ring
  -- The phases cancel to a complex Gaussian.
  let F (u : ℝ) := Complex.exp (Complex.I * ((y-x : ℝ) : ℂ) * (u : ℂ)) *
    Complex.exp (-(d : ℂ) * (u : ℂ)^2)
  have hRight (t : ℝ) : airyFourierShape c x t * airyFourierShape c y (-t) = F (2*Real.pi*t) := by
    unfold airyFourierShape F
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    unfold c
    push_cast
    ring
  have hPair :
      (∫ s : ℝ, airyDamped c x s * airyDamped c y s) =
        ∫ t : ℝ, airyFourierShape c x t * airyFourierShape c y (-t) := by
    -- Fourier inversion and the integral pairing identity give the product formula.
    let f := airyFourierShape c x
    let g := airyFourierShape c y
    have hf : Integrable f := integrable_airyFourierShape hc x
    have hg : Integrable g := integrable_airyFourierShape hc y
    have hf' : 𝓕 f = airyDamped c x := (fourier_airyFourierShape hc x).2
    have hg' : 𝓕 g = airyDamped c y := (fourier_airyFourierShape hc y).2
    have hgI : Integrable (𝓕 g) := hg' ▸ integrable_airyDamped hc y
    have hInv : 𝓕⁻ (𝓕 g) = g := (continuous_airyFourierShape c y).fourierInv_fourier_eq hg hgI
    have hInv' (t : ℝ) : 𝓕 (𝓕 g) t = g (-t) := by
      have h := congrFun hInv (-t)
      simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using h
    have hFlip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
      apply LinearMap.ext
      intro a
      apply LinearMap.ext
      intro b
      exact real_inner_comm a b
    have hL : Continuous (fun p : ℝ × ℝ => inner ℝ p.1 p.2) := continuous_fst.inner continuous_snd
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar hL hf hgI
    rw [hFlip] at h
    change ∫ s : ℝ, (𝓕 f s) * (𝓕 g s) = ∫ t : ℝ, f t * 𝓕 (𝓕 g) t at h
    simp_rw [hInv', hf', hg'] at h
    exact h
  have h := hPair
  simp_rw [hLeft, hRight] at h
  rw [integral_complex_ofReal, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2*Real.pi))] at h
  -- Evaluate the remaining Gaussian Fourier integral.
  have hG : (∫ u : ℝ, F u) =
      ((Real.sqrt (Real.pi/d) * Real.exp (-(x-y)^2/(4*d)) : ℝ) : ℂ) := by
    unfold F
    rw [fourierIntegral_gaussian (show 0 < ((d : ℝ) : ℂ).re from hd) ((y-x : ℝ) : ℂ)]
    rw [Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le
      hd.le),
      Complex.ofReal_div, Complex.ofReal_exp]
    congr 1
    · norm_num
    · congr 1
      push_cast
      ring
  rw [hG] at h
  have hR := congrArg Complex.re h
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hR
  apply (mul_right_inj' hB.ne').mp
  rw [hR]
  unfold B
  have hE : c*(x+y)-2*c^3/3 + (d^3/12 - d*(x+y)/2 - (x-y)^2/(4*d)) =
      -(x-y)^2/(4*d) := by unfold c; ring
  rw [← hE, Real.exp_add]
  ring

/-- The weighted physical contour product has the offset-dependent exponential
bound from `AiryDecay.norm_airyIntegrand_le`. Both contour integrals converge. -/
theorem physical_airyContour_weighted_product_bound (d x y : ℝ) {c : ℝ} (hc : 0 < c) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
    (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    (∀ u : ℝ, Integrable (airyVertical u c)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ,
      ‖Real.exp (d*s) * A (x+s) * A (y+s)‖ ≤ C * Real.exp ((d-2*c)*s) := by
  -- Transfer the bound from the convergent physical contour shorthand.
  dsimp only
  simp_rw [← (ai_eq_physical _).2.2]
  exact ⟨airyContour_integrable, fun u => integrable_airyVertical u hc,
    weighted_product_bound d x y hc⟩

/-- The Hermite physical contour pairing is the full-line Gaussian of
`AiryGaussianComplement.integral_exp_mul_ai_mul_ai`, with all inner and outer
integrability conditions stated explicitly. -/
theorem physical_airyContour_gaussian_complement {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
    (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    Integrable (fun s : ℝ => Real.exp (d*s) * A (x+s) * A (y+s)) ∧
    (∫ s : ℝ, Real.exp (d*s) * A (x+s) * A (y+s)) =
      (Real.sqrt (Real.pi / d) / (2*Real.pi)) *
        Real.exp (d^3/12 - d*(x+y)/2 - (x-y)^2/(4*d)) := by
  -- Identify the existing contour expression and apply the full-line result.
  dsimp only
  simp_rw [← (ai_eq_physical _).2.2]
  exact ⟨airyContour_integrable, integrable_exp_mul_ai_mul_ai hd x y,
    (integral_exp_mul_ai_mul_ai hd x y).2.2⟩

/-- The positive occupied integral minus the full Gaussian is the negative-energy
integral, by splitting `physical_airyContour_gaussian_complement` at its null boundary. The equality
is the third successive second projection. -/
theorem physical_airyContour_split {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
    let f := fun s : ℝ => Real.exp (d*s) * A (x+s) * A (y+s)
    (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Ioi 0) ∧ IntegrableOn f (Iio 0) ∧
    (∫ s in Ioi 0, f s) -
      (Real.sqrt (Real.pi / d) / (2*Real.pi)) *
        Real.exp (d^3/12 - d*(x+y)/2 - (x-y)^2/(4*d)) =
    -(∫ s in Iio 0, f s) := by
  -- Split the full integral at zero; its singleton boundary is null.
  dsimp only
  simp_rw [← (ai_eq_physical _).2.2]
  let f := fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)
  have hfull := physical_airyContour_gaussian_complement hd x y
  dsimp only at hfull
  simp_rw [← (ai_eq_physical _).2.2] at hfull
  have hf : Integrable f := hfull.2.1
  have hs := integral_add_compl (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ))) hf
  rw [Set.compl_Iio, integral_Ici_eq_integral_Ioi] at hs
  have hg := hfull.2.2
  change (∫ s : ℝ, f s) = _ at hg
  refine ⟨airyContour_integrable, hf.integrableOn, hf.integrableOn, ?_⟩
  change (∫ s in Ioi (0 : ℝ), f s) - _ = -(∫ s in Iio (0 : ℝ), f s)
  linarith

private theorem gaussian_prefactor_eq {d : ℝ} (hd : 0 < d) :
    Real.sqrt (Real.pi / d) / (2 * Real.pi) = (Real.sqrt (4 * Real.pi * d))⁻¹ := by
  -- Factor both square roots and cancel their positive factors.
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hq : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hp2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hroot : Real.sqrt (4 * Real.pi * d) = 2 * Real.sqrt Real.pi * Real.sqrt d := by
    rw [show 4 * Real.pi * d = 4 * (Real.pi * d) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_mul Real.pi_pos.le]
    rw [show Real.sqrt (4 : ℝ) = 2 by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num), Real.sqrt_nonneg (4 : ℝ)]]
    ring
  rw [Real.sqrt_div Real.pi_pos.le, hroot]
  field_simp
  nlinarith

/-- The positive-clock branch agrees with the negative-energy Airy branch,
using `physical_airyContour_split`, `AiryKernel.extendedKernel`, and
`gaussian_free_edge_rank_limit`. -/
theorem physical_airyContour_positive_clock {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
    let f := fun s : ℝ => Real.exp (d*s) * A (x+s) * A (y+s)
    (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Ioi 0) ∧ IntegrableOn f (Iio 0) ∧
    (∫ s in Ioi 0, f s) - (Real.sqrt (4 * Real.pi * d))⁻¹ *
      Real.exp (-(x-y)^2/(4*d)-d*(x+y)/2+d^3/12) =
    -(∫ s in Iio 0, f s) := by
  -- Rewrite the Gaussian prefactor and reorder its exponent.
  have h := physical_airyContour_split hd x y
  rw [gaussian_prefactor_eq hd] at h
  have he : d^3/12 - d*(x+y)/2 - (x-y)^2/(4*d) =
      -(x-y)^2/(4*d)-d*(x+y)/2+d^3/12 := by ring
  rw [he] at h
  exact h

private theorem integrableOn_ai_positive {d : ℝ} (hd : d ≤ 0) (x y : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)) (Ioi 0) := by
  -- An offset of one gives a decaying exponential on the positive half-line.
  obtain ⟨K, _, hbound⟩ := weighted_product_bound d x y (show (0 : ℝ) < 1 by norm_num)
  have hm : Measurable (fun s : ℝ => Real.exp (d*s) * ai (x+s) * ai (y+s)) := by
    exact ((by fun_prop : Measurable (fun s : ℝ => Real.exp (d*s))).mul
      (measurable_ai.comp (by fun_prop))).mul (measurable_ai.comp (by fun_prop))
  apply ((integrableOn_exp_mul_Ioi (show d - 2*1 < 0 by linarith) 0).const_mul K).mono'
    hm.aestronglyMeasurable
  exact ae_of_all _ hbound

/-- The nonpositive-clock occupied branch has the same integral over `Ici 0`
and `Ioi 0`; the boundary is null, as in `AiryKernel.extendedKernel`. -/
theorem physical_airyContour_nonpositive_clock {d : ℝ} (hd : d ≤ 0) (x y : ℝ) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
    let f := fun s : ℝ => Real.exp (d*s) * A (x+s) * A (y+s)
    (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Ici 0) ∧ IntegrableOn f (Ioi 0) ∧
    (∫ s in Ici 0, f s) = ∫ s in Ioi 0, f s := by
  -- Transfer integrability and the integral across the null boundary point.
  dsimp only
  simp_rw [← (ai_eq_physical _).2.2]
  have hf := integrableOn_ai_positive hd x y
  refine ⟨airyContour_integrable, hf.congr_set_ae Ioi_ae_eq_Ici.symm, hf, ?_⟩
  exact integral_Ici_eq_integral_Ioi

/-- The positive-clock Hermite occupied integral over `Ici 0` minus its heat
term from `gaussian_free_edge_rank_limit` is the negative-energy branch of
`AiryKernel.extendedKernel`. -/
theorem physical_airyContour_positive_clock_closed {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
    let f := fun s : ℝ => Real.exp (d*s) * A (x+s) * A (y+s)
    (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Ici 0) ∧ IntegrableOn f (Iio 0) ∧
    (∫ s in Ici 0, f s) - (Real.sqrt (4 * Real.pi * d))⁻¹ *
      Real.exp (-(x-y)^2/(4*d)-d*(x+y)/2+d^3/12) =
    -(∫ s in Iio 0, f s) := by
  -- The single boundary point does not affect the positive-clock identity.
  have h := physical_airyContour_positive_clock hd x y
  refine ⟨h.1, h.2.1.congr_set_ae Ioi_ae_eq_Ici.symm, h.2.2.1, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact h.2.2.2

end
end PathLaws
