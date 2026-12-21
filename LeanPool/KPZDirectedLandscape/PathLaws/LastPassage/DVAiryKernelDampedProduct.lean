/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryKernelGaussianComplement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryOneTimeKernelDerivatives
import Mathlib.MeasureTheory.Function.L2Space

/-! # DV airy kernel damped product -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
noncomputable section

/-- The shifted damped profile is integrable on the occupied half-line. This is an
analytic consequence of `physicalAiryProfile_exp_bound`, used in the damped
composition calculation underlying the count-moment bounds of DV §5. -/
theorem physical_airy_damped_profile_integrable (x : ℝ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun u : ℝ => physicalAiryProfile (x + u) * Real.exp (-d * u / 2))
      (Ioi 0) := by
  -- The unit-line contour estimate gives a separable exponential majorant.
  obtain ⟨C, _, hbound⟩ := physicalAiryProfile_exp_bound.2.2
  have hm : Measurable (fun u : ℝ =>
      physicalAiryProfile (x + u) * Real.exp (-d * u / 2)) := by
    exact (continuous_airyContour.2.measurable.comp (by fun_prop)).mul (by fun_prop)
  have hneg : -(1 + d / 2) < 0 := by linarith
  apply ((integrableOn_exp_mul_Ioi hneg 0).const_mul (C * Real.exp (-x))).mono'
    hm.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (C * Real.exp (-(x + u))) * Real.exp (-d * u / 2) :=
      mul_le_mul_of_nonneg_right (hbound (x + u)) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/-- The Gaussian self-pairings bound the absolute middle-variable product in
the damped composition calculation for the DV §5 count-moment bounds. The
constant and exponential factors follow from `physical_airyContour_gaussian_complement`. -/
theorem physical_airy_damped_middle_bound {d : ℝ} (hd : 0 < d) (u v : ℝ) :
    Integrable (fun z : ℝ => |Real.exp (d*z) * physicalAiryProfile (u+z) *
      physicalAiryProfile (v+z)|) ∧
    (∫ z : ℝ, |Real.exp (d*z) * physicalAiryProfile (u+z) *
      physicalAiryProfile (v+z)|) ≤
      (Real.sqrt (Real.pi / d) / (2*Real.pi) * Real.exp (d^3/12)) *
        Real.exp (-d*u/2) * Real.exp (-d*v/2) := by
  -- Normalize each weighted profile so both squared norms are the same Gaussian constant.
  let F : ℝ → ℝ → ℝ := fun w z =>
    Real.exp (d*(z+w)/2) * physicalAiryProfile (w+z)
  let B : ℝ := Real.sqrt (Real.pi / d) / (2*Real.pi) * Real.exp (d^3/12)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsq (w : ℝ) : Integrable (fun z => F w z ^ 2) ∧
      (∫ z, F w z ^ 2) = B := by
    have hp : Integrable (fun z : ℝ => Real.exp (d*z) *
        physicalAiryProfile (w+z) * physicalAiryProfile (w+z)) ∧
        (∫ z : ℝ, Real.exp (d*z) * physicalAiryProfile (w+z) *
          physicalAiryProfile (w+z)) =
          (Real.sqrt (Real.pi / d) / (2*Real.pi)) *
            Real.exp (d^3/12 - d*(w+w)/2 - (w-w)^2/(4*d)) := by
      simpa only [physicalAiryProfile] using
        (physical_airyContour_gaussian_complement hd w w).2
    have he (z : ℝ) : F w z ^ 2 = Real.exp (d*w) *
        (Real.exp (d*z) * physicalAiryProfile (w+z) * physicalAiryProfile (w+z)) := by
      dsimp [F]
      have hx : Real.exp (d*(z+w)/2) ^ 2 = Real.exp (d*w) * Real.exp (d*z) := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [mul_pow, hx]
      ring
    constructor
    · simpa only [he] using hp.1.const_mul (Real.exp (d*w))
    · simp_rw [he, integral_const_mul, hp.2]
      dsimp [B]
      have hex : Real.exp (d*w) *
          Real.exp (d^3/12 - d*(w+w)/2 - (w-w)^2/(4*d)) =
          Real.exp (d^3/12) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = (Real.sqrt (Real.pi / d) / (2*Real.pi)) *
            (Real.exp (d*w) *
              Real.exp (d^3/12 - d*(w+w)/2 - (w-w)^2/(4*d))) := by ring
        _ = _ := by rw [hex]
  have hm (w : ℝ) : AEStronglyMeasurable (F w) := by
    apply Measurable.aestronglyMeasurable
    exact (by fun_prop : Measurable (fun z : ℝ => Real.exp (d*(z+w)/2))).mul
      (continuous_airyContour.2.measurable.comp (by fun_prop))
  have hlp (w : ℝ) : MemLp (F w) 2 volume :=
    (memLp_two_iff_integrable_sq (hm w)).2 (hsq w).1
  -- Cauchy–Schwarz bounds the integral of the absolute product by the common norm.
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := volume)
    (by rw [Real.holderConjugate_iff]; norm_num : Real.HolderConjugate 2 2)
    (by simpa using hlp u) (by simpa using hlp v)
  have hbound : (∫ z : ℝ, |F u z * F v z|) ≤ B := by
    have h : (∫ z : ℝ, |F u z * F v z|) ≤
        Real.sqrt (∫ z, F u z ^ 2) * Real.sqrt (∫ z, F v z ^ 2) := by
      simpa only [Real.norm_eq_abs, abs_mul, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
        using hcs
    rw [(hsq u).2, (hsq v).2, Real.mul_self_sqrt hB] at h
    exact h
  let c := Real.exp (-d*u/2) * Real.exp (-d*v/2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  -- Undo the normalization to recover the two separate damping factors.
  have he (z : ℝ) : |Real.exp (d*z) * physicalAiryProfile (u+z) *
      physicalAiryProfile (v+z)| = c * |F u z * F v z| := by
    rw [← abs_of_nonneg hc, ← abs_mul]
    congr 1
    dsimp [F, c]
    have he' : (Real.exp (-d*u/2) * Real.exp (-d*v/2)) *
        (Real.exp (d*(z+u)/2) * Real.exp (d*(z+v)/2)) = Real.exp (d*z) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← he']
    ring
  constructor
  · simpa only [he, Pi.mul_apply] using ((hlp u).integrable_mul (hlp v)).abs.const_mul c
  · simp_rw [he, integral_const_mul]
    calc
      _ ≤ c * B := mul_le_mul_of_nonneg_left hbound hc
      _ = _ := by dsimp [c, B]; ring

/-- The absolute triple integral in the damped composition argument is finite.
This analytic guard follows from `physical_airy_damped_middle_bound` and the
shifted profile envelope used for the DV §5 count-moment bounds. -/
theorem physical_airy_damped_triple_integrable {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
      (physicalAiryProfile (x+p.1.1) * physicalAiryProfile (y+p.1.2)) *
        (Real.exp (d*p.2) * physicalAiryProfile (p.1.1+p.2) *
          physicalAiryProfile (p.1.2+p.2)))
      (((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))).prod volume) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let T : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    (physicalAiryProfile (x+p.1.1) * physicalAiryProfile (y+p.1.2)) *
      (Real.exp (d*p.2) * physicalAiryProfile (p.1.1+p.2) *
        physicalAiryProfile (p.1.2+p.2))
  let B := Real.sqrt (Real.pi / d) / (2*Real.pi) * Real.exp (d^3/12)
  have hT : Measurable T := by
    dsimp [T]
    have hA := continuous_airyContour.2.measurable
    exact ((hA.comp (by fun_prop)).mul (hA.comp (by fun_prop))).mul
      (((by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ => Real.exp (d*p.2))).mul
        (hA.comp (by fun_prop))).mul (hA.comp (by fun_prop)))
  have hprod : Integrable (fun p : ℝ × ℝ =>
      B * (|physicalAiryProfile (x+p.1) * Real.exp (-d*p.1/2)| *
        |physicalAiryProfile (y+p.2) * Real.exp (-d*p.2/2)|)) (μ.prod μ) :=
    (((physical_airy_damped_profile_integrable x hd).abs.mul_prod
      (physical_airy_damped_profile_integrable y hd).abs).const_mul B)
  change Integrable T ((μ.prod μ).prod volume)
  -- Integrate the middle-variable bound against the product of damped profiles.
  apply (integrable_prod_iff hT.aestronglyMeasurable).2
  constructor
  · apply ae_of_all _
    intro p
    have hi : Integrable (fun z : ℝ => Real.exp (d*z) * physicalAiryProfile (p.1+z) *
        physicalAiryProfile (p.2+z)) := by
      simpa only [physicalAiryProfile] using
        (physical_airyContour_gaussian_complement hd p.1 p.2).2.1
    simpa only [T] using hi.const_mul
      (physicalAiryProfile (x+p.1) * physicalAiryProfile (y+p.2))
  · apply hprod.mono' hT.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with p
    have hb := (physical_airy_damped_middle_bound hd p.1 p.2).2
    have habs : 0 ≤ |physicalAiryProfile (x+p.1) * physicalAiryProfile (y+p.2)| := abs_nonneg _
    have h := mul_le_mul_of_nonneg_left hb habs
    have he : (∫ z : ℝ, ‖T (p,z)‖) =
        |physicalAiryProfile (x+p.1) * physicalAiryProfile (y+p.2)| *
          (∫ z : ℝ, |Real.exp (d*z) * physicalAiryProfile (p.1+z) *
            physicalAiryProfile (p.2+z)|) := by
      simp only [T, Real.norm_eq_abs, abs_mul, integral_const_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _), he]
    calc
      _ ≤ _ := h
      _ = _ := by
        dsimp [B]
        simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
        ring

/-- The damped physical Airy kernel composition is the Gaussian convolution.
Lean derives this analytic input for the count moments stated in DV §5.
The physical kernel is the equal-time case of (3), and the calculation uses
`physical_airyContour_gaussian_complement`. -/
theorem physical_airy_kernel_damped_comp {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    let μ := volume.restrict (Ioi (0 : ℝ))
    let G := fun p : ℝ × ℝ =>
      physicalAiryProfile (x+p.1) * Real.exp (-d*p.1/2) *
        (Real.sqrt (Real.pi/d) / (2*Real.pi) * Real.exp (-(p.1-p.2)^2/(4*d))) *
        physicalAiryProfile (y+p.2) * Real.exp (-d*p.2/2)
    Integrable (fun z : ℝ => Real.exp (d*z) * physicalAirySpectralKernel 0 x z *
      physicalAirySpectralKernel 0 z y) ∧
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
      (physicalAiryProfile (x+p.1.1) * physicalAiryProfile (y+p.1.2)) *
        (Real.exp (d*p.2) * physicalAiryProfile (p.1.1+p.2) *
          physicalAiryProfile (p.1.2+p.2))) ((μ.prod μ).prod volume) ∧
    Integrable G (μ.prod μ) ∧
    (∀ᵐ u ∂μ, Integrable (fun v => G (u,v)) μ) ∧
    Integrable (fun u => ∫ v, G (u,v) ∂μ) μ ∧
    (∫ z : ℝ, Real.exp (d*z) * physicalAirySpectralKernel 0 x z *
      physicalAirySpectralKernel 0 z y) =
      Real.exp (d^3/12) * ∫ u, ∫ v, G (u,v) ∂μ ∂μ := by
  dsimp only
  let μ := volume.restrict (Ioi (0 : ℝ))
  let T : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    (physicalAiryProfile (x+p.1.1) * physicalAiryProfile (y+p.1.2)) *
      (Real.exp (d*p.2) * physicalAiryProfile (p.1.1+p.2) *
        physicalAiryProfile (p.1.2+p.2))
  let G : ℝ × ℝ → ℝ := fun p =>
    physicalAiryProfile (x+p.1) * Real.exp (-d*p.1/2) *
      (Real.sqrt (Real.pi/d) / (2*Real.pi) * Real.exp (-(p.1-p.2)^2/(4*d))) *
        physicalAiryProfile (y+p.2) * Real.exp (-d*p.2/2)
  have hT : Integrable T ((μ.prod μ).prod volume) :=
    physical_airy_damped_triple_integrable hd x y
  -- Fubini in the occupied variables recovers the two zero-clock kernels.
  have hleft (z : ℝ) : (∫ p, T (p,z) ∂μ.prod μ) =
      Real.exp (d*z) * physicalAirySpectralKernel 0 x z *
        physicalAirySpectralKernel 0 z y := by
    have hpoint (p : ℝ × ℝ) : T (p,z) = Real.exp (d*z) *
        ((physicalAiryProfile (x+p.1) * physicalAiryProfile (z+p.1)) *
          (physicalAiryProfile (y+p.2) * physicalAiryProfile (z+p.2))) := by
      dsimp [T]
      rw [add_comm z p.1, add_comm z p.2]
      ring
    simp_rw [hpoint, integral_const_mul]
    rw [integral_prod_mul (fun u : ℝ => physicalAiryProfile (x+u) * physicalAiryProfile (z+u))
      (fun v : ℝ => physicalAiryProfile (y+v) * physicalAiryProfile (z+v))]
    simp only [physicalAirySpectralKernel, lt_self_iff_false, ↓reduceIte,
      zero_mul, Real.exp_zero, one_mul]
    have hi : (∫ t, physicalAiryProfile (y+t) * physicalAiryProfile (z+t) ∂μ) =
        ∫ t, physicalAiryProfile (z+t) * physicalAiryProfile (y+t) ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      ring
    rw [hi]
    ring
  -- The accepted cross pairing gives the Gaussian convolution at each pair (u,v).
  have hright (p : ℝ × ℝ) : (∫ z, T (p,z)) = Real.exp (d^3/12) * G p := by
    have hp := (physical_airyContour_gaussian_complement hd p.1 p.2).2.2
    change (∫ z : ℝ, Real.exp (d*z) * physicalAiryProfile (p.1+z) *
      physicalAiryProfile (p.2+z)) = _ at hp
    dsimp [T, G]
    rw [integral_const_mul, hp]
    have he : Real.exp (d^3/12 - d*(p.1+p.2)/2 - (p.1-p.2)^2/(4*d)) =
        Real.exp (d^3/12) * Real.exp (-d*p.1/2) * Real.exp (-d*p.2/2) *
          Real.exp (-(p.1-p.2)^2/(4*d)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  have hkernel : Integrable (fun z : ℝ => Real.exp (d*z) *
      physicalAirySpectralKernel 0 x z * physicalAirySpectralKernel 0 z y) := by
    simpa only [hleft] using hT.integral_prod_right
  have hG : Integrable G (μ.prod μ) := by
    -- The cross pairing identifies the integrable marginal, up to a positive constant.
    have h := hT.integral_prod_left
    simp_rw [hright] at h
    have h' := h.const_mul (Real.exp (d^3/12))⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using h'
  refine ⟨hkernel, hT, hG, hG.prod_right_ae, hG.integral_prod_left, ?_⟩
  -- Exchange the two product-measure orders and evaluate both marginals.
  calc
    _ = ∫ z : ℝ, ∫ p : ℝ × ℝ, T (p,z) ∂μ.prod μ := by simp_rw [hleft]
    _ = ∫ p : ℝ × ℝ, (∫ z : ℝ, T (p,z)) ∂μ.prod μ := (integral_integral_swap hT).symm
    _ = _ := by
      simp_rw [hright, integral_const_mul]
      rw [integral_prod G hG]

end
end PathLaws
