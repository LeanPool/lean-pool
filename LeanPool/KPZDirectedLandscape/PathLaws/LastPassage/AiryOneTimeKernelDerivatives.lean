/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright Scott Armstrong
SPDX-License-Identifier: Apache-2.0
The derivative envelope adapts Airy/Derivatives/Differentiate.lean at
9facc8a2301391f391fdee6c0897e3b1c270164c.
License: docs/directed-landscape/ARMSTRONG-APACHE-2.0.txt
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourFirstDerivative
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySpectralTimeSymmetries
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Airy one time kernel derivatives -/

@[expose] public section

namespace PathLaws
open MeasureTheory Set
noncomputable section

private theorem gaussian_first_moment :
    Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-(1 : ℝ) * t ^ 2)) := by
  -- Add the zeroth and first Gaussian moments.
  have h := integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have h' : Integrable (fun t : ℝ => |t| * Real.exp (-(1 : ℝ) * t ^ 2)) := by
    simpa only [Real.norm_eq_abs, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le] using h.norm
  have hs := (integrable_exp_neg_mul_sq zero_lt_one).add h'
  change Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2) +
    |t| * Real.exp (-(1 : ℝ) * t ^ 2)) at hs
  simpa only [add_mul, one_mul] using hs

/-- Armstrong's `Airy/Derivatives/Differentiate.lean`, `abs_deriv_airyAi_le_exp`:
the derivative of the physical profile has a unit-line exponential envelope,
and its contour integrand and Gaussian majorant are integrable. -/
theorem physicalAiryProfile_deriv_exp_bound :
    Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-(1 : ℝ) * t ^ 2)) ∧
    (∀ x : ℝ, Integrable (fun t : ℝ => (-(1 + (t : ℂ) * Complex.I) *
      Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv physicalAiryProfile x| ≤ C * Real.exp (-x) := by
  -- Normalize the integrable Gaussian majorant by the contour prefactor.
  refine ⟨gaussian_first_moment, fun x => (hasDerivAt_airyContour_physical x).2.1, ?_⟩
  let G := ∫ t : ℝ, (1 + |t|) * Real.exp (-(1 : ℝ) * t ^ 2)
  let C := (2 * Real.pi)⁻¹ * (Real.exp (1 / 3) * G)
  have hG : 0 ≤ G := integral_nonneg fun t => mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x => ?_⟩
  -- Bound the contour derivative by the first Gaussian moment on the unit line.
  have hd := (hasDerivAt_airyContour_physical x).2.2
  change HasDerivAt physicalAiryProfile _ x at hd
  rw [hd.deriv]
  have hpoint (t : ℝ) :
      |(-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t).re| ≤
        Real.exp (1 / 3 - x) * ((1 + |t|) * Real.exp (-(1 : ℝ) * t ^ 2)) := by
    have hz : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 + |t| := by
      simpa only [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs] using norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
    calc
      _ ≤ ‖-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t‖ := Complex.abs_re_le_norm _
      _ ≤ (1 + |t|) * Real.exp (1 / 3 - x - t ^ 2) := by
        rw [norm_mul, norm_neg, norm_airyVertical]
        simpa using mul_le_mul_of_nonneg_right hz (Real.exp_nonneg _)
      _ = _ := by rw [show (1 / 3 : ℝ) - x - t ^ 2 = (1 / 3 - x) + (-(1 : ℝ) * t ^ 2) by ring,
        Real.exp_add]; ring
  have hv (t : ℝ) : airyVertical x 1 t = Complex.exp
      ((1 + (t : ℂ) * Complex.I)^3 / 3 - (x : ℂ) * (1 + (t : ℂ) * Complex.I)) := by
    simp only [airyVertical, airyEntire, Complex.ofReal_one]
    congr 1
    norm_num
    ring
  have hi : Integrable (fun t : ℝ => (-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t).re) := by
    simpa only [hv] using (hasDerivAt_airyContour_physical x).2.1
  -- Integrate the pointwise bound and separate the spatial exponential.
  have hb := gaussian_first_moment.const_mul (Real.exp (1 / 3 - x))
  have hInt := integral_mono_ae hi.abs hb (ae_of_all _ hpoint)
  rw [integral_const_mul] at hInt
  have hp : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
  rw [abs_mul, abs_of_nonneg hp]
  simp_rw [← hv]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (1 / 3 - x) * G) :=
      mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans hInt) hp
    _ = C * Real.exp (-x) := by dsimp [C]; rw [show (1 / 3 : ℝ) - x = 1 / 3 + -x by ring,
      Real.exp_add]; ring

end
end PathLaws

namespace PathLaws
open MeasureTheory Set
noncomputable section

/-- The unit-offset specialization of `exists_airyContour_exp_bound` gives the
physical Airy profile the same exponential envelope as Armstrong's derivative
bound. The contour Gaussian and both contour integrals are integrable. -/
theorem physicalAiryProfile_exp_bound :
    Integrable (fun u : ℝ => Real.exp (-(1 : ℝ) * u ^ 2)) ∧
    (∀ x : ℝ, Integrable (airyVertical x 1)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |physicalAiryProfile x| ≤ C * Real.exp (-x) := by
  -- Specialize the accepted contour bound at unit offset.
  obtain ⟨hg, hi, C, hC, hbound⟩ := exists_airyContour_exp_bound (c := 1) zero_lt_one
  refine ⟨hg, fun x => (hi x).1, C, hC, ?_⟩
  intro x
  -- Identify the normalized real contour integral with the physical profile.
  have hv : airyVertical x 1 = fun t : ℝ => Complex.exp
      ((1 + (t : ℂ) * Complex.I)^3 / 3 - (x : ℂ) * (1 + (t : ℂ) * Complex.I)) := by
    funext t
    simp only [airyVertical, airyEntire, Complex.ofReal_one]
    congr 1
    norm_num
    ring
  have he : physicalAiryProfile x = (∫ t : ℝ, airyVertical x 1 t).re / (2 * Real.pi) := by
    have hr : (∫ t : ℝ, (airyVertical x 1 t).re) =
        (∫ t : ℝ, airyVertical x 1 t).re := integral_re (hi x).1
    rw [← hr]
    simp only [hv, physicalAiryProfile, div_eq_mul_inv, mul_comm]
  rw [he]
  simpa only [neg_one_mul] using hbound x

end
end PathLaws

namespace PathLaws
open MeasureTheory Set
noncomputable section

/-- For Dauvergne–Virág Corollary 5.6 and equation (44), the exponential
envelopes in `physicalAiryProfile_exp_bound` and
`physicalAiryProfile_deriv_exp_bound` give a common integrable neighborhood
majorant for either choice of spectral factors. -/
theorem airy_product_neighborhood_bound (f g : ℝ → ℝ) (C D : ℝ)
    (hC : 0 ≤ C)
    (hf : ∀ v, |f v| ≤ C * Real.exp (-v))
    (hg : ∀ v, |g v| ≤ D * Real.exp (-v)) (x y : ℝ) :
    IntegrableOn (fun z : ℝ => (C * D * Real.exp (1 - x - y)) *
      Real.exp (-2 * z)) (Ioi 0) ∧
    ∀ u z : ℝ, |u - x| < 1 →
      |f (u + z) * g (y + z)| ≤
        (C * D * Real.exp (1 - x - y)) * Real.exp (-2 * z) := by
  -- The fixed exponential tail is integrable on the positive half-line.
  refine ⟨?_, ?_⟩
  · exact (integrableOn_exp_mul_Ioi (show (-2 : ℝ) < 0 by norm_num) 0).const_mul _
  · intro u z hu
    -- The radius-one neighborhood bounds the moving exponential uniformly.
    have hux : 1 - x - z ≥ -(u + z) := by
      have := (abs_lt.mp hu).1
      linarith
    have hmove : |f (u + z)| ≤ C * Real.exp (1 - x - z) :=
      (hf _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hux) hC)
    have hfixed := hg (y + z)
    rw [abs_mul]
    calc
      _ ≤ (C * Real.exp (1 - x - z)) * (D * Real.exp (-(y + z))) :=
        mul_le_mul hmove hfixed (abs_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))
      _ = _ := by
        have he : Real.exp (1 - x - z) * Real.exp (-(y + z)) =
            Real.exp (1 - x - y) * Real.exp (-2 * z) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          _ = (C * D) * (Real.exp (1 - x - z) * Real.exp (-(y + z))) := by ring
          _ = _ := by rw [he]; ring

end
end PathLaws

namespace PathLaws
open MeasureTheory Set Filter
noncomputable section

private theorem measurable_physicalAiryProfile : Measurable physicalAiryProfile := by
  -- The accepted contour continuity gives measurability of the profile.
  exact continuous_airyContour.2.measurable

private theorem hasDerivAt_airy_product (g : ℝ → ℝ) (hg : Measurable g)
    (D : ℝ) (hD : ∀ v, |g v| ≤ D * Real.exp (-v)) (x y : ℝ) :
    IntegrableOn (fun z => physicalAiryProfile (x + z) * g (y + z)) (Ioi 0) ∧
    IntegrableOn (fun z => deriv physicalAiryProfile (x + z) * g (y + z)) (Ioi 0) ∧
    HasDerivAt (fun u => ∫ z in Ioi 0, physicalAiryProfile (u + z) * g (y + z))
      (∫ z in Ioi 0, deriv physicalAiryProfile (x + z) * g (y + z)) x := by
  -- Translate the exact contour derivative and keep the second factor fixed.
  have hAi (v : ℝ) : HasDerivAt physicalAiryProfile (deriv physicalAiryProfile v) v := by
    have h := (hasDerivAt_airyContour_physical v).2.2
    change HasDerivAt physicalAiryProfile _ v at h
    rw [h.deriv]
    exact h
  have hmeas (u : ℝ) : Measurable (fun z => physicalAiryProfile (u + z) * g (y + z)) :=
    (measurable_physicalAiryProfile.comp (measurable_const.add measurable_id)).mul
      (hg.comp (measurable_const.add measurable_id))
  have hmeas' : Measurable (fun z => deriv physicalAiryProfile (x + z) * g (y + z)) :=
    ((measurable_deriv physicalAiryProfile).comp (measurable_const.add measurable_id)).mul
      (hg.comp (measurable_const.add measurable_id))
  -- Use the exponential envelopes at the base point and throughout the neighborhood.
  obtain ⟨C, hC, hbound⟩ := physicalAiryProfile_exp_bound.2.2
  obtain ⟨C', hC', hbound'⟩ := physicalAiryProfile_deriv_exp_bound.2.2
  obtain ⟨hi, hpoint⟩ := airy_product_neighborhood_bound _ g C D hC hbound hD x y
  obtain ⟨hi', hpoint'⟩ := airy_product_neighborhood_bound _ g C' D hC' hbound' hD x y
  have hbase : IntegrableOn (fun z => physicalAiryProfile (x + z) * g (y + z)) (Ioi 0) :=
    hi.mono' (hmeas x).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using
        (hpoint x z (by simp)))
  -- Differentiate under the integral against the restricted volume measure.
  refine ⟨hbase, hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun u z => deriv physicalAiryProfile (u + z) * g (y + z))
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall fun u =>
      (hmeas u).aestronglyMeasurable) hbase hmeas'.aestronglyMeasurable
    (ae_of_all _ fun z u hu => ?_) hi' (ae_of_all _ fun z u _ => ?_)⟩
  · simpa only [Real.norm_eq_abs] using hpoint' u z
      (by simpa only [Metric.mem_ball, Real.dist_eq] using hu)
  · simpa only [id_eq, mul_one, Function.comp_def] using
      (((hAi (u + z)).comp u ((hasDerivAt_id u).add_const z)).mul_const (g (y + z)))

/-- Dauvergne–Virág Corollary 5.6 and equation (44) use derivatives of the
occupied zero-clock kernel. The second mixed order is an additional consequence
of the same differentiation argument. All four spectral products are integrable
on the positive half-line. -/
theorem physicalAirySpectralKernel_zero_derivatives (x y : ℝ) :
    IntegrableOn (fun z => physicalAiryProfile (x + z) * physicalAiryProfile (y + z)) (Ioi 0) ∧
    IntegrableOn (fun z => deriv physicalAiryProfile (x + z) * physicalAiryProfile (y + z)) (Ioi 0)
      ∧
    IntegrableOn (fun z => physicalAiryProfile (x + z) * deriv physicalAiryProfile (y + z)) (Ioi 0)
      ∧
    IntegrableOn (fun z => deriv physicalAiryProfile (x + z) * deriv physicalAiryProfile (y + z))
      (Ioi 0) ∧
    HasDerivAt (fun u => physicalAirySpectralKernel 0 u y)
      (∫ z in Ioi 0, deriv physicalAiryProfile (x + z) * physicalAiryProfile (y + z)) x ∧
    HasDerivAt (fun v => physicalAirySpectralKernel 0 x v)
      (∫ z in Ioi 0, physicalAiryProfile (x + z) * deriv physicalAiryProfile (y + z)) y ∧
    HasDerivAt (fun v => deriv (fun u => physicalAirySpectralKernel 0 u v) x)
      (∫ z in Ioi 0, deriv physicalAiryProfile (x + z) * deriv physicalAiryProfile (y + z)) y ∧
    HasDerivAt (fun u => deriv (fun v => physicalAirySpectralKernel 0 u v) y)
      (∫ z in Ioi 0, deriv physicalAiryProfile (x + z) * deriv physicalAiryProfile (y + z)) x := by
  -- Compare the closed and open occupied half-lines at the zero clock.
  have hboundary (u v : ℝ) :
      IntegrableOn (fun z => physicalAiryProfile (u + z) * physicalAiryProfile (v + z)) (Ioi 0) ∧
      (∫ z in Ici 0, physicalAiryProfile (u + z) * physicalAiryProfile (v + z)) =
        ∫ z in Ioi 0, physicalAiryProfile (u + z) * physicalAiryProfile (v + z) := by
    simpa only [physicalAiryProfile, zero_mul, Real.exp_zero, one_mul] using
      (physical_airyContour_nonpositive_clock (d := 0) le_rfl u v).2.2
  -- Select the literal occupied branch and identify it with the closed integral.
  have hzero (u v : ℝ) : physicalAirySpectralKernel 0 u v =
      ∫ z in Ioi 0, physicalAiryProfile (u + z) * physicalAiryProfile (v + z) := by
    calc
      _ = ∫ z in Ici 0, physicalAiryProfile (u + z) * physicalAiryProfile (v + z) := by
        simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
          Real.exp_zero, one_mul, (hboundary u v).2]
      _ = _ := (hboundary u v).2
  obtain ⟨C, _, hC⟩ := physicalAiryProfile_exp_bound.2.2
  obtain ⟨D, _, hD⟩ := physicalAiryProfile_deriv_exp_bound.2.2
  -- Apply the one-factor result in each orientation to get the partials.
  have hleft (u v : ℝ) : HasDerivAt (fun a => physicalAirySpectralKernel 0 a v)
      (∫ z in Ioi 0, deriv physicalAiryProfile (u + z) * physicalAiryProfile (v + z)) u := by
    simp_rw [hzero]
    exact (hasDerivAt_airy_product _ measurable_physicalAiryProfile C hC u v).2.2
  have hright (u v : ℝ) : HasDerivAt (fun b => physicalAirySpectralKernel 0 u b)
      (∫ z in Ioi 0, physicalAiryProfile (u + z) * deriv physicalAiryProfile (v + z)) v := by
    simp_rw [hzero]
    simpa only [mul_comm] using (hasDerivAt_airy_product _ measurable_physicalAiryProfile C hC v
      u).2.2
  have hxy := hasDerivAt_airy_product _ measurable_physicalAiryProfile C hC x y
  have hyx := hasDerivAt_airy_product _ measurable_physicalAiryProfile C hC y x
  have hmx := hasDerivAt_airy_product _ (measurable_deriv physicalAiryProfile) D hD x y
  have hmy := hasDerivAt_airy_product _ (measurable_deriv physicalAiryProfile) D hD y x
  refine ⟨(hboundary x y).1, hxy.2.1, ?_, hmx.2.1, hleft x y, hright x y, ?_, ?_⟩
  · simpa only [mul_comm] using hyx.2.1
  -- Identify the inner derivatives everywhere, then differentiate the other factor.
  · simp_rw [fun v => (hleft x v).deriv]
    simpa only [mul_comm] using hmy.2.2
  · simp_rw [fun u => (hright u y).deriv]
    exact hmx.2.2

end
end PathLaws
