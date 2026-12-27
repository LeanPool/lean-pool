/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Angular integral for the Newton shell -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Set MeasureTheory intervalIntegral

/-- The squared separation at relative direction cosine u. -/
def separationSq (r R u : ℝ) : ℝ :=
  r ^ 2 + R ^ 2 - 2 * r * R * u

/-- A detector disjoint from the sphere has a uniformly positive separation. -/
theorem separationSq_pos {r R u : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hne : r ≠ R) (hu : u ≤ 1) : 0 < separationSq r R u := by
  have hs : 0 < (r - R) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hr hR))
    (sub_nonneg.mpr hu)
  unfold separationSq
  nlinarith only [hs, hp]

private theorem angular_antiderivative {r R u : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hp : 0 < separationSq r R u) :
    HasDerivAt (fun s => -(Real.sqrt (separationSq r R s)) / (r * R))
      (Real.sqrt (separationSq r R u))⁻¹ u := by
  have hd : HasDerivAt (separationSq r R) (-(2 * r * R)) u := by
    unfold separationSq
    convert (hasDerivAt_const u (r ^ 2 + R ^ 2)).sub
      ((hasDerivAt_id u).const_mul (2 * r * R)) using 1
    · rfl
    · simp
  convert ((hd.sqrt hp.ne').neg.div_const (r * R)) using 1
  have hs := Real.sqrt_pos.2 hp
  field_simp [hr.ne', hR.ne', hs.ne']

/-- Newton's angular cancellation, including the center and both separated
radial regimes. The measure on the direction cosine is ordinary Lebesgue
measure; its identification with the uniform sphere is a separate step. -/
theorem angular_integral {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hne : r ≠ R) :
    (∫ u in (-1 : ℝ)..1, (Real.sqrt (separationSq r R u))⁻¹) =
      2 / max r R := by
  rcases hr.eq_or_lt with hzero | hr
  · subst r
    norm_num [separationSq, Real.sqrt_sq hR.le, max_eq_right hR.le, div_eq_mul_inv]
  have hsep (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) 1) :
      0 < separationSq r R u :=
    separationSq_pos hr.le hR.le hne (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      exact hu.2)
  have hi : IntervalIntegrable
      (fun u => (Real.sqrt (separationSq r R u))⁻¹) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    exact (Real.continuous_sqrt.comp_continuousOn (by unfold separationSq; fun_prop)).inv₀
      (fun u hu => (Real.sqrt_pos.2 (hsep u hu)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => angular_antiderivative hr hR (hsep u hu)) hi]
  have hplus : separationSq r R (-1) = (r + R) ^ 2 := by unfold separationSq; ring
  have hminus : separationSq r R 1 = (r - R) ^ 2 := by unfold separationSq; ring
  rw [hplus, hminus, Real.sqrt_sq_eq_abs, Real.sqrt_sq (add_nonneg hr.le hR.le)]
  rcases lt_or_gt_of_ne hne with hin | hout
  · rw [abs_of_neg (sub_neg.mpr hin), max_eq_right hin.le]
    field_simp [hr.ne', hR.ne']
    ring
  · rw [abs_of_pos (sub_pos.mpr hout), max_eq_left hout.le]
    field_simp [hr.ne', hR.ne']
    ring

theorem angular_set_integral {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hne : r ≠ R) :
    (∫ u in Icc (-1 : ℝ) 1, (Real.sqrt (separationSq r R u))⁻¹) =
      2 / max r R := by
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
    ← integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact angular_integral hr hR hne

end

end LeanEinstein.Stage2.NewtonShell
