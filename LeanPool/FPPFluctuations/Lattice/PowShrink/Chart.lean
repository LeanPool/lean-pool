/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import LeanPool.FPPFluctuations.Lattice.PowWidth.Comparison
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.C1.SlopeChart
import LeanPool.FPPFluctuations.Lattice.Dual
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Transfer from inverse slope control to inverse support control on the circle. -/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem pow_shrink_rotate_to_chart (μ : PtNorm 1)
    (hs : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hr : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (z : ℂ) :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, latticeComplexNorm μ ∘ R = latticeComplexNorm μ ∧ |(R z).im| ≤ (R z).re := by
  have hn (w : ℂ) : latticeComplexNorm μ (-w) = latticeComplexNorm μ w := by
    rw [← neg_one_smul ℝ w, latticeComplexNorm_smul, abs_neg, abs_one, one_mul]
  have hi (w : ℂ) : latticeComplexNorm μ (Complex.I * w) = latticeComplexNorm μ w := by
    simp only [latticeComplexNorm, latticeComplexToPt_apply, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    rw [hs (-w.im) w.re, ← hr w.re w.im]
  by_cases hp : 0 ≤ z.re + z.im <;> by_cases hm : 0 ≤ z.re - z.im
  · refine ⟨LinearIsometryEquiv.refl ℝ ℂ, rfl, ?_⟩
    change |z.im| ≤ z.re
    exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩
  · refine ⟨rotation ⟨-Complex.I, by rw [← Submonoid.mem_carrier, Submonoid.unitSphere,
    mem_sphere_zero_iff_norm, norm_neg, Complex.norm_I]⟩, funext fun w => ?_, ?_⟩
    · change latticeComplexNorm μ (-Complex.I * w) = latticeComplexNorm μ w
      rw [neg_mul, hn, hi]
    · change |(-Complex.I * z).im| ≤ (-Complex.I * z).re
      simp only [neg_mul, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_neg, abs_neg, abs_le]
      exact ⟨by linarith only [hp], by linarith only [hm]⟩
  · refine ⟨rotation ⟨Complex.I, by rw [← Submonoid.mem_carrier, Submonoid.unitSphere,
    mem_sphere_zero_iff_norm, Complex.norm_I]⟩, funext hi, ?_⟩
    change |(Complex.I * z).im| ≤ (Complex.I * z).re
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, zero_sub, abs_le]
    exact ⟨by linarith only [hm], by linarith only [hp]⟩
  · refine ⟨rotation ⟨-1, by rw [← Submonoid.mem_carrier, Submonoid.unitSphere,
    mem_sphere_zero_iff_norm, norm_neg, norm_one]⟩, funext fun w => ?_, ?_⟩
    · change latticeComplexNorm μ (-1 * w) = latticeComplexNorm μ w
      rw [neg_one_mul, hn]
    · change |(-1 * z).im| ≤ (-1 * z).re
      rw [neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg, abs_le]
      exact ⟨by linarith only [hm], by linarith only [hp]⟩

private theorem pow_shrink_fderiv_rotation (μ : PtNorm 1) (R : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hR : latticeComplexNorm μ ∘ R = latticeComplexNorm μ) {z : ℂ}
    (hd : DifferentiableAt ℝ (latticeComplexNorm μ) (R z)) :
    fderiv ℝ (latticeComplexNorm μ) z =
      (fderiv ℝ (latticeComplexNorm μ) (R z)).comp R.toLinearIsometry.toContinuousLinearMap := by
  have h := (hd.hasFDerivAt.comp z R.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (latticeComplexNorm μ ∘ R) z = _ at h
  rwa [hR] at h

private theorem pow_shrink_norm_sub_le_of_slopes {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hz₀ : 0 < z.re) (hw₀ : 0 < w.re) :
    ‖z - w‖ ≤ 2 * |z.im / z.re - w.im / w.re| := by
  let Z := 1 + (z.im / z.re) • Complex.I
  let W := 1 + (w.im / w.re) • Complex.I
  have hZ : z.re • Z = z := by
    change z.re • ((1 : ℂ) + (z.im / z.re) • Complex.I) = z
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hz₀.ne']
    exact (lattice_complex_decompose z).symm
  have hW : w.re • W = w := by
    change w.re • ((1 : ℂ) + (w.im / w.re) • Complex.I) = w
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hw₀.ne']
    exact (lattice_complex_decompose w).symm
  have hzn : z.re * ‖Z‖ = 1 := by
    have hh := congrArg norm hZ
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hz₀, hz] at hh
  have hwn : w.re * ‖W‖ = 1 := by
    have hh := congrArg norm hW
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hw₀, hw] at hh
  have hscalar : (z.re - w.re) * ‖W‖ = z.re * (‖W‖ - ‖Z‖) := by
    nlinarith only [hzn, hwn]
  have hdist : ‖Z - W‖ = |z.im / z.re - w.im / w.re| := by
    change ‖(1 + (z.im / z.re) • Complex.I) - (1 + (w.im / w.re) • Complex.I)‖ = _
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs]
  calc
    ‖z - w‖ = ‖z.re • (Z - W) + (z.re - w.re) • W‖ := by
      rw [show z.re • (Z - W) + (z.re - w.re) • W = z.re • Z - w.re • W by
        rw [smul_sub, sub_smul]; abel, hZ, hW]
    _ ≤ ‖z.re • (Z - W)‖ + ‖(z.re - w.re) • W‖ := norm_add_le _ _
    _ = z.re * ‖Z - W‖ + z.re * |‖W‖ - ‖Z‖| := by
      have ha := congrArg abs hscalar
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg W), abs_of_pos hz₀] at ha
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz₀, ha]
    _ ≤ ‖Z - W‖ + ‖Z - W‖ := by
      have hr : z.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans_eq hz)
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hr)
        ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le Z W))
    _ = _ := by rw [hdist, two_mul]

/-- At sufficiently close supports, the distance of unit directions is bounded by twice the width
in a common slope chart. -/
theorem pow_shrink_circle_le_width (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hs : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hr : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
      ∀ l : ℝ, ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤ θ →
      ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤ Real.exp (-l) →
      ∃ t : Icc (-1 : ℝ) 1, ‖e - e'‖ ≤ 2 * powWidth μ t l := by
  obtain ⟨θ, hθ, hinv⟩ := exists_norm_sub_le_of_norm_fderiv_sub_le μ hS hC1.1
    (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨hd, _⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨hc, _⟩ := (isC1HolderOnCircle_iff_complex μ (1 / 4)).mp hC1
  refine ⟨θ, hθ, fun e e' he he' l hnear hsmall => ?_⟩
  obtain ⟨z, rfl⟩ := latticeComplexToPt.surjective e
  obtain ⟨w, rfl⟩ := latticeComplexToPt.surjective e'
  obtain ⟨R, hR, hcone⟩ := pow_shrink_rotate_to_chart μ hs hr w
  have hnorm (p q : ℂ) : ‖R p - R q‖ = ‖latticeComplexToPt p - latticeComplexToPt q‖ := by
    rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hz : ‖R z‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using he
  have hw : ‖R w‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using he'
  have hzw := hinv _ _ he he' hnear
  rw [← hnorm] at hzw
  have hre : |(R z).re - (R w).re| ≤ 1 / 16 := (Complex.abs_re_le_norm (R z - R w)).trans hzw
  have him : |(R z).im - (R w).im| ≤ 1 / 16 := (Complex.abs_im_le_norm (R z - R w)).trans hzw
  have hwr : (1 / 2 : ℝ) ≤ (R w).re := by
    have hh := Complex.norm_le_abs_re_add_abs_im (R w)
    rw [hw, abs_of_nonneg ((abs_nonneg _).trans hcone)] at hh
    linarith only [hh, hcone]
  have hzr : 0 < (R z).re := by linarith only [(abs_le.mp hre).1, hwr]
  have hwpos : 0 < (R w).re := by linarith only [hwr]
  let s := (R z).im / (R z).re
  let t : Icc (-1 : ℝ) 1 := ⟨(R w).im / (R w).re, lattice_slope_mem_Icc hwpos hcone⟩
  have hs : s ∈ Icc (-2 : ℝ) 2 := by
    have h : |(R z).im| ≤ 2 * (R z).re := by
      have hi := abs_le.mp him
      have hd' := abs_le.mp hre
      exact abs_le.mpr ⟨by linarith only [hi.1, hd'.1, (abs_le.mp hcone).1, hwr],
        by linarith only [hi.2, hd'.1, (abs_le.mp hcone).2, hwr]⟩
    exact abs_le.mp (by dsimp [s]; rw [abs_div, abs_of_pos hzr, div_le_iff₀ hzr]; exact h)
  have hzd : DifferentiableAt ℝ (latticeComplexNorm μ) (R z) := by
    apply hc _ (norm_ne_zero_iff.mp ?_)
    rw [hz]
    norm_num
  have hwd : DifferentiableAt ℝ (latticeComplexNorm μ) (R w) := by
    apply hc _ (norm_ne_zero_iff.mp ?_)
    rw [hw]
    norm_num
  have hz' : z ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hz; norm_num at hz
  have hw' : w ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hw; norm_num at hw
  rw [← latticeComplexNorm_fderiv_sub_norm μ (hc _ hz') (hc _ hw'),
    pow_shrink_fderiv_rotation μ R hR hzd, pow_shrink_fderiv_rotation μ R hR hwd,
    ← ContinuousLinearMap.sub_comp] at hsmall
  change ‖(fderiv ℝ (latticeComplexNorm μ) (R z) - fderiv ℝ (latticeComplexNorm μ) (R w)).comp
    (R : ℂ →L[ℝ] ℂ)‖ ≤ _ at hsmall
  rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ R] at hsmall
  have hderiv (p : ℂ) (hp : 0 < p.re) :
      fderiv ℝ (latticeComplexNorm μ) p Complex.I = deriv (slopeCost μ) (p.im / p.re) := by
    rw [(latticeComplexNorm_hasFDerivAt_of_slopeCost μ hp (hd _)).fderiv]
    simp
  have hh := (fderiv ℝ (latticeComplexNorm μ) (R z) -
    fderiv ℝ (latticeComplexNorm μ) (R w)).le_opNorm Complex.I
  rw [sub_apply, hderiv _ hzr, hderiv _ hwpos, Complex.norm_I, mul_one,
    Real.norm_eq_abs] at hh
  have hwidth := pow_abs_sub_center_le_width μ t l (s := s) ⟨hs, hh.trans hsmall⟩
  exact ⟨t, (hnorm z w).symm.trans_le ((pow_shrink_norm_sub_le_of_slopes hz hw hzr hwpos).trans
    (mul_le_mul_of_nonneg_left hwidth (by norm_num)))⟩

end FPPLattice
