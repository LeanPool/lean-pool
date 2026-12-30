/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.C1.CircleGeometry
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Lattice norms in complex coordinates

Transport the differential through the planar isometry and derive a uniform Lipschitz bound
from the values of the norm on the two coordinate vectors.
-/

public section

namespace FPPLattice

open CurvatureVariance
open scoped NNReal

/-- The lattice norm in complex coordinates. -/
@[expose] noncomputable def latticeComplexNorm (μ : PtNorm 1) (z : ℂ) : ℝ :=
  μ.val (latticeComplexToPt z)

theorem latticeComplexNorm_smul (μ : PtNorm 1) (r : ℝ) (z : ℂ) :
    latticeComplexNorm μ (r • z) = |r| * latticeComplexNorm μ z := by
  rw [latticeComplexNorm, map_smul, map_smul_eq_mul, Real.norm_eq_abs]
  rfl

theorem lattice_complex_decompose (z : ℂ) :
    z = z.re • (1 : ℂ) + z.im • Complex.I := by
  apply Complex.ext <;> simp

theorem latticeComplexNorm_exists_lipschitz (μ : PtNorm 1) :
    ∃ K : ℝ≥0, LipschitzWith K (latticeComplexNorm μ) := by
  let K : ℝ≥0 := ⟨latticeComplexNorm μ 1 + latticeComplexNorm μ Complex.I,
    add_nonneg (apply_nonneg μ.val _) (apply_nonneg μ.val _)⟩
  have hb (z : ℂ) : latticeComplexNorm μ z ≤ K * ‖z‖ := by
    calc
      latticeComplexNorm μ z ≤
          latticeComplexNorm μ (z.re • (1 : ℂ)) + latticeComplexNorm μ (z.im • Complex.I) := by
        conv_lhs => rw [latticeComplexNorm, lattice_complex_decompose z, map_add]
        exact map_add_le_add μ.val _ _
      _ ≤ K * ‖z‖ := by
        change _ ≤ (latticeComplexNorm μ 1 + latticeComplexNorm μ Complex.I) * ‖z‖
        rw [latticeComplexNorm_smul, latticeComplexNorm_smul, add_mul,
          mul_comm (latticeComplexNorm μ 1), mul_comm (latticeComplexNorm μ Complex.I)]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (apply_nonneg μ.val _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (apply_nonneg μ.val _))
  refine ⟨K, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, latticeComplexNorm, latticeComplexNorm]
  refine (μ.val.norm_sub_map_le_sub _ _).trans ?_
  simpa only [latticeComplexNorm, map_sub] using hb (z - w)

theorem latticeComplexNorm_fderiv_bound {μ : PtNorm 1} {K : ℝ≥0}
    (hK : LipschitzWith K (latticeComplexNorm μ)) (z : ℂ) :
    ‖fderiv ℝ (latticeComplexNorm μ) z‖ ≤ K :=
  norm_fderiv_le_of_lipschitz ℝ hK

theorem latticeComplexNorm_differentiableAt_iff (μ : PtNorm 1) (z : ℂ) :
    DifferentiableAt ℝ (latticeComplexNorm μ) z ↔
      DifferentiableAt ℝ (fun x => μ.val x) (latticeComplexToPt z) := by
  constructor
  · intro h
    have hcomp : DifferentiableAt ℝ (fun x => latticeComplexNorm μ (latticeComplexToPt.symm x))
        (latticeComplexToPt z) := by
      have h' : DifferentiableAt ℝ (latticeComplexNorm μ)
          (latticeComplexToPt.symm (latticeComplexToPt z)) := by
        rwa [LinearIsometryEquiv.symm_apply_apply]
      exact h'.comp (latticeComplexToPt z)
        latticeComplexToPt.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
    simpa only [latticeComplexNorm, LinearIsometryEquiv.apply_symm_apply] using hcomp
  · intro h
    exact h.comp z latticeComplexToPt.toLinearIsometry.toContinuousLinearMap.differentiableAt

theorem latticeComplexNorm_fderiv (μ : PtNorm 1) (z : ℂ)
    (hz : DifferentiableAt ℝ (latticeComplexNorm μ) z) :
    fderiv ℝ (latticeComplexNorm μ) z =
      (fderiv ℝ (fun x => μ.val x) (latticeComplexToPt z)).comp
        latticeComplexToPt.toLinearIsometry.toContinuousLinearMap := by
  exact (((latticeComplexNorm_differentiableAt_iff μ z).mp hz).hasFDerivAt.comp z
    latticeComplexToPt.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv

theorem latticeComplexNorm_fderiv_sub_norm (μ : PtNorm 1) {z w : ℂ}
    (hz : DifferentiableAt ℝ (latticeComplexNorm μ) z)
    (hw : DifferentiableAt ℝ (latticeComplexNorm μ) w) :
    ‖fderiv ℝ (latticeComplexNorm μ) z - fderiv ℝ (latticeComplexNorm μ) w‖ =
      ‖fderiv ℝ (fun x => μ.val x) (latticeComplexToPt z) -
        fderiv ℝ (fun x => μ.val x) (latticeComplexToPt w)‖ := by
  rw [latticeComplexNorm_fderiv μ z hz, latticeComplexNorm_fderiv μ w hw,
    ← ContinuousLinearMap.sub_comp]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ latticeComplexToPt

theorem isC1HolderOnCircle_iff_complex (μ : PtNorm 1) (α : ℝ) :
    IsC1HolderOnCircle μ α ↔
      (∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ (latticeComplexNorm μ) z) ∧
        ∃ C : ℝ, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
          ‖fderiv ℝ (latticeComplexNorm μ) z - fderiv ℝ (latticeComplexNorm μ) w‖ ≤
            C * ‖z - w‖ ^ α := by
  constructor
  · rintro ⟨hd, C, hC⟩
    have hc (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℝ (latticeComplexNorm μ) z :=
      (latticeComplexNorm_differentiableAt_iff μ z).mpr (hd _ (by simpa using hz))
    refine ⟨hc, C, fun z w hz hw => ?_⟩
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have hw' : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    rw [latticeComplexNorm_fderiv_sub_norm μ (hc z hz') (hc w hw')]
    simpa only [← map_sub, LinearIsometryEquiv.norm_map] using
      hC (latticeComplexToPt z) (latticeComplexToPt w) (by simpa using hz) (by simpa using hw)
  · rintro ⟨hd, C, hC⟩
    refine ⟨fun x hx => ?_, C, fun x y hx hy => ?_⟩
    · obtain ⟨z, rfl⟩ := latticeComplexToPt.surjective x
      exact (latticeComplexNorm_differentiableAt_iff μ z).mp (hd z (by simpa using hx))
    · obtain ⟨z, rfl⟩ := latticeComplexToPt.surjective x
      obtain ⟨w, rfl⟩ := latticeComplexToPt.surjective y
      simp only [LinearIsometryEquiv.norm_map] at hx hy
      have hz := hd z (norm_ne_zero_iff.mp (by rw [hx]; norm_num))
      have hw := hd w (norm_ne_zero_iff.mp (by rw [hy]; norm_num))
      rw [← latticeComplexNorm_fderiv_sub_norm μ hz hw, ← map_sub,
        LinearIsometryEquiv.norm_map]
      exact hC z w hx hy

end FPPLattice
