/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import LeanPool.C19FieldSectors.NewtonShell.Angular
public import LeanPool.C19FieldSectors.NewtonShell.Surface

/-! # The spherical Newton kernel -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open MeasureTheory Set
open scoped ENNReal

/-- Dilate the geometric unit-sphere source by its physical radius. -/
def shellPosition (R : ℝ) (x : UnitSphere) : Space := R • (x : Space)

theorem shellPosition_measurable (R : ℝ) : Measurable (shellPosition R) := by
  unfold shellPosition
  exact ((continuous_subtype_val : Continuous (Subtype.val : UnitSphere → Space)).const_smul
    R).measurable

theorem shellPosition_norm {R : ℝ} (hR : 0 ≤ R) (x : UnitSphere) :
    ‖shellPosition R x‖ = R := by
  rw [shellPosition, norm_smul, norm_unit, mul_one, Real.norm_of_nonneg hR]

/-- The kernel measured by the continuum clock tangent. -/
def shellKernel (R : ℝ) (y : Space) (x : UnitSphere) : ℝ := ‖y - shellPosition R x‖⁻¹

private theorem shellKernel_measurable (R : ℝ) (y : Space) : Measurable (shellKernel R y) :=
  (measurable_const.sub (shellPosition_measurable R)).norm.inv

/-- A position at signed coordinate r along the first orthonormal axis. -/
def axis (r : ℝ) : Space := EuclideanSpace.single 0 r

theorem axis_norm (r : ℝ) : ‖axis r‖ = |r| := by
  rw [axis, PiLp.norm_single, Real.norm_eq_abs]

private theorem axis_dist_sq {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (x : UnitSphere) :
    ‖axis r - shellPosition R x‖ ^ 2 = separationSq r R (height x) := by
  rw [norm_sub_sq_real, axis_norm, abs_of_nonneg hr, shellPosition_norm hR,
    shellPosition, real_inner_smul_right, axis, EuclideanSpace.inner_single_left]
  change r ^ 2 - 2 * (R * (r * height x)) + R ^ 2 = separationSq r R (height x)
  unfold separationSq
  ring

private theorem axis_kernel {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (x : UnitSphere) :
    shellKernel R (axis r) x = (Real.sqrt (separationSq r R (height x)))⁻¹ := by
  rw [← axis_dist_sq hr hR, Real.sqrt_sq (norm_nonneg _)]
  rfl

private theorem axis_angular_average {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hne : r ≠ R) :
    (∫ x, shellKernel R (axis r) x ∂surface) = 4 * Real.pi / max r R := by
  let f := fun u => (Real.sqrt (separationSq r R u))⁻¹
  have hf : Measurable f := (show Continuous (fun u => Real.sqrt (separationSq r R u)) from by
    unfold separationSq
    fun_prop).measurable.inv
  calc
    (∫ x, shellKernel R (axis r) x ∂surface) = ∫ x, f (height x) ∂surface := by
      apply integral_congr_ae
      exact ae_of_all _ (axis_kernel hr hR.le)
    _ = ∫ u, f u ∂(surface.map height) :=
      (integral_map height_measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = 4 * Real.pi / max r R := by
      rw [height_distribution, heightMeasure, integral_smul_measure, ENNReal.toReal_ofReal
        (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
      change (2 * Real.pi) * (∫ u in Icc (-1 : ℝ) 1, _) = _
      rw [angular_set_integral hr hR hne]
      ring

private theorem shellKernel_rotate (R : ℝ) (y : Space) (e : Space ≃ₗᵢ[ℝ] Space) (x : UnitSphere) :
    shellKernel R (e y) (sphereMap e x) = shellKernel R y x := by
  have eq : e y - shellPosition R (sphereMap e x) = e (y - shellPosition R x) := by
    simp only [e.map_sub, shellPosition, e.map_smul]
    rfl
  unfold shellKernel
  rw [eq, e.norm_map]

theorem integral_shell_rotate (R : ℝ) (y : Space) (e : Space ≃ₗᵢ[ℝ] Space) :
    (∫ x, shellKernel R (e y) x ∂surface) = ∫ x, shellKernel R y x ∂surface := by
  calc
    _ = ∫ x, shellKernel R (e y) x ∂(surface.map (sphereMap e)) := by
      rw [(sphereMap_preserves e).map_eq]
    _ = ∫ x, shellKernel R (e y) (sphereMap e x) ∂surface :=
      integral_map (sphereMap_measurable e).aemeasurable
        (shellKernel_measurable R (e y)).aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ (shellKernel_rotate R y e))

/-- Exact spherical shell law at every detector off the surface. The geometric
source and its total weight are fixed before choosing the detector. -/
theorem shell_integral {R : ℝ} (hR : 0 < R) (y : Space) (hy : ‖y‖ ≠ R) :
    (∫ x, shellKernel R y x ∂surface) = surface.real univ / max ‖y‖ R := by
  have h : ‖y‖ = ‖axis ‖y‖‖ := by rw [axis_norm, abs_of_nonneg (norm_nonneg y)]
  let e := ((ℝ ∙ (y - axis ‖y‖))ᗮ).reflection
  have he : e y = axis ‖y‖ := Submodule.reflection_sub h
  rw [← integral_shell_rotate R y e, he, axis_angular_average (norm_nonneg y) hR hy]
  rw [measureReal_def, surface_univ, ENNReal.toReal_ofReal (by positivity)]

end

end LeanEinstein.Stage2.NewtonShell
