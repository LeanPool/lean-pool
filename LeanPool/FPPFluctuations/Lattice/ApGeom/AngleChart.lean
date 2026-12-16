/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Comparing angles and slopes in the right half-plane. -/

public section

namespace FPPLattice

open Set Filter CurvatureVariance InnerProductGeometry
open scoped Topology RealInnerProductSpace

theorem apGeom_pt2_smul (c a b : ℝ) : c • pt2 a b = pt2 (c * a) (c * b) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl

theorem apGeom_pt2_norm (a b : ℝ) : ‖pt2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  change ‖a‖ ^ 2 + b ^ 2 = a ^ 2 + b ^ 2
  rw [Real.norm_eq_abs, sq_abs]

private theorem apGeom_angle_chart (s t : ℝ) :
    angle (pt2 1 s) (pt2 1 t) = |Real.arctan s - Real.arctan t| := by
  have hs := Real.arctan_mem_Ioo s
  have ht := Real.arctan_mem_Ioo t
  have hab : |Real.arctan s - Real.arctan t| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith only [hs.1, ht.2], by linarith only [ht.1, hs.2]⟩
  apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨abs_nonneg _, hab⟩
  rw [cos_angle, Real.cos_abs, Real.cos_sub, Real.cos_arctan, Real.cos_arctan,
    Real.sin_arctan, Real.sin_arctan, apGeom_pt2_norm, apGeom_pt2_norm, one_pow]
  have hi : ⟪pt2 1 s, pt2 1 t⟫ = 1 + s * t := by
    change ⟪(1 : ℝ), (1 : ℝ)⟫ +
      ⟪(pt2 1 s).snd, (pt2 1 t).snd⟫ = _
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    change 1 * 1 + t * s = _
    ring
  rw [hi]
  have hs' : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have ht' : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- On the positive slope chart, angle is bounded by the difference in slopes. -/
theorem apGeom_angle_le_abs_sub (s t : ℝ) : angle (pt2 1 s) (pt2 1 t) ≤ |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.arctan) (s := univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt)
    (fun x _ => by
      rw [(Real.hasDerivAt_arctan x).deriv, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith only [sq_nonneg x])
    convex_univ (mem_univ t) (mem_univ s)
  rw [apGeom_angle_chart]
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- The angle to `(1, t₀)` controls the slope: for `a > 0`,
`|b/a − t₀| ≤ C · angle` when the angle is at most `π/8` (used to turn eq. `dir` into slopes). -/
theorem abs_div_sub_le_mul_angle (t₀ : ℝ) (ht₀ : |t₀| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a →
      InnerProductGeometry.angle (pt2 a b) (pt2 1 t₀) ≤ Real.pi / 8 →
        |b / a - t₀| ≤ C * InnerProductGeometry.angle (pt2 a b) (pt2 1 t₀) := by
  let k := 3 * Real.pi / 8
  let M := Real.cos k
  have hk : 0 < k := by dsimp [k]; linarith only [Real.pi_pos]
  have hkp : k < Real.pi / 2 := by dsimp [k]; linarith only [Real.pi_pos]
  have hM : 0 < M := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hk, Real.pi_pos], hkp⟩
  refine ⟨1 / M ^ 2, by positivity, ?_⟩
  intro a b ha hangle
  have hchart : pt2 a b = a • pt2 1 (b / a) := by
    rw [apGeom_pt2_smul, mul_one, mul_comm a, div_mul_cancel₀ _ ha.ne']
  rw [hchart, angle_smul_left_of_pos _ _ ha, apGeom_angle_chart] at hangle ⊢
  let x := Real.arctan t₀
  let y := Real.arctan (b / a)
  have hlo := Real.arctan_strictMono.monotone (abs_le.mp ht₀).1
  have hhi := Real.arctan_strictMono.monotone (abs_le.mp ht₀).2
  rw [Real.arctan_neg, Real.arctan_one] at hlo
  rw [Real.arctan_one] at hhi
  have hx : x ∈ Icc (-k) k := ⟨by dsimp [x, k]; linarith only [hlo, Real.pi_pos],
    by dsimp [x, k]; linarith only [hhi, Real.pi_pos]⟩
  obtain ⟨hylo, hyhi⟩ := abs_le.mp hangle
  have hy : y ∈ Icc (-k) k := ⟨by dsimp [y, k]; linarith only [hlo, hylo],
    by dsimp [y, k]; linarith only [hhi, hyhi]⟩
  have hcos {z : ℝ} (hz : z ∈ Icc (-k) k) : M ≤ Real.cos z := by
    rw [← Real.cos_abs z]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z)
      (by linarith only [hkp, Real.pi_pos]) (abs_le.mpr hz)
  have hd {z : ℝ} (hz : z ∈ Icc (-k) k) :
      HasDerivAt Real.tan (1 / Real.cos z ^ 2) z :=
    Real.hasDerivAt_tan (hM.trans_le (hcos hz)).ne'
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.tan)
    (fun _ hz => (hd hz).differentiableAt)
    (fun _ hz => by
      rw [(hd hz).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hM) (pow_le_pow_left₀ hM.le (hcos hz) 2))
    (convex_Icc (-k) k) hx hy
  simpa only [x, y, Real.tan_arctan, Real.norm_eq_abs] using h

end FPPLattice
