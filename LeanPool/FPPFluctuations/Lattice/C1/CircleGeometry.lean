/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Euclidean coordinates and angle parametrization in the planar lattice model
-/

public section

namespace FPPLattice

open CurvatureVariance

/-- Identify the complex plane with the Euclidean point space used in the lattice model. -/
@[expose] noncomputable def latticeComplexToPt : ℂ ≃ₗᵢ[ℝ] Pt 1 where
  toFun z := pt2 z.re z.im
  invFun x := ⟨x.fst, x.snd 0⟩
  left_inv z := Complex.ext rfl rfl
  right_inv x := by
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  map_add' z w := by
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      rfl
  map_smul' r z := by
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · change (r • z).re = r * z.re
      exact RCLike.smul_re r z
    · apply PiLp.ext
      intro i
      change (r • z).im = r * z.im
      exact RCLike.smul_im r z
  norm_map' z := by
    change ‖pt2 z.re z.im‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, ← Complex.normSq_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    change ‖z.re‖ ^ 2 + z.im ^ 2 = _
    simp [Real.norm_eq_abs, Complex.normSq_apply, sq]

theorem latticeComplexToPt_apply (z : ℂ) : latticeComplexToPt z = pt2 z.re z.im := rfl

/-- Complex unit vector at angle `θ`. -/
@[expose] noncomputable def latticeCircle (θ : ℝ) : ℂ :=
  ⟨Real.cos θ, Real.sin θ⟩

theorem latticeCircle_exp (θ : ℝ) : latticeCircle θ = Complex.exp (Complex.I * θ) := by
  apply Complex.ext <;> simp [latticeCircle, Complex.exp_re, Complex.exp_im]

theorem latticeCircle_norm (θ : ℝ) : ‖latticeCircle θ‖ = 1 := by
  rw [latticeCircle_exp, Complex.norm_exp]
  simp

theorem latticeCircle_add (θ φ : ℝ) :
    latticeCircle (θ + φ) = latticeCircle θ * latticeCircle φ := by
  simp only [latticeCircle_exp, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem latticeCircle_arg (z : ℂ) : z = ‖z‖ • latticeCircle z.arg := by
  apply Complex.ext
  · simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, latticeCircle] using (Complex.norm_mul_cos_arg z).symm
  · simpa only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, latticeCircle] using (Complex.norm_mul_sin_arg z).symm

theorem latticeCircle_hasDerivAt (θ : ℝ) :
    HasDerivAt latticeCircle (Complex.I * latticeCircle θ) θ := by
  have he : latticeCircle = fun t : ℝ =>
      Complex.ofRealCLM (Real.cos t) + Complex.I * Complex.ofRealCLM (Real.sin t) := by
    funext t
    apply Complex.ext <;> simp only [latticeCircle, Complex.ofRealCLM_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add,
      one_mul]
  rw [he]
  convert ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).const_mul
      Complex.I)) using 1
  · rfl
  · apply Complex.ext <;> simp [
      Complex.ofRealCLM_apply, Complex.mul_re, Complex.mul_im]

theorem latticeCircle_chord (θ φ : ℝ) :
    ‖latticeCircle θ - latticeCircle φ‖ = ‖latticeCircle (θ - φ) - 1‖ := by
  have h : latticeCircle θ = latticeCircle φ * latticeCircle (θ - φ) := by
    rw [← latticeCircle_add, add_sub_cancel]
  rw [h, show latticeCircle φ * latticeCircle (θ - φ) - latticeCircle φ =
    latticeCircle φ * (latticeCircle (θ - φ) - 1) by rw [mul_sub, mul_one],
    norm_mul, latticeCircle_norm, one_mul]

theorem latticeCircle_chord_le (θ φ : ℝ) :
    ‖latticeCircle θ - latticeCircle φ‖ ≤ |θ - φ| := by
  rw [latticeCircle_chord, latticeCircle_exp, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Unit complex numbers have representatives separated by at most `π/2` times the chord. -/
theorem latticeCircle_close_angles {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ θ φ : ℝ, latticeCircle θ = z ∧ latticeCircle φ = w ∧
      |θ - φ| ≤ (Real.pi / 2) * ‖z - w‖ := by
  let u := w / z
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hu : ‖u‖ = 1 := by simp [u, hz, hw]
  have hzu : latticeCircle z.arg = z := by
    simpa only [hz, one_smul] using (latticeCircle_arg z).symm
  have huu : latticeCircle u.arg = u := by
    simpa only [hu, one_smul] using (latticeCircle_arg u).symm
  refine ⟨z.arg, z.arg + u.arg, hzu, ?_, ?_⟩
  · rw [latticeCircle_add, hzu, huu, mul_div_cancel₀ _ hz0]
  have hc : ‖z - w‖ = ‖Complex.exp (Complex.I * u.arg) - 1‖ := by
    rw [← latticeCircle_exp, huu]
    have h : w = z * u := (mul_div_cancel₀ _ hz0).symm
    calc
      ‖z - w‖ = ‖w - z‖ := norm_sub_rev _ _
      _ = ‖z * (u - 1)‖ := by rw [mul_sub, mul_one, ← h]
      _ = ‖u - 1‖ := by rw [norm_mul, hz, one_mul]
  have hb : |u.arg / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num)]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩
  rw [show z.arg - (z.arg + u.arg) = -u.arg by ring, abs_neg, hc,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  calc
    |u.arg| = Real.pi * (2 / Real.pi * (|u.arg| / 2)) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi * |Real.sin (u.arg / 2)| :=
      mul_le_mul_of_nonneg_left hs Real.pi_pos.le
    _ = Real.pi / 2 * (2 * |Real.sin (u.arg / 2)|) := by ring

end FPPLattice
