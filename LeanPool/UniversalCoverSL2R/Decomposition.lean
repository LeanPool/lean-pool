/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.UniversalCoverSL2R.CircleAction
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Homotopy.Equiv

/-!
# `SL(2, ℝ)` is homeomorphic to the product of the circle and the plane

Every matrix of `SL(2, ℝ)` is, in a unique way, the product of a rotation and of an upper triangular
matrix `(eˡ, x; 0, e⁻ˡ)`. The rotation is the direction of the first column and `eˡ` its norm.
This is the Iwasawa decomposition with the coordinates written out, in the form needed here: a
homeomorphism onto `𝕊¹ × ℝ × ℝ`. Tau Ceti has the decomposition `K × A × N ≃ₜ SL(n, ℝ)` for
every `n`, with its factors given as subgroups (`TauCeti.iwasawaSLHomeomorph`).

## Main results

* `homeomorphCircleProd`: `SL(2, ℝ) ≃ₜ 𝕊¹ × ℝ × ℝ`;
* `rotationHomotopyEquiv`: the inclusion of the circle, as the group of rotations, is a homotopy
  equivalence.
-/

@[expose] public noncomputable section

namespace LeanPool.UniversalCoverSL2R

open Matrix (SpecialLinearGroup)
open Topology
open scoped MatrixGroups unitInterval

/-- The matrix `(z, iz)·(eˡ, x; 0, e⁻ˡ)`: the product of a rotation and of an upper
triangular matrix. -/
def rotationMulUpper (z : Circle) (l x : ℝ) : SL(2, ℝ) :=
  ⟨!![(z : ℂ).re * Real.exp l, (z : ℂ).re * x - (z : ℂ).im * Real.exp (-l);
      (z : ℂ).im * Real.exp l, (z : ℂ).im * x + (z : ℂ).re * Real.exp (-l)], by
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have h2 : Real.exp l * Real.exp (-l) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Matrix.det_fin_two_of]
    linear_combination Real.exp l * Real.exp (-l) * h + h2⟩

lemma det_coe_ne_zero (M : SL(2, ℝ)) : (M : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
  rw [M.det_coe]
  exact one_ne_zero

/-- The first column of a matrix of `SL(2, ℝ)`, as a complex number. -/
def firstColumn (M : SL(2, ℝ)) : ℂ := matrixAction M 1

lemma firstColumn_ne_zero (M : SL(2, ℝ)) : firstColumn M ≠ 0 :=
  matrixAction_ne_zero (det_coe_ne_zero M) one_ne_zero

lemma firstColumn_re (M : SL(2, ℝ)) : (firstColumn M).re = M 0 0 := by
  simp [firstColumn, matrixAction]

lemma firstColumn_im (M : SL(2, ℝ)) : (firstColumn M).im = M 1 0 := by
  simp [firstColumn, matrixAction]

lemma continuous_firstColumn : Continuous firstColumn := by
  have h : firstColumn = fun M : SL(2, ℝ) => ((M 0 0 : ℝ) : ℂ) + (M 1 0 : ℝ) * Complex.I := by
    ext M
    apply Complex.ext <;> simp [firstColumn_re, firstColumn_im]
  rw [h]
  have h1 : ∀ i j, Continuous fun M : SL(2, ℝ) => M i j := fun i j => by fun_prop
  exact (Complex.continuous_ofReal.comp (h1 0 0)).add
    ((Complex.continuous_ofReal.comp (h1 1 0)).mul continuous_const)

lemma firstColumn_rotationMulUpper (z : Circle) (l x : ℝ) :
    firstColumn (rotationMulUpper z l x) = Real.exp l * (z : ℂ) := by
  apply Complex.ext
  · rw [firstColumn_re, Complex.re_ofReal_mul, mul_comm]
    rfl
  · rw [firstColumn_im, Complex.im_ofReal_mul, mul_comm]
    rfl

lemma norm_firstColumn_rotationMulUpper (z : Circle) (l x : ℝ) :
    ‖firstColumn (rotationMulUpper z l x)‖ = Real.exp l := by
  rw [firstColumn_rotationMulUpper, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos l).le]

/-- `SL(2, ℝ)` is homeomorphic to `𝕊¹ × ℝ × ℝ`, by the decomposition `(z, iz)·(eˡ, x; 0, e⁻ˡ)`,
where `z` is the direction of the first column and `l` the logarithm of its norm. -/
def homeomorphCircleProd : SL(2, ℝ) ≃ₜ Circle × ℝ × ℝ where
  toFun M := (direction (firstColumn M) (firstColumn_ne_zero M), Real.log ‖firstColumn M‖,
    (M 0 0 * M 0 1 + M 1 0 * M 1 1) / ‖firstColumn M‖)
  invFun p := rotationMulUpper p.1 p.2.1 p.2.2
  left_inv M := by
    have hr : ‖firstColumn M‖ ≠ 0 := norm_ne_zero_iff.2 (firstColumn_ne_zero M)
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rw [← Matrix.det_fin_two, M.det_coe]
    have hn : ‖firstColumn M‖ ^ 2 = M 0 0 * M 0 0 + M 1 0 * M 1 0 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, firstColumn_re, firstColumn_im]
    have h1 : (direction (firstColumn M) (firstColumn_ne_zero M) : ℂ).re =
        M 0 0 / ‖firstColumn M‖ := by
      rw [coe_direction, Complex.div_ofReal_re, firstColumn_re]
    have h2 : (direction (firstColumn M) (firstColumn_ne_zero M) : ℂ).im =
        M 1 0 / ‖firstColumn M‖ := by
      rw [coe_direction, Complex.div_ofReal_im, firstColumn_im]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotationMulUpper, h1, h2, Real.exp_neg,
        Real.exp_log (norm_pos_iff.2 (firstColumn_ne_zero M)), Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · field_simp
    · field_simp
      linear_combination (-M 0 1) * hn + M 1 0 * hd
    · field_simp
    · field_simp
      linear_combination (-M 1 1) * hn - M 0 0 * hd
  right_inv := by
    rintro ⟨z, l, x⟩
    have he : (Real.exp l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos l).ne'
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    refine Prod.ext (Circle.ext ?_) (Prod.ext ?_ ?_)
    · rw [coe_direction, norm_firstColumn_rotationMulUpper, firstColumn_rotationMulUpper,
        mul_div_cancel_left₀ _ he]
    · change Real.log ‖firstColumn (rotationMulUpper z l x)‖ = l
      rw [norm_firstColumn_rotationMulUpper, Real.log_exp]
    · change ((z : ℂ).re * Real.exp l * ((z : ℂ).re * x - (z : ℂ).im * Real.exp (-l)) +
        (z : ℂ).im * Real.exp l * ((z : ℂ).im * x + (z : ℂ).re * Real.exp (-l))) /
          ‖firstColumn (rotationMulUpper z l x)‖ = x
      rw [norm_firstColumn_rotationMulUpper, div_eq_iff (Real.exp_pos l).ne']
      linear_combination x * Real.exp l * h
  continuous_toFun := by
    have h1 : ∀ i j, Continuous fun M : SL(2, ℝ) => M i j := fun i j => by fun_prop
    have h2 : ∀ M, ‖firstColumn M‖ ≠ 0 := fun M => norm_ne_zero_iff.2 (firstColumn_ne_zero M)
    exact (continuous_direction continuous_firstColumn firstColumn_ne_zero).prodMk
      ((continuous_firstColumn.norm.log h2).prodMk
        ((((h1 0 0).mul (h1 0 1)).add ((h1 1 0).mul (h1 1 1))).div continuous_firstColumn.norm h2))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop

lemma homeomorphCircleProd_symm_apply (p : Circle × ℝ × ℝ) :
    homeomorphCircleProd.symm p = rotationMulUpper p.1 p.2.1 p.2.2 := rfl

/-- The inclusion `𝕊¹ → SL(2, ℝ)`: `z` acts on `ℂ` by multiplication by `z`. -/
def rotation : Circle →* SL(2, ℝ) where
  toFun z := rotationMulUpper z 0 0
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationMulUpper]
  map_mul' z w := by
    apply Subtype.ext
    change (rotationMulUpper (z * w) 0 0).val =
      (rotationMulUpper z 0 0).val * (rotationMulUpper w 0 0).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationMulUpper, Matrix.mul_apply] <;> ring

lemma matrixAction_rotation (z : Circle) (w : ℂ) : matrixAction (rotation z) w = z * w := by
  change matrixAction (rotationMulUpper z 0 0).val w = z * w
  apply Complex.ext <;> simp [matrixAction, rotationMulUpper] <;> ring

/-- Under `SL(2, ℝ) ≃ₜ 𝕊¹ × ℝ × ℝ`, the inclusion of the circle is `z ↦ (z, 0, 0)`. -/
lemma homeomorphCircleProd_rotation (z : Circle) : homeomorphCircleProd (rotation z) = (z, 0, 0) :=
  homeomorphCircleProd.apply_symm_apply (z, 0, 0)

lemma continuous_rotation : Continuous rotation :=
  homeomorphCircleProd.symm.continuous.comp
    (by fun_prop : Continuous fun z : Circle => (z, (0 : ℝ), (0 : ℝ)))

/-- The inclusion of the circle in `SL(2, ℝ)` is a homotopy equivalence. -/
def rotationHomotopyEquiv : ContinuousMap.HomotopyEquiv Circle SL(2, ℝ) where
  toFun := ⟨rotation, continuous_rotation⟩
  invFun := ⟨fun M => (homeomorphCircleProd M).1, by fun_prop⟩
  left_inv := by
    have h : (⟨fun M => (homeomorphCircleProd M).1, by fun_prop⟩ : C(SL(2, ℝ), Circle)).comp
        ⟨rotation, continuous_rotation⟩ = ContinuousMap.id Circle := by
      ext z
      exact congrArg (fun p : Circle × ℝ × ℝ => (p.1 : ℂ)) (homeomorphCircleProd_rotation z)
    rw [h]
  right_inv := ⟨{
    toFun := fun p => rotationMulUpper (homeomorphCircleProd p.2).1
      (p.1 * (homeomorphCircleProd p.2).2.1) (p.1 * (homeomorphCircleProd p.2).2.2)
    continuous_toFun := homeomorphCircleProd.symm.continuous.comp (by fun_prop :
      Continuous fun p : I × SL(2, ℝ) =>
        ((homeomorphCircleProd p.2).1, (p.1 : ℝ) * (homeomorphCircleProd p.2).2.1,
          (p.1 : ℝ) * (homeomorphCircleProd p.2).2.2))
    map_zero_left := fun M => by simp [rotation]
    map_one_left := fun M => by
      simp only [Set.Icc.coe_one, one_mul, ContinuousMap.id_apply]
      exact homeomorphCircleProd.symm_apply_apply M }⟩

lemma rotationHomotopyEquiv_apply (z : Circle) : rotationHomotopyEquiv z = rotation z := rfl

end LeanPool.UniversalCoverSL2R
