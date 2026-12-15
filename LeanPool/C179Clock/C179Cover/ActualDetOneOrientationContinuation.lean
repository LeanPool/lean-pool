/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualDetOneNonzeroPivotContinuation
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Det One Orientation Continuation. -/

@[expose] public section
namespace C179Cover

open Filter Set Matrix Polynomial UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups Polynomial UpperHalfPlane
noncomputable section

/-- The two-by-two matrix obtained by left multiplication by a real upper shear. -/
def c179NativeLeftUpperShearMatrix (A : A62U5.Deck.RGL) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![A 0 0 + z * A 1 0, A 0 1 + z * A 1 1; A 1 0, A 1 1]

theorem c179_native_left_upper_shear_det (A : A62U5.Deck.RGL) (z : ℝ) :
    (c179NativeLeftUpperShearMatrix A z).det = A.det.val := by
  rw [c179NativeLeftUpperShearMatrix, Matrix.det_fin_two_of,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  ring

/-- The left upper shear of a native invertible matrix, bundled with its preserved
determinant. -/
def c179NativeLeftUpperShearGL (A : A62U5.Deck.RGL) (z : ℝ) : A62U5.Deck.RGL :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (c179NativeLeftUpperShearMatrix A z)
    (by rw [c179_native_left_upper_shear_det]; exact A.det.ne_zero)

theorem c179_native_left_upper_shear_GL_det (A : A62U5.Deck.RGL) (z : ℝ) :
    (c179NativeLeftUpperShearGL A z).det.val = A.det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  exact c179_native_left_upper_shear_det A z

theorem c179_native_left_upper_shear_at_zero (A : A62U5.Deck.RGL) :
    c179NativeLeftUpperShearGL A 0 = A := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change c179NativeLeftUpperShearMatrix A 0 i j = A i j
  fin_cases i <;> fin_cases j <;> norm_num [c179NativeLeftUpperShearMatrix]

private theorem c179_native_shear_of_zero_pivot_has_nonzero_pivot
    (A : A62U5.Deck.RGL) (hDet : A.det.val = 1) (ha : A 0 0 = 0) (z : ℝ) (hz : z ≠ 0) :
    c179NativeLeftUpperShearGL A z 0 0 ≠ 0 := by
  have hc : A 1 0 ≠ 0 := by
    intro hh
    have hd := hDet
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, ha, hh, zero_mul,
      mul_zero, sub_zero] at hd
    exact zero_ne_one hd
  change A 0 0 + z * A 1 0 ≠ 0
  rw [ha, zero_add]
  exact mul_ne_zero hz hc

/-- The doubled Lorentz matrix of the upper-shear family as a polynomial in its shear
parameter. -/
def c179NativeLeftUpperShearPolynomial (A : A62U5.Deck.RGL) : Matrix (Fin 3) (Fin 3) ℝ[X] :=
  c179DoubledLorentz (Polynomial.C (A 0 0) + Polynomial.X * Polynomial.C (A 1 0))
    (Polynomial.C (A 0 1) + Polynomial.X * Polynomial.C (A 1 1))
    (Polynomial.C (A 1 0)) (Polynomial.C (A 1 1))

theorem c179_native_shear_polynomial_eval (A : A62U5.Deck.RGL) (hA : A.det.val = 1) (z : ℝ) :
    (c179NativeLeftUpperShearPolynomial A).map (Polynomial.eval z) =
      (2 : ℝ) • actualDeckMatrix (ProjGenLinGroup.mk (c179NativeLeftUpperShearGL A z)) := by
  let B := c179NativeLeftUpperShearGL A z
  have hB : |B.det.val| = 1 := by
    change |(c179NativeLeftUpperShearGL A z).det.val| = 1
    rw [c179_native_left_upper_shear_GL_det, hA, abs_one]
  change (c179NativeLeftUpperShearPolynomial A).map (Polynomial.evalRingHom z) =
    (2 : ℝ) • actualDeckMatrix (ProjGenLinGroup.mk B)
  rw [c179NativeLeftUpperShearPolynomial, c179_doubled_lorentz_map,
    actual_deck_eq_of_normalized _ hB]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C,
    Polynomial.eval_X]
  exact c179_doubled_lorentz_original B

theorem c179_original_matched_positive_orientation_all_det_one
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D)
    (t : Λ) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ)))
    (A : A62U5.Deck.RGL) (hDet : A.det.val = 1) (x y : CoverVector) :
    let M := actualDeckMatrix (ProjGenLinGroup.mk A)
    lorentzPair ((T M).mulVec x) ((T M).mulVec y) = lorentzPair x y := by
  by_cases ha : A 0 0 = 0
  · let N := c179NativeLeftUpperShearPolynomial A
    let s : ℝ[X] := Polynomial.C 2
    let P := c179ActualPolynomialDefect T N s x y
    let M (z : ℝ) := actualDeckMatrix (ProjGenLinGroup.mk (c179NativeLeftUpperShearGL A z))
    have hS (z : ℝ) : s.eval z = 2 := Polynomial.eval_C
    have hEval (z : ℝ) : N.map (Polynomial.eval z) = s.eval z • M z := by
      rw [hS]
      exact c179_native_shear_polynomial_eval A hDet z
    have hRoots : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot P
      have hI : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
      apply hI.mono
      intro z hz
      have hB : (c179NativeLeftUpperShearGL A z).det.val = 1 :=
        (c179_native_left_upper_shear_GL_det A z).trans hDet
      have hPivot := c179_native_shear_of_zero_pivot_has_nonzero_pivot A hDet ha z hz.1.ne'
      have hOrig := c179_original_matched_positive_orientation_nonzero_pivot Γ Λ
        u v u' v₀ hΛ h0 t T hMatch (c179NativeLeftUpperShearGL A z) hB hPivot x y
      change lorentzPair ((T (M z)).mulVec x) ((T (M z)).mulVec y) = lorentzPair x y at hOrig
      change (c179ActualPolynomialDefect T N s x y).eval z = 0
      rw [c179_actual_polynomial_defect_eval_scaled _ _ _ _ _ _ _ (hEval z), hOrig,
        sub_self, mul_zero]
    have hZero : P.eval 0 = 0 := by rw [hRoots, Polynomial.eval_zero]
    have hD := c179_actual_polynomial_defect_eval_scaled T N s x y 0 (M 0) (hEval 0)
    have h := hD.symm.trans hZero
    have hC : (s.eval 0) ^ 2 ≠ 0 := by rw [hS]; exact pow_ne_zero _ two_ne_zero
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hC)
    change lorentzPair ((T (actualDeckMatrix
      (ProjGenLinGroup.mk (c179NativeLeftUpperShearGL A 0)))).mulVec x)
      ((T (actualDeckMatrix (ProjGenLinGroup.mk (c179NativeLeftUpperShearGL A 0)))).mulVec y) =
      lorentzPair x y at he
    rw [c179_native_left_upper_shear_at_zero] at he
    exact he
  · exact c179_original_matched_positive_orientation_nonzero_pivot Γ Λ
      u v u' v₀ hΛ h0 t T hMatch A hDet ha x y

end
end C179Cover
