/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The block determinant in the sign convention of Borodin–Rains, Lemma 1.5. -/

public section

namespace KPZDirectedLandscape.TASEP

/-- With the signed complement `M = B * D⁻¹ * C - A`, the determinant factors
as the determinant of `D` times that of `-M`. -/
theorem det_schur_fromBlocks_eq_det_mul_det_neg {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix β β ℝ) (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (D : Matrix γ γ ℝ)
    (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = D.det * (-(B * D⁻¹ * C - A)).det := by
  let : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, neg_sub]

end KPZDirectedLandscape.TASEP
