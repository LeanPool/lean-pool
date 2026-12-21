/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Complement2
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Jacobi

/-!
# Complementary Jacobi identity

Replacing the selected columns by coordinate vectors gives a determinant on
the complement. Left multiplication by the inverse turns the other columns
into coordinate vectors and leaves a principal minor of the inverse.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The determinant times a principal minor of the inverse is the
complementary principal minor of the original matrix. -/
theorem det_mul_inv_optional_minor {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (H : Matrix (β ⊕ γ) (β ⊕ γ) ℝ)
    (A : Finset γ) (hH : H.det ≠ 0) :
    H.det * ((H⁻¹).submatrix (fun a : A => Sum.inr a.val) (fun a : A => Sum.inr a.val)).det =
      forcedMinor H (Finset.univ \ A) := by
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr hH
  have hmix : H⁻¹ * optionalColumnMix H 1 A = optionalColumnMix 1 H⁻¹ A := by
    rw [mul_optionalColumnMix, H.nonsing_inv_mul hu, Matrix.mul_one]
  rw [← det_optionalColumnMix_left_one H⁻¹ A, ← hmix, Matrix.det_mul,
    ← mul_assoc, mul_comm H.det, H.det_nonsing_inv_mul_det hu, one_mul,
    det_optionalColumnMix_one]

end KPZDirectedLandscape.TASEP
