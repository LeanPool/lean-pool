/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The upper blocks in the verification of the signed Schur right inverse. -/

public section

namespace KPZDirectedLandscape.TASEP

/-- The upper row of the product with the signed Schur inverse candidate is `(1, 0)`. -/
theorem schur_mul_inverse_candidate_upper {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix β β ℝ) (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (D : Matrix γ γ ℝ)
    (hM : ((B * D⁻¹) * C - A).det ≠ 0) :
    let M := (B * D⁻¹) * C - A
    A * (-M⁻¹) + B * (D⁻¹ * C * M⁻¹) = 1 ∧
      A * (M⁻¹ * B * D⁻¹) + B * (D⁻¹ - D⁻¹ * C * M⁻¹ * B * D⁻¹) = 0 := by
  let M := (B * D⁻¹) * C - A
  change A * (-M⁻¹) + B * (D⁻¹ * C * M⁻¹) = 1 ∧
    A * (M⁻¹ * B * D⁻¹) + B * (D⁻¹ - D⁻¹ * C * M⁻¹ * B * D⁻¹) = 0
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  constructor
  · calc
      A * (-M⁻¹) + B * (D⁻¹ * C * M⁻¹) = (B * D⁻¹ * C) * M⁻¹ - A * M⁻¹ := by
        simp only [Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_neg_add]
      _ = M * M⁻¹ := by rw [← Matrix.sub_mul]
      _ = 1 := hMM
  · calc
      A * (M⁻¹ * B * D⁻¹) + B * (D⁻¹ - D⁻¹ * C * M⁻¹ * B * D⁻¹) =
          B * D⁻¹ - (B * D⁻¹ * C - A) * M⁻¹ * B * D⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
        abel
      _ = B * D⁻¹ - M * M⁻¹ * B * D⁻¹ := rfl
      _ = 0 := by rw [hMM, Matrix.one_mul, sub_self]

end KPZDirectedLandscape.TASEP
