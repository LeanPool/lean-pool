/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Schur.Determinant2
import LeanPool.KPZDirectedLandscape.TASEP.Schur.Inverse
import Mathlib.Probability.ConditionalProbability

/-! The signed Schur inverse of Borodin–Rains, Lemma 1.5, used in BFPS (3.34)–(3.35). -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- The inverse of a block matrix in terms of its signed Schur complement. -/
theorem schur_block_inverse {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix β β ℝ) (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (D : Matrix γ γ ℝ)
    (hD : D.det ≠ 0) (hM : ((B * D⁻¹) * C - A).det ≠ 0) :
    let M := (B * D⁻¹) * C - A
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks (-M⁻¹) (M⁻¹ * B * D⁻¹) (D⁻¹ * C * M⁻¹)
        (D⁻¹ - D⁻¹ * C * M⁻¹ * B * D⁻¹) := by
  dsimp only
  let M := (B * D⁻¹) * C - A
  change (Matrix.fromBlocks A B C D)⁻¹ =
    Matrix.fromBlocks (-M⁻¹) (M⁻¹ * B * D⁻¹) (D⁻¹ * C * M⁻¹)
      (D⁻¹ - D⁻¹ * C * M⁻¹ * B * D⁻¹)
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD)
  have hFull := det_schur_fromBlocks_ne_zero A B C D hD hM
  apply left_inv_eq_right_inv
    (Matrix.nonsing_inv_mul (Matrix.fromBlocks A B C D) (isUnit_iff_ne_zero.mpr hFull))
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  obtain ⟨h₁₁, h₁₂⟩ := schur_mul_inverse_candidate_upper A B C D hM
  refine ⟨h₁₁, h₁₂, ?_, ?_⟩
  · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hDD, Matrix.one_mul, neg_add_cancel]
  · simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hDD, Matrix.one_mul, add_sub_cancel]

end KPZDirectedLandscape.TASEP
