/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Conditional.Conditional2
import LeanPool.KPZDirectedLandscape.TASEP.Schur.Determinant2
import LeanPool.KPZDirectedLandscape.TASEP.Schur.Inverse2
import Mathlib.Probability.ConditionalProbability

/-! The optional block of the signed layered kernel and its correlation minors.
The block formula is BFPS (3.33)–(3.35). -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- The correlation kernel on the optional sites of a signed layered ensemble. -/
@[expose] noncomputable def signedLayerKernel {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (D : Matrix γ γ ℝ)
    (_hD : D.det ≠ 0) (_hM : ((B * D⁻¹) * C).det ≠ 0) : Matrix γ γ ℝ :=
  1 - D⁻¹ + D⁻¹ * C * ((B * D⁻¹) * C)⁻¹ * B * D⁻¹

open Classical in
/-- Adding the optional identity leaves the forced blocks and replaces `-W` by `1 - W`. -/
theorem signed_layer_add_optional_one {β γ : Type*} [DecidableEq γ]
    (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (W : Matrix γ γ ℝ) :
    Matrix.fromBlocks 0 0 0 (1 : Matrix γ γ ℝ) + Matrix.fromBlocks 0 B C (-W) =
      Matrix.fromBlocks 0 B C (1 - W) := by
  rw [Matrix.fromBlocks_add]
  simp only [zero_add, sub_eq_add_neg]

open Classical in
/-- The normalizing block determinant is nonzero under the two Schur hypotheses. -/
theorem signed_layer_det_ne_zero {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (D : Matrix γ γ ℝ)
    (hD : D.det ≠ 0) (hM : ((B * D⁻¹) * C).det ≠ 0) :
    (Matrix.fromBlocks 0 B C D).det ≠ 0 :=
  det_schur_fromBlocks_ne_zero 0 B C D hD (by simpa only [sub_zero] using hM)

open Classical in
/-- Restricting the full inverse to optional sites gives the complement of the layer kernel. -/
theorem signed_layer_optional_inverse {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (D : Matrix γ γ ℝ)
    (hD : D.det ≠ 0) (hM : ((B * D⁻¹) * C).det ≠ 0) :
    ((Matrix.fromBlocks 0 B C D)⁻¹).submatrix Sum.inr Sum.inr =
      1 - signedLayerKernel B C D hD hM := by
  have hInv := schur_block_inverse 0 B C D hD (by simpa only [sub_zero] using hM)
  dsimp only at hInv
  rw [sub_zero] at hInv
  rw [hInv]
  change D⁻¹ - D⁻¹ * C * ((B * D⁻¹) * C)⁻¹ * B * D⁻¹ =
    1 - signedLayerKernel B C D hD hM
  rw [signedLayerKernel, sub_add_eq_sub_sub, sub_sub_cancel]

open Classical in
/-- The unnormalized sum of signed weights of configurations containing `A`. -/
theorem signed_layer_correlations {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (W : Matrix γ γ ℝ)
    (hD : (1 - W).det ≠ 0) (hM : ((B * (1 - W)⁻¹) * C).det ≠ 0) (A : Finset γ) :
    let L := Matrix.fromBlocks 0 B C (-W)
    let K := signedLayerKernel B C (1 - W) hD hM
    (∑ S ∈ Finset.univ.powerset with A ⊆ S, forcedMinor L S) =
      (Matrix.fromBlocks 0 B C (1 - W)).det *
        (K.submatrix (fun a : A => a.val) (fun a : A => a.val)).det := by
  dsimp only
  have hFull := signed_layer_det_ne_zero B C (1 - W) hD hM
  have hCorr := conditional_lensemble (Matrix.fromBlocks 0 B C (-W)) A
    (by simpa only [signed_layer_add_optional_one] using hFull)
  rw [signed_layer_add_optional_one] at hCorr
  rw [hCorr]
  have hOpt := signed_layer_optional_inverse B C (1 - W) hD hM
  have hBlock :
      (1 - (Matrix.fromBlocks 0 B C (1 - W))⁻¹).submatrix Sum.inr Sum.inr =
        signedLayerKernel B C (1 - W) hD hM := by
    change (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℝ).submatrix Sum.inr Sum.inr -
      ((Matrix.fromBlocks 0 B C (1 - W))⁻¹).submatrix Sum.inr Sum.inr = _
    rw [Matrix.submatrix_one _ Sum.inr_injective, hOpt, sub_sub_cancel]
  rw [← hBlock, Matrix.submatrix_submatrix]
  rfl

end KPZDirectedLandscape.TASEP
