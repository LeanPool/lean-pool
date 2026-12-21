/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Layer.Kernel
import LeanPool.KPZDirectedLandscape.TASEP.Conditional.Void
import Mathlib.Probability.ConditionalProbability

/-! Void minors for finite signed layered ensembles. -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- The unnormalized sum of signed weights of configurations avoiding `A`. -/
theorem signed_layer_void {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (W : Matrix γ γ ℝ)
    (hD : (1 - W).det ≠ 0) (hM : ((B * (1 - W)⁻¹) * C).det ≠ 0) (A : Finset γ) :
    let L := Matrix.fromBlocks 0 B C (-W)
    let K := signedLayerKernel B C (1 - W) hD hM
    (∑ S ∈ Finset.univ.powerset with Disjoint S A, forcedMinor L S) =
      (Matrix.fromBlocks 0 B C (1 - W)).det *
        (1 - K.submatrix (fun a : A => a.val) (fun a : A => a.val)).det := by
  dsimp only
  have hFull := signed_layer_det_ne_zero B C (1 - W) hD hM
  have hVoid := conditional_lensemble_void (Matrix.fromBlocks 0 B C (-W)) A
    (by simpa only [signed_layer_add_optional_one] using hFull)
  rw [signed_layer_add_optional_one] at hVoid
  rw [hVoid]
  congr 1
  let e : A → γ := Subtype.val
  have hOpt := congrArg (fun M : Matrix γ γ ℝ => M.submatrix e e)
    (signed_layer_optional_inverse B C (1 - W) hD hM)
  change (((Matrix.fromBlocks 0 B C (1 - W))⁻¹).submatrix
      (fun a : A => Sum.inr a.val) (fun a : A => Sum.inr a.val)) =
    (1 - signedLayerKernel B C (1 - W) hD hM).submatrix e e at hOpt
  rw [hOpt]
  change ((1 : Matrix γ γ ℝ).submatrix e e -
    (signedLayerKernel B C (1 - W) hD hM).submatrix e e).det = _
  rw [Matrix.submatrix_one e Subtype.val_injective]

end KPZDirectedLandscape.TASEP
