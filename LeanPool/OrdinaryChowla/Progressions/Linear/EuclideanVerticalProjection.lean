/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Geometry.ProductEuclideanCoordinates

/-! # Euclidean Vertical Projection -/

@[expose] public section
namespace OAI

section

namespace Erdos3

/-- Project onto the Euclidean factor indexed by the right summand `κ`. -/
noncomputable def euclideanVerticalProjection {σ κ : Type*} :
    EuclideanSpace ℝ (σ ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ κ :=
  (EuclideanSpace.equiv κ ℝ).symm.toLinearMap.comp
    ((LinearMap.snd ℝ (σ → ℝ) (κ → ℝ)).comp productEuclideanEquiv.symm.toLinearMap)

@[simp] theorem euclideanVerticalProjection_apply {σ κ : Type*}
    (x : EuclideanSpace ℝ (σ ⊕ κ)) (j : κ) :
    euclideanVerticalProjection x j = x (Sum.inr j) := rfl

theorem euclideanVerticalProjection_norm_le {σ κ : Type*} [Fintype σ] [Fintype κ]
    (x : EuclideanSpace ℝ (σ ⊕ κ)) : ‖euclideanVerticalProjection x‖ ≤ ‖x‖ := by
  have hs : ‖euclideanVerticalProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp only [euclideanVerticalProjection_apply]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => sq_nonneg ‖x (Sum.inl i)‖))
  nlinarith [norm_nonneg (euclideanVerticalProjection x), norm_nonneg x]

end Erdos3

end

end OAI
