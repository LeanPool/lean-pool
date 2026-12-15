/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Price.Soft

/-! # Scaling widths and logarithmic prices -/

public section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory

open scoped Classical in
lemma width_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    width (s.image (a • ·)) = a * width s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width]
  rw [width, width, dite_eq_left hs, dite_eq_left (hs.image _), mul_left_comm a,
    ← integral_const_mul a]
  simp only [Finset.sup'_image, Finset.mul₀_sup' ha, Function.comp_def, real_inner_smul_right]

end OAI.NumberTheory.Transcendence.Tensor.Flat

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Homogeneity of the soft maximum under positive scaling. -/
lemma scaleBot_soft {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a)
    (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a * w) (fun i => scaleBot a (c i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    exact Finset.apply_sup_eq_sup_comp _ (scaleBot_mono ha.le).map_sup (scaleBot_bot a)
  rw [soft, soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleBot_scaleBot]
  simp only [scaleBot_scaleBot, mul_inv_rev, inv_mul_cancel_right₀ ha.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis
