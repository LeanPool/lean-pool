/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.Records
import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic.Module

/-! # Occurrence rebasing and first-cut normalization

The hypotheses are the two identities in `AdmissibleRoad.covariance`.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.P1

theorem cutParameter_rebase (R S : ParametrizedWalk) (k : ℤ) (c : ℝ)
    (h : ∀ u : ℝ, R.val.2 (u + k) = S.val.2 u + c) (a : ℝ) :
    cutParameter R (a + c) = cutParameter S a + k := by
  have h₁ : cutParameter R (a + c) ≤ cutParameter S a + k := by
    apply (cutParameter_le_iff R _ _).mpr
    rw [h, clock_cutParameter]
  have h₂ : cutParameter S a ≤ cutParameter R (a + c) - k := by
    apply (cutParameter_le_iff S _ _).mpr
    have he := h (cutParameter R (a + c) - k)
    rw [sub_add_cancel, clock_cutParameter] at he
    linarith only [he]
  exact le_antisymm h₁ (by linarith only [h₂])

theorem lastParameter_rebase (R S : ParametrizedWalk) (k : ℤ) (c : ℝ)
    (h : ∀ u : ℝ, R.val.2 (u + k) = S.val.2 u + c) (a : ℝ) :
    lastParameter R (a + c) = lastParameter S a + k := by
  have h₁ : lastParameter S a + k ≤ lastParameter R (a + c) := by
    apply (le_lastParameter_iff R _ _).mpr
    rw [h, clock_lastParameter]
  have h₂ : lastParameter R (a + c) - k ≤ lastParameter S a := by
    apply (le_lastParameter_iff S _ _).mpr
    have he := h (lastParameter R (a + c) - k)
    rw [sub_add_cancel, clock_lastParameter] at he
    linarith only [he]
  exact le_antisymm (by linarith only [h₂]) h₁

theorem walkPoint_rebase (R S : ParametrizedWalk) (k : ℤ) (z : ℤ × ℤ)
    (h : ∀ j : ℤ, R.val.1 (j + k) = S.val.1 j + z) (u : ℝ) :
    walkPoint R (u + k) = walkPoint S u + toPlane z := by
  have heq (T : ParametrizedWalk) (v : ℝ) : walkPoint T v =
      (1 - (v - (⌊v⌋ : ℤ))) • toPlane (T.val.1 ⌊v⌋) +
        (v - (⌊v⌋ : ℤ)) • toPlane (T.val.1 (⌊v⌋ + 1)) := rfl
  rw [heq, heq, Int.floor_add_intCast, h]
  rw [show ⌊u⌋ + k + 1 = (⌊u⌋ + 1) + k by omega, h]
  rw [R418.toPlane_add, R418.toPlane_add]
  simp only [Int.cast_add]
  module

end AhlbergHoffman.Strict.R415.P1
