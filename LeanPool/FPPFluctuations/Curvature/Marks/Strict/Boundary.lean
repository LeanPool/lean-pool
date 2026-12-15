/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
import Mathlib.Tactic.Linarith

/-! The two uniform sides of a cutoff, including the clipped and infinite cases. -/

public section

namespace FPPCurvature

private theorem strict_truncCut_lower {n : ℕ} {z : EReal} {a s : ℝ}
    (ha : -(n : ℝ) ^ 3 ≤ a) (hz : (a : EReal) ≤ z) (hs : s ≤ a) :
    (s : EReal) ≤ truncCut n z + ((1 / 2 : ℝ) : EReal) := by
  unfold truncCut
  split
  · rw [EReal.top_add_coe]
    exact le_top
  split
  · rename_i h
    exact (h.not_ge ((EReal.coe_le_coe_iff.mpr ha).trans hz)).elim
  · exact (EReal.coe_le_coe_iff.mpr hs).trans
      (hz.trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by norm_num))))

private theorem strict_truncCut_upper {n : ℕ} {z : EReal} {a s : ℝ}
    (ha : a ≤ (n : ℝ) ^ 3) (hz : z + ((1 / 2 : ℝ) : EReal) < (a : EReal)) (hs : a ≤ s) :
    truncCut n z + ((1 / 2 : ℝ) : EReal) < (s : EReal) := by
  unfold truncCut
  split
  · rename_i h
    have hle : z ≤ z + ((1 / 2 : ℝ) : EReal) :=
      le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by norm_num))
    exact (h.not_ge ((hle.trans hz.le).trans (EReal.coe_le_coe_iff.mpr ha))).elim
  split
  · rw [EReal.bot_add]
    exact EReal.bot_lt_coe s
  · exact hz.trans_le (EReal.coe_le_coe_iff.mpr hs)

/-- For an entrance carrying label one, either the whole motion interval lies below the
modification line or the finite cutoff is within one motion radius. -/
theorem strict_lower_side_or_near {n : ℕ} {z : EReal} {y : ℤ} {R : ℝ}
    (hR : 0 ≤ R) (hy : -(n : ℝ) ^ 3 ≤ y) (hlabel : ((y : ℝ) : EReal) ≤ z)
    (hz : z = ⊤ ∨ z = ⊥ ∨ ∃ j : ℤ, z = ((j : ℝ) : EReal)) :
    (∀ s : ℝ, s ≤ y + R → (s : EReal) ≤ truncCut n z + ((1 / 2 : ℝ) : EReal)) ∨
      ∃ j : ℤ, z = ((j : ℝ) : EReal) ∧ |(y : ℝ) - j| ≤ R := by
  by_cases h : (((y : ℝ) + R : ℝ) : EReal) ≤ z
  · exact Or.inl (fun _ hs => strict_truncCut_lower (by linarith only [hy, hR]) h hs)
  refine Or.inr ?_
  rcases hz with rfl | rfl | ⟨j, rfl⟩
  · exact (h le_top).elim
  · exact (EReal.coe_ne_bot _ (le_bot_iff.mp hlabel)).elim
  · have hl := EReal.coe_le_coe_iff.mp hlabel
    have hh := EReal.coe_lt_coe_iff.mp (lt_of_not_ge h)
    exact ⟨j, rfl, abs_le.mpr ⟨by linarith only [hh], by linarith only [hl, hR]⟩⟩

/-- For an entrance carrying label zero, either the whole motion interval lies above the
modification line or the finite cutoff is within one motion radius plus the half-edge offset. -/
theorem strict_upper_side_or_near {n : ℕ} {z : EReal} {y : ℤ} {R : ℝ}
    (hR : 0 ≤ R) (hy : (y : ℝ) ≤ (n : ℝ) ^ 3) (hlabel : z < ((y : ℝ) : EReal))
    (hz : z = ⊤ ∨ z = ⊥ ∨ ∃ j : ℤ, z = ((j : ℝ) : EReal)) :
    (∀ s : ℝ, (y : ℝ) - R ≤ s → truncCut n z + ((1 / 2 : ℝ) : EReal) < (s : EReal)) ∨
      ∃ j : ℤ, z = ((j : ℝ) : EReal) ∧ |(y : ℝ) - j| ≤ R + 1 / 2 := by
  by_cases h : z + ((1 / 2 : ℝ) : EReal) < ((((y : ℝ) - R) : ℝ) : EReal)
  · exact Or.inl (fun _ hs => strict_truncCut_upper (by linarith only [hy, hR]) h hs)
  refine Or.inr ?_
  rcases hz with rfl | rfl | ⟨j, rfl⟩
  · exact (not_top_lt hlabel).elim
  · exact (h (by rw [EReal.bot_add]; exact EReal.bot_lt_coe _)).elim
  · have hl := EReal.coe_lt_coe_iff.mp hlabel
    rw [← EReal.coe_add] at h
    have hh := EReal.coe_le_coe_iff.mp (le_of_not_gt h)
    exact ⟨j, rfl, abs_le.mpr ⟨by linarith only [hl, hR], by linarith only [hh]⟩⟩

end FPPCurvature
