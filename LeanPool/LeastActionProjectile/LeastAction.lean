/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LeastActionProjectile.Extremals

/-!
# The least action is attained

The least action between two points is that of the broken line if `gg ≥ fh`, and the lesser of that
and the action of the lower parabola if `gg < fh`.
-/

@[expose] public section

open Real Set

namespace LeastActionProjectile

/-- **The least action of all** is attained: by the broken line, or by the lower parabola. -/
theorem exists_least_action {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) :
    ∃ γ : Curve f h g, (∀ δ : Curve f h g, γ.action ≤ δ.action) ∧
      γ.action = if g ^ 2 < f * h then min (lowerAction f (2 * g) h) (brokenAction f h)
        else brokenAction f h := by
  split_ifs with hgg
  · have hr := sq_sqrt (sub_nonneg.2 hgg.le)
    have hp := parabola_action hg hr (add_sub_two_mul_pos hf hh hg hr)
    rw [arcAction_eq_lowerAction hf hh (sqrt_nonneg _) hr] at hp
    rcases le_total (lowerAction f (2 * g) h) (brokenAction f h) with hl | hl
    · refine ⟨parabola hg hr (add_sub_two_mul_pos hf hh hg hr), fun δ ↦ ?_,
        by rw [hp, min_eq_left hl]⟩
      rw [hp]
      exact (min_eq_left hl).symm.le.trans (δ.min_le_action hf)
    · refine ⟨brokenLine g hf hh, fun δ ↦ ?_, by rw [brokenLine_action, min_eq_right hl]⟩
      rw [brokenLine_action]
      exact (min_eq_right hl).symm.le.trans (δ.min_le_action hf)
  · refine ⟨brokenLine g hf hh, fun δ ↦ ?_, brokenLine_action hf hh⟩
    rw [brokenLine_action]
    exact δ.brokenAction_le_action hf (not_lt.1 hgg)

end LeastActionProjectile
