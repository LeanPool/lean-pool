/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneCorrectionShape
public import LeanPool.BurnsideX.ART.Word.TwoRunFragments

/-! # Crop the actual selected rank-one corrections -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Any factor of one of the three SAME selected correcting sides has
at most two constant runs. Incoming sides require just one of these runs. -/
theorem RankOneCorrectionShapeHypotheses.fragment_two_runs {m : ℕ}
    {d₁ d₂ d₃ : FreeGroup (Fin m)} (h : RankOneCorrectionShapeHypotheses m d₁ d₂ d₃)
    {F : List (Fin m × Bool)}
    (hF : F <:+: d₁.toWord ∨ F <:+: d₂.toWord ∨ F <:+: d₃.toWord) :
    ∃ c d : Fin m × Bool, ∃ K L : ℕ,
      F = List.replicate K c ++ List.replicate L d := by
  rcases hF with hF | hF | hF
  · obtain ⟨c, K, hword⟩ := h.left
    rw [hword] at hF
    exact ⟨c, c, F.length, 0, by
      simpa only [List.replicate_zero, List.append_nil] using
        eq_replicate_of_infix_constant_run hF⟩
  · obtain ⟨c, K, hword⟩ := h.right
    rw [hword] at hF
    exact ⟨c, c, F.length, 0, by
      simpa only [List.replicate_zero, List.append_nil] using
        eq_replicate_of_infix_constant_run hF⟩
  · obtain ⟨c, d, K, L, hword⟩ := h.output
    rw [hword] at hF
    obtain ⟨I, J, hF⟩ := exists_two_runs_of_infix_two_runs F c d K L hF
    exact ⟨c, d, I, J, hF⟩

end BurnsideX.Proof
