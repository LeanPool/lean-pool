/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrameReflection

/-! # Literal midpoint segments from matching physical cut sums -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Matching oriented circles and the exact translated start sums give
the same midpoint segments. Whole-cycle lifts move BOTH starting cuts. -/
theorem winner_profile_frame_segments_eq_of_translated_start_sums {m n r : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    (a shifted b shifted' : FreeGroup (Fin m))
    (positive negative positive' negative' : List (Fin m × Bool))
    (Iu Iv Fu Fv Iu' Iv' Fu' Fv' : ℕ)
    (u v c d u' v' c' d' : List (Fin m × Bool))
    (h : RankWinnerProfileFrameHypotheses m n r a shifted positive negative Iu Iv Fu Fv u v c d)
    (h' : RankWinnerProfileFrameHypotheses m n r b shifted' positive' negative' Iu' Iv' Fu' Fv' u'
        v' c' d')
    (ha : FreeGroup.IsCyclicallyReduced a.toWord)
    (hb : FreeGroup.IsCyclicallyReduced b.toWord)
    (origin cycles : ℕ)
    (hcircle : (b ^ n).toWord = (a ^ n).toWord.rotate origin)
    (hstarts : Iu' + Iv' + 2 * origin = Iu + Iv + 2 * ((a ^ n).toWord.length * cycles)) :
    u' = u ∧ v' = v ∧ c' = c ∧ d' = d := by
  have hcircleLength : (b ^ n).toWord.length = (a ^ n).toWord.length := by
    simpa only [List.length_rotate] using congrArg List.length hcircle
  have hcut : origin + (Iu' + Iv' + 1) / 2 =
      (Iu + Iv + 1) / 2 + (a ^ n).toWord.length * cycles := by omega
  have hword : (b ^ n).toWord.rotate ((Iu' + Iv' + 1) / 2) =
      (a ^ n).toWord.rotate ((Iu + Iv + 1) / 2) := by
    rw [hcircle, List.rotate_rotate, hcut,
      Nat.add_comm ((Iu + Iv + 1) / 2), ← List.rotate_rotate, List.rotate_length_mul]
  have hcLength : c'.length = c.length := by
    have h₀ := h.start_cap
    have h₁ := h'.start_cap
    omega
  have hdLength : d'.length = d.length := by
    have h₀ := h.end_cap
    have h₁ := h'.end_cap
    have h₂ := h.endpoint_sum
    have h₃ := h'.endpoint_sum
    omega
  have hOld := h.literal_word hn hr ha
  have hNew := h'.literal_word hn hr hb
  have huLength : u'.length = u.length := by
    have h₀ := congrArg List.length hOld
    have h₁ := congrArg List.length hNew
    have h₂ := h.equal_middle_lengths
    have h₃ := h'.equal_middle_lengths
    simp only [List.length_rotate, List.length_append, FreeGroup.invRev_length] at h₀ h₁
    omega
  have hvLength : (FreeGroup.invRev v').length = (FreeGroup.invRev v).length := by
    simp only [FreeGroup.invRev_length]
    have h₀ := h.equal_middle_lengths
    have h₁ := h'.equal_middle_lengths
    omega
  obtain ⟨hu, hd, hv, hc⟩ := four_append_eq_of_lengths
    u' d' (FreeGroup.invRev v') c' u d (FreeGroup.invRev v) c
      (hNew.symm.trans (hword.trans hOld)) huLength hdLength hvLength
  exact ⟨hu, by simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hv, hc, hd⟩

end BurnsideX.Proof
