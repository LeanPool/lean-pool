/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrameTransport

/-! # Complementing the two actual midpoint profiles -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reversing the relator orientation and exchanging the two supplied
sides swaps the midpoint segments and reverses their endpoint letters.
The exact start-sum equation fixes the short cap at the cyclic cut. -/
theorem winner_profile_frame_segments_swap_of_complemented_start_sums {m n r : ℕ}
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
    (hcircle : (b ^ n).toWord = FreeGroup.invRev ((a ^ n).toWord.rotate origin))
    (hstarts : Iu' + Iv' + Iu + Iv = 2 * ((a ^ n).toWord.length * cycles + origin)) :
    u' = v ∧ v' = u ∧ c' = FreeGroup.invRev c ∧ d' = FreeGroup.invRev d := by
  have hcircleLength : (b ^ n).toWord.length = (a ^ n).toWord.length := by
    simpa only [FreeGroup.invRev_length, List.length_rotate] using congrArg List.length hcircle
  have hcLength : c'.length = (FreeGroup.invRev c).length := by
    have h₀ := h.start_cap
    have h₁ := h'.start_cap
    rw [FreeGroup.invRev_length]
    omega
  have hdLength : d'.length = (FreeGroup.invRev d).length := by
    have h₀ := h.end_cap
    have h₁ := h'.end_cap
    have h₂ := h.endpoint_sum
    have h₃ := h'.endpoint_sum
    rw [FreeGroup.invRev_length]
    omega
  have hOld := h.literal_word hn hr ha
  have hNew := h'.literal_word hn hr hb
  have huLength : u'.length = v.length := by
    have h₀ := congrArg List.length hOld
    have h₁ := congrArg List.length hNew
    have h₂ := h.equal_middle_lengths
    have h₃ := h'.equal_middle_lengths
    simp only [List.length_rotate, List.length_append, FreeGroup.invRev_length]
      at h₀ h₁ hcLength hdLength
    omega
  have hvLength : (FreeGroup.invRev v').length = (FreeGroup.invRev u).length := by
    simp only [FreeGroup.invRev_length]
    have h₀ := h.equal_middle_lengths
    have h₁ := h'.equal_middle_lengths
    omega
  have hcut : (Iu + Iv) / 2 + (Iu' + Iv' + 1) / 2 =
      (a ^ n).toWord.length * cycles + origin := by omega
  have hcapCut : (Iu + Iv) / 2 + c.length = (Iu + Iv + 1) / 2 := by
    have h₀ := h.start_cap
    omega
  have hbefore : (a ^ n).toWord.rotate ((Iu + Iv) / 2) =
      c ++ u ++ d ++ FreeGroup.invRev v := by
    apply List.rotate_injective c.length
    dsimp only
    rw [List.rotate_rotate, hcapCut, hOld]
    simpa only [List.append_assoc] using
      (List.rotate_append_length_eq c (u ++ d ++ FreeGroup.invRev v)).symm
  have hword : (b ^ n).toWord.rotate ((Iu' + Iv' + 1) / 2) =
      v ++ FreeGroup.invRev d ++ FreeGroup.invRev u ++ FreeGroup.invRev c := by
    rw [hcircle, invRev_rotate_of_reflected_cut_sum (a ^ n).toWord origin
      ((Iu + Iv) / 2) ((Iu' + Iv' + 1) / 2) cycles hcut, hbefore]
    simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]
  obtain ⟨hu, hd, hv, hc⟩ := four_append_eq_of_lengths
    u' d' (FreeGroup.invRev v') c' v (FreeGroup.invRev d) (FreeGroup.invRev u) (FreeGroup.invRev c)
      (hNew.symm.trans hword) huLength hdLength hvLength
  exact ⟨hu, by simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hv, hc, hd⟩

end BurnsideX.Proof
