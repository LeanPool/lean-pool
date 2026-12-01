/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrame
public import LeanPool.BurnsideX.ART.Word.ReflectedCuts

/-! # Reflection of the actual midpoint segments -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The midpoint frame is a literal rotation of the supplied relator word.
The shifted root and the relator power give the same rotation. -/
theorem RankWinnerProfileFrameHypotheses.literal_word {m n r : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    {a shifted : FreeGroup (Fin m)} {positive negative : List (Fin m × Bool)}
    {Iu Iv Fu Fv : ℕ} {u v c d : List (Fin m × Bool)}
    (h : RankWinnerProfileFrameHypotheses m n r a shifted positive negative Iu Iv Fu Fv u v c d)
    (ha : FreeGroup.IsCyclicallyReduced a.toWord) :
    (a ^ n).toWord.rotate ((Iu + Iv + 1) / 2) = u ++ d ++ FreeGroup.invRev v ++ c := by
  have hshiftCyc := (root_properties_of_pow_mem_relators n r hn hr shifted h.relator).2
  have hpower : (shifted ^ n).toWord = (a ^ n).toWord.rotate ((Iu + Iv + 1) / 2) := by
    rw [word_pow_of_cyclicallyReduced shifted hshiftCyc n, h.midpoint_period,
      word_pow_of_cyclicallyReduced a ha n, rotate_flatten_replicate]
  exact hpower.symm.trans h.frame

/-- Reflecting the physical endpoint cuts reflects both midpoint segments
and swaps the two short endpoint markers. The full literal segments follow
from their common cyclic word and their prescribed lengths. -/
theorem winner_profile_frame_segments_inv_of_reflected_sums {m n r : ℕ}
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
    (origin T cycles : ℕ)
    (hcircle : (b ^ n).toWord = FreeGroup.invRev ((a ^ n).toWord.rotate origin))
    (hcycle : T = (a ^ n).toWord.length * cycles + origin)
    (hstarts : Iu' + Iv' + Fu + Fv = 2 * T)
    (hends : Fu' + Fv' + Iu + Iv = 2 * T) :
    u' = FreeGroup.invRev u ∧ v' = FreeGroup.invRev v ∧
      c' = FreeGroup.invRev d ∧ d' = FreeGroup.invRev c := by
  let start := (Iu + Iv + 1) / 2
  let finish := (Fu + Fv) / 2
  let start' := (Iu' + Iv' + 1) / 2
  have hshiftPos : 0 < shifted.toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n r hn hr shifted h.relator).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz))
  have huPos : 0 < u.length := hshiftPos.trans_le h.one_period
  have hfinish : start + u.length = finish := by
    have hlen := h.middle_length
    dsimp only [start, finish]
    omega
  have hsum : finish + start' = T := by
    dsimp only [finish, start']
    omega
  have huLength : u'.length = (FreeGroup.invRev u).length := by
    have hlen := h.middle_length
    have hlen' := h'.middle_length
    rw [FreeGroup.invRev_length]
    omega
  have hdLength : d'.length = (FreeGroup.invRev c).length := by
    have hclen := h.start_cap
    have hdlen' := h'.end_cap
    rw [FreeGroup.invRev_length]
    omega
  have hvLength : (FreeGroup.invRev v').length = v.length := by
    have hv := h.equal_middle_lengths
    have hv' := h'.equal_middle_lengths
    simp only [FreeGroup.invRev_length] at huLength ⊢
    omega
  have hword := h.literal_word hn hr ha
  have hword' := h'.literal_word hn hr hb
  have hfinishWord : (a ^ n).toWord.rotate finish = d ++ FreeGroup.invRev v ++ c ++ u := by
    rw [← hfinish, ← List.rotate_rotate, hword]
    simpa only [List.append_assoc] using
      List.rotate_append_length_eq u (d ++ FreeGroup.invRev v ++ c)
  have hreflection : (b ^ n).toWord.rotate start' = FreeGroup.invRev ((a ^ n).toWord.rotate
      finish) := by
    rw [hcircle]
    exact invRev_rotate_of_reflected_cut_sum (a ^ n).toWord origin finish start' cycles
        (hsum.trans hcycle)
  have hpieces : u' ++ d' ++ FreeGroup.invRev v' ++ c' =
      FreeGroup.invRev u ++ FreeGroup.invRev c ++ v ++ FreeGroup.invRev d := by
    calc
      _ = (b ^ n).toWord.rotate start' := hword'.symm
      _ = FreeGroup.invRev ((a ^ n).toWord.rotate finish) := hreflection
      _ = _ := by rw [hfinishWord]; simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev,
          List.append_assoc]
  obtain ⟨hu, hd, hv, hc⟩ := four_append_eq_of_lengths
    u' d' (FreeGroup.invRev v') c' (FreeGroup.invRev u) (FreeGroup.invRev c) v (FreeGroup.invRev d)
    hpieces huLength hdLength hvLength
  refine ⟨hu, ?_, hc, hd⟩
  simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hv

end BurnsideX.Proof
