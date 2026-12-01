/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality

/-! # Periodic enlargement preserves the old endpoint obstructions -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If an enlarged fractional word retains the old occurrence as both
prefix and suffix, its unchanged outside neighbours still prohibit every
extension. This is useful when adding full periods to a canonical word. -/
theorem IsMaximalRankOccurrence.of_prefix_and_suffix_enlargement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R v : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R) (hword : B.toWord = L ++ v ++ R)
    (hprefix : u <+: v) (hsuffix : u <:+ v)
    (hperiod : ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      a ^ n ∈ relators n r ∧ v <+: (List.replicate K a.toWord).flatten) :
    IsMaximalRankOccurrence n r B L v R := by
  apply isMaximalRankOccurrence_of_no_one_letter_extension m n hm hn hbound r hr hprev
    B L v R hword hperiod
  · intro c L₀ hL b J hb hwhole
    obtain ⟨w, hw⟩ := hprefix
    have hsub : c :: u <+: c :: v := ⟨w, by
      simpa only [List.cons_append] using congrArg (c :: ·) hw⟩
    exact hmax.not_extend_left b J hb c (hsub.trans hwhole) L₀ hL
  · intro c R₀ hR b J hb hwhole
    obtain ⟨w, hw⟩ := hsuffix
    have hsub : u ++ [c] <:+: v ++ [c] := ⟨w, [], by
      simpa only [List.append_nil, List.append_assoc] using congrArg (· ++ [c]) hw⟩
    obtain ⟨d, I, hd, _, hlast⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev
      b hb (u ++ [c]) J (hsub.trans hwhole.isInfix)
    exact hmax.not_extend_right d I hd c hlast R₀ hR

end BurnsideX.Proof
