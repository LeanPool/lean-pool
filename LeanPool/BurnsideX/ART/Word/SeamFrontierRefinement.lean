/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Inverse

/-! # Refining both retained ends of one literal product seam -/

@[expose] public section

namespace ART

/-- Shortening the retained prefix and suffix of a reduced seam only moves
the intervening literal letters into the two input remainders. The SAME
cancellation word and original reduced product are retained. -/
theorem exists_product_seam_remainders_of_refined_frontiers {m : ℕ}
    (A B X P S U V P' S' : FreeGroup (Fin m))
    (hleft : A.toWord = P.toWord ++ U.toWord ++ X.toWord)
    (hright : B.toWord = X⁻¹.toWord ++ V.toWord ++ S.toWord)
    (hred : FreeGroup.IsReduced (P.toWord ++ U.toWord ++ V.toWord ++ S.toWord))
    (hprefix : P'.toWord <+: P.toWord) (hsuffix : S'.toWord <:+ S.toWord) :
    ∃ U' V' : FreeGroup (Fin m),
      A.toWord = P'.toWord ++ U'.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ V'.toWord ++ S'.toWord ∧
      FreeGroup.IsReduced (P'.toWord ++ U'.toWord ++ V'.toWord ++ S'.toWord) := by
  obtain ⟨t, ht⟩ := hprefix
  obtain ⟨z, hz⟩ := hsuffix
  have hleft' : A.toWord = P'.toWord ++ (t ++ U.toWord) ++ X.toWord := by
    rw [hleft, ← ht]
    simp only [List.append_assoc]
  have hright' : B.toWord = X⁻¹.toWord ++ (V.toWord ++ z) ++ S'.toWord := by
    rw [hright, ← hz]
    simp only [List.append_assoc]
  have hUred : FreeGroup.IsReduced (t ++ U.toWord) := by
    have h : FreeGroup.IsReduced (P'.toWord ++ (t ++ U.toWord) ++ X.toWord) := by
      rw [← hleft']
      exact FreeGroup.isReduced_toWord
    exact h.left_of_append.right_of_append
  have hVred : FreeGroup.IsReduced (V.toWord ++ z) := by
    have h : FreeGroup.IsReduced (X⁻¹.toWord ++ (V.toWord ++ z) ++ S'.toWord) := by
      rw [← hright']
      exact FreeGroup.isReduced_toWord
    exact h.left_of_append.right_of_append
  let U' := FreeGroup.mk (t ++ U.toWord)
  let V' := FreeGroup.mk (V.toWord ++ z)
  have hUword : U'.toWord = t ++ U.toWord := by
    rw [show U' = FreeGroup.mk (t ++ U.toWord) from rfl,
      FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hUred]
  have hVword : V'.toWord = V.toWord ++ z := by
    rw [show V' = FreeGroup.mk (V.toWord ++ z) from rfl,
      FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hVred]
  refine ⟨U', V', ?_, ?_, ?_⟩
  · simpa only [hUword] using hleft'
  · simpa only [hVword] using hright'
  · rw [hUword, hVword]
    rw [← ht, ← hz] at hred
    simpa only [List.append_assoc] using hred

end ART
