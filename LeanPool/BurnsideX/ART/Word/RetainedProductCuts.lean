/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Inverse

/-! # Literal product cuts from retained outside ends -/

@[expose] public section

namespace ART

/-- Retained disjoint outside ends determine the three middle words of an
affected product frame. All reductions are witnessed by literal subwords of
the supplied reduced input and output; no canonical-operation law is used. -/
theorem exists_retained_product_cuts {α : Type*} [DecidableEq α]
    (A B X W L R U V p q : FreeGroup α)
    (hleft : A.toWord = L.toWord ++ U.toWord ++ X.toWord)
    (hright : B.toWord = X⁻¹.toWord ++ V.toWord ++ R.toWord)
    (hred : FreeGroup.IsReduced (L.toWord ++ U.toWord ++ V.toWord ++ R.toWord))
    (hpL : p.toWord <+: L.toWord) (hqR : q.toWord <:+ R.toWord)
    (hpW : p.toWord <+: W.toWord) (hqW : q.toWord <:+ W.toWord)
    (hdisjoint : p.toWord.length + q.toWord.length ≤ W.toWord.length) :
    ∃ M₁ M₂ M₃ : FreeGroup α,
      A.toWord = p.toWord ++ M₁.toWord ++ X.toWord ∧
      B.toWord = X⁻¹.toWord ++ M₂.toWord ++ q.toWord ∧
      FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ M₂.toWord ++ q.toWord) ∧
      W.toWord = p.toWord ++ M₃.toWord ++ q.toWord := by
  obtain ⟨H, hH⟩ := hpL
  obtain ⟨T, hT⟩ := hqR
  obtain ⟨Z, hZ⟩ := hpW
  have hZlength := congrArg List.length hZ
  simp only [List.length_append] at hZlength
  have hqZ : q.toWord <:+ Z := List.suffix_of_suffix_length_le hqW
    (show Z <:+ W.toWord from ⟨p.toWord, hZ⟩) (by omega)
  obtain ⟨M, hM⟩ := hqZ
  have hraw : FreeGroup.IsReduced
      (p.toWord ++ (H ++ U.toWord) ++ (V.toWord ++ T) ++ q.toWord) := by
    simpa only [← hH, ← hT, List.append_assoc] using hred
  have hfirst : FreeGroup.IsReduced (H ++ U.toWord) :=
    hraw.left_of_append.left_of_append.right_of_append
  have hsecond : FreeGroup.IsReduced (V.toWord ++ T) :=
    hraw.left_of_append.right_of_append
  have hW : W.toWord = p.toWord ++ M ++ q.toWord := by
    rw [← hZ, ← hM, List.append_assoc]
  have hmiddle : FreeGroup.IsReduced M := by
    have h := FreeGroup.isReduced_toWord (x := W)
    rw [hW] at h
    exact h.left_of_append.right_of_append
  have hM₁ : (FreeGroup.mk (H ++ U.toWord)).toWord = H ++ U.toWord := by
    rw [FreeGroup.toWord_mk, hfirst.reduce_eq]
  have hM₂ : (FreeGroup.mk (V.toWord ++ T)).toWord = V.toWord ++ T := by
    rw [FreeGroup.toWord_mk, hsecond.reduce_eq]
  have hM₃ : (FreeGroup.mk M).toWord = M := by
    rw [FreeGroup.toWord_mk, hmiddle.reduce_eq]
  refine ⟨FreeGroup.mk (H ++ U.toWord), FreeGroup.mk (V.toWord ++ T), FreeGroup.mk M,
    ?_, ?_, ?_, ?_⟩
  · simpa only [hM₁, ← hH, List.append_assoc] using hleft
  · simpa only [hM₂, ← hT, List.append_assoc] using hright
  · simpa only [hM₁, hM₂] using hraw
  · simpa only [hM₃] using hW

end ART
