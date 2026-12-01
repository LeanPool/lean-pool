/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SelectedProductTriangles
public import LeanPool.BurnsideX.Proof.Rank.RankOneCorrectionShape

/-! # The retained rank-one shape of the selected seam correction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The same selected tuple retains its incoming constant runs and outgoing
two-run shape at rank one. The condition is vacuous at other ranks; no
conclusion about an arbitrary standalone triangle is used. -/
theorem exists_selected_triangle_with_rankOne_shape {m n i : ℕ}
    (hm : 0 < m) (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n i)
    (hB : B ∈ canonicalWords n i) (P Q X : List (Fin m × Bool))
    (hleft : A.toWord = P ++ X) (hright : B.toWord = FreeGroup.invRev X ++ Q)
    (hred : FreeGroup.IsReduced (P ++ Q)) :
    ∃ p q d₁ d₂ d₃ : FreeGroup (Fin m),
      triangles i A B = (p, q, FreeGroup.mk X, d₁, d₂, d₃) ∧
      IsCanonicalTriangle n i d₁ d₂ d₃ ∧
      (i = 1 → RankOneCorrectionShapeHypotheses m d₁ d₂ d₃) ∧
      p.toWord ++ d₁.toWord = P ∧ d₂.toWord ++ q.toWord = Q ∧
      (rankCanonicalForm n i (A * B)).toWord = p.toWord ++ d₃.toWord ++ q.toWord := by
  obtain ⟨p, q, d₁, d₂, d₃, hselected, htri, hP, hQ, hword⟩ :=
    exists_selected_triangle_after_known_cancellation h.toRankCoreHypotheses
      A B hA hB P Q X hleft hright hred
  refine ⟨p, q, d₁, d₂, d₃, hselected, htri, ?_, hP, hQ, hword⟩
  intro hi
  subst i
  exact rankOne_selected_correction_shape hm hn h A B p q (FreeGroup.mk X)
    d₁ d₂ d₃ hA hB hselected

end BurnsideX.Proof
