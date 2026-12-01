/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationLocalGeometry

/-! # The actual turn and prolongation argument at the selected seam mark -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: turn this positioned oversized mark, choosing its correcting
frontiers and continuation estimate together. This is the source's turn
description and `prolongation after turn` argument in `lem:mu' semicanonical`.
Include literal Type-1 contraction, short/empty complements and the full
two-triangle case. No statement about every admissible target is assumed. -/
theorem exists_rank_product_preparation_turn_geometry (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (hP : P.toWord = L ++ x) (hS : S.toWord = y ++ R)
    (hsplit : u = x ++ Q.toWord ++ y) (hx : x ≠ []) (hy : y ≠ []) :
    ∃ C' P' Q' S' U' V' : FreeGroup (Fin m),
      RankProductPreparationTurnHypotheses m n s κ A B X C' P' Q' S' U' V' L u R a := by
  obtain ⟨C', P', Q', S', U', V', hshape⟩ :=
    exists_rank_product_preparation_local_shape m n hm hn hbound s hs hprev
      κ hmin hmax A B p₀ q₀ X C P Q S U V hA hB hsmallA hsmallB hstate
      L u R x y a K hmark ha hu hmeasure hP hS hsplit hx hy
  refine ⟨C', P', Q', S', U', V', {
    toRankProductPreparationTurnShapeHypotheses := hshape
    continuing := ?_ }⟩
  intro hlarge
  refine ⟨rank_product_preparation_continuing_turn_measure m n hm hn hbound s
    (by omega) hprev κ hmin A B p₀ q₀ X C P Q S U V hsmallA hsmallB hstate
      L u R x y a K hmark ha hu hmeasure hP hS C' hshape.target hlarge, ?_⟩
  exact rank_product_preparation_continuing_middle_free m n hm hn hbound s hs hprev
    κ hmin hmax A B p₀ q₀ X C P Q S U V hA hB hsmallA hsmallB hstate
    L u R x y a K hmark ha hu hmeasure hP hS hsplit hx hy C' P' Q' S' U' V' hshape hlarge

end BurnsideX.Proof
