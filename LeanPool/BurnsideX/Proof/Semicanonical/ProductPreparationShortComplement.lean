/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationFullRelator
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationProperShortComplement

/-! # The actual short or empty complement in a continuing product seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: construct the two separate output corrections when the actual
raw complement has fewer than thirty periods, including the empty and fully
absorbed cases. Preserve the actual source cuts and original bounded inputs;
at rank two construct the two-run pieces from the same old corrections.
No conclusion for arbitrary standalone triangles is assumed. -/
theorem exists_short_complement_rank_preparation_local_shape (m n : ℕ)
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
    (hsplit : u = x ++ Q.toWord ++ y) (hx : x ≠ []) (hy : y ≠ [])
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hshort : k < n + 15)
    (hcomplement : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  by_cases hzero : (a ^ n)⁻¹ * FreeGroup.mk u = 1
  · have hmk : FreeGroup.mk u = a ^ n := (inv_mul_eq_one.mp hzero).symm
    have hword := ((isMaximalRankOccurrence_iff n s C L u R).mp hmark).2.1
    have hred : FreeGroup.IsReduced (L ++ u ++ R) := by
      rw [← hword]
      exact FreeGroup.isReduced_toWord
    have hfull : u = (List.replicate n a.toWord).flatten := by
      calc
        u = (FreeGroup.mk u).toWord := by
          rw [FreeGroup.toWord_mk,
            FreeGroup.IsReduced.reduce_eq hred.left_of_append.right_of_append]
        _ = (a ^ n).toWord := congrArg FreeGroup.toWord hmk
        _ = _ := word_pow_of_cyclicallyReduced a
          (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).2 n
    exact exists_full_relator_rank_preparation_local_shape m n hm hn hbound s hs
      hprev κ hmin hmax A B p₀ q₀ X C P Q S U V hA hB hsmallA hsmallB hstate
      L u R x y a K hmark ha hu hmeasure hP hS hsplit hx hy hfull
  · exact exists_proper_short_complement_rank_preparation_local_shape m n hm hn hbound s hs
      hprev κ hmin hmax A B p₀ q₀ X C P Q S U V hA hB hsmallA hsmallB hstate
      L u R x y a K hmark ha hu hmeasure hP hS hsplit hx hy
      k b hb hbshort hdecomp hshort hcomplement hzero

end BurnsideX.Proof
