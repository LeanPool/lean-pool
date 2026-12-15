/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # Extending a literal canonical marker while retaining both contexts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The explicit-context version of IH 11 for a single word. Both outer
contexts remain literal, and the enlarged word remains reduced. -/
theorem canonicalWords_expand_marker {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n i triangles) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j)) (L R : List (Fin m × Bool))
    (hbase : FreeGroup.mk (L ++ (List.replicate 15 a.toWord).flatten ++ R) ∈ canonicalWords n i ∧
      FreeGroup.IsReduced (L ++ (List.replicate 15 a.toWord).flatten ++ R))
    (N : ℕ) (hN : 15 ≤ N) :
    FreeGroup.mk (L ++ (List.replicate N a.toWord).flatten ++ R) ∈ canonicalWords n i ∧
      FreeGroup.IsReduced (L ++ (List.replicate N a.toWord).flatten ++ R) := by
  have hLred : FreeGroup.IsReduced L := hbase.2.left_of_append.left_of_append
  have hRred : FreeGroup.IsReduced R := hbase.2.right_of_append
  have hL : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, hLred.reduce_eq]
  have hR : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, hRred.reduce_eq]
  have hgroup (K : ℕ) : FreeGroup.mk (L ++ (List.replicate K a.toWord).flatten ++ R) =
      FreeGroup.mk L * a ^ K * FreeGroup.mk R := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hred : FreeGroup.IsReduced
      ((FreeGroup.mk L).toWord ++ (List.replicate 15 a.toWord).flatten ++ (FreeGroup.mk
          R).toWord) := by
    rw [hL, hR]
    exact hbase.2
  have hmem : FreeGroup.mk L * a ^ 15 * FreeGroup.mk R ∈ canonicalWords n i := by
    rw [← hgroup]
    exact hbase.1
  obtain ⟨hnew, hnewRed⟩ := h.extend a ha hnot (FreeGroup.mk L) (FreeGroup.mk R)
    (FreeGroup.mk L) (FreeGroup.mk R) hred hred hmem hmem N hN
  rw [hL, hR] at hnewRed
  exact ⟨by rw [hgroup]; exact hnew, hnewRed⟩

end BurnsideX.Proof
