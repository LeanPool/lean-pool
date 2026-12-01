/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Unchanged

/-! # Canonical containing words for the two ends of a turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Extending one canonical periodic occurrence supplies both a left-prefix
and a right-suffix witness in the same canonical word. Neither subword itself
is assumed canonical. -/
theorem RankCoreHypotheses.exists_periodic_containing_word {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j))
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n i)
    (L b R : List (Fin m × Bool)) (k : ℕ) (hk : 15 ≤ k)
    (hword : A.toWord = L ++ (List.replicate k a.toWord).flatten ++ b ++ R)
    (M N : ℕ) (hMN : 15 ≤ M + N) :
    ∃ C ∈ canonicalWords n i,
      C.toWord = L ++ (List.replicate (M + N) a.toWord).flatten ++ b ++ R ∧
      L ++ (List.replicate M a.toWord).flatten <+: C.toWord ∧
      (List.replicate N a.toWord).flatten ++ b ++ R <:+ C.toWord := by
  have hword' : A.toWord = L ++ (List.replicate k a.toWord).flatten ++ (b ++ R) := by
    simpa only [List.append_assoc] using hword
  have hcan : FreeGroup.mk (L ++ (List.replicate k a.toWord).flatten ++ (b ++ R)) ∈
      canonicalWords n i := by
    rw [← hword', FreeGroup.mk_toWord]
    exact hA
  have hred : FreeGroup.IsReduced
      (L ++ (List.replicate k a.toWord).flatten ++ (b ++ R)) := by
    have h := FreeGroup.isReduced_toWord (x := A)
    simpa only [List.append_assoc, hword] using h
  obtain ⟨hC, hCred⟩ := h.replace_periodic_exponent a ha hnot L (b ++ R)
    k (M + N) hk hMN hcan hred
  let C := FreeGroup.mk (L ++ (List.replicate (M + N) a.toWord).flatten ++ (b ++ R))
  have hCword : C.toWord = L ++ (List.replicate (M + N) a.toWord).flatten ++ b ++ R := by
    change FreeGroup.reduce (L ++ (List.replicate (M + N) a.toWord).flatten ++ (b ++ R)) = _
    rw [hCred.reduce_eq]
    simp only [List.append_assoc]
  refine ⟨C, hC, hCword, ?_, ?_⟩
  · rw [hCword, List.replicate_add, List.flatten_append]
    refine ⟨(List.replicate N a.toWord).flatten ++ b ++ R, ?_⟩
    simp only [List.append_assoc]
  · rw [hCword, List.replicate_add, List.flatten_append]
    refine ⟨L ++ (List.replicate M a.toWord).flatten, ?_⟩
    simp only [List.append_assoc]

end BurnsideX.Proof
