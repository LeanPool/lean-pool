/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.MarkerExtension

/-! # Padding the end of a periodic factor in a canonical word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A sufficiently long suffix-periodic factor can be padded at its right
endpoint while preserving both literal contexts. The factor need not be
maximal; the fifteen-period marker is enough for IH 11. -/
theorem exists_canonical_suffix_period_extension {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n i triangles) (a C : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j)) (L c R : List (Fin m × Bool))
    (hC : C ∈ canonicalWords n i) (hword : C.toWord = L ++ c ++ R)
    (K : ℕ) (hc : c <:+ (List.replicate K a.toWord).flatten)
    (hlong : 15 * a.toWord.length ≤ c.length) (N : ℕ) :
    ∃ D : FreeGroup (Fin m), D ∈ canonicalWords n i ∧
      D.toWord = L ++ (c ++ (List.replicate N a.toWord).flatten) ++ R := by
  have suffix_powers (p q : ℕ) (hpq : p ≤ q) :
      (List.replicate p a.toWord).flatten <:+ (List.replicate q a.toWord).flatten := by
    refine ⟨(List.replicate (q - p) a.toWord).flatten, ?_⟩
    rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hpq]
  have hmarker : (List.replicate 15 a.toWord).flatten <:+ c := List.suffix_of_suffix_length_le
    (suffix_powers 15 (K + 15) (by omega)) (hc.trans (suffix_powers K (K + 15) (by omega)))
    (by simpa only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
        Nat.cast_id] using hlong)
  obtain ⟨Q, hQ⟩ := hmarker
  have hframe : C.toWord = (L ++ Q) ++ (List.replicate 15 a.toWord).flatten ++ R := by
    rw [hword, ← hQ]
    simp only [List.append_assoc]
  have hbase : FreeGroup.mk ((L ++ Q) ++ (List.replicate 15 a.toWord).flatten ++ R) ∈
      canonicalWords n i ∧ FreeGroup.IsReduced ((L ++ Q) ++ (List.replicate 15 a.toWord).flatten
          ++ R) := by
    rw [← hframe, FreeGroup.mk_toWord]
    exact ⟨hC, FreeGroup.isReduced_toWord⟩
  obtain ⟨hnew, hnewRed⟩ := canonicalWords_expand_marker h a ha hnot (L ++ Q) R hbase (15 + N)
      (by omega)
  have hraw : (L ++ Q) ++ (List.replicate (15 + N) a.toWord).flatten ++ R =
      L ++ (c ++ (List.replicate N a.toWord).flatten) ++ R := by
    rw [List.replicate_add, List.flatten_append]
    simpa only [List.append_assoc] using congrArg (fun t => L ++ (t ++ (List.replicate N
        a.toWord).flatten) ++ R) hQ
  rw [hraw] at hnew hnewRed
  exact ⟨FreeGroup.mk (L ++ (c ++ (List.replicate N a.toWord).flatten) ++ R), hnew,
    by rw [FreeGroup.toWord_mk, hnewRed.reduce_eq]⟩

end BurnsideX.Proof
