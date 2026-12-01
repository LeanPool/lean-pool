/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.MarkerExtension
public import LeanPool.BurnsideX.Proof.Turns.PeriodicEnlargement

/-! # Inserting whole periods while preserving a canonical maximal occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Add any number of full periods to a maximal new-rank occurrence.
The earlier-rank canonical word is constructed by IH 11, with the same literal
outside contexts. Both old endpoint obstructions survive the enlargement. -/
theorem exists_canonical_periodic_enlargement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1)) (ha : a ^ n ∈ relators n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 15 * a.toWord.length ≤ u.length) (N : ℕ) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (r - 1) ∧
      B.toWord = L ++ ((List.replicate N a.toWord).flatten ++ u) ++ R ∧
      IsMaximalRankOccurrence n r B L ((List.replicate N a.toWord).flatten ++ u) R := by
  have hmarker : (List.replicate 15 a.toWord).flatten <+: u :=
    List.prefix_of_prefix_length_le (flatten_replicate_prefix a.toWord (by omega : 15 ≤ K + 15))
      (hu.trans (flatten_replicate_prefix a.toWord (by omega : K ≤ K + 15)))
      (by simpa only [List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
          Nat.cast_id] using hlo)
  obtain ⟨V, hV⟩ := hmarker
  have hframe : A.toWord = L ++ (List.replicate 15 a.toWord).flatten ++ (V ++ R) := by
    have hword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
    rw [← hV] at hword
    simpa only [List.append_assoc] using hword
  have hbase : FreeGroup.mk (L ++ (List.replicate 15 a.toWord).flatten ++ (V ++ R)) ∈
      canonicalWords n (r - 1) ∧ FreeGroup.IsReduced (L ++ (List.replicate 15 a.toWord).flatten ++
          (V ++ R)) := by
    rw [← hframe, FreeGroup.mk_toWord]
    exact ⟨hA, FreeGroup.isReduced_toWord⟩
  obtain ⟨hnew, hnewRed⟩ := canonicalWords_expand_marker (hprev (r - 1) le_rfl) a
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1
    (relator_not_mem_earlier_of_definition n r (by omega) hr (a ^ n) ha) L (V ++ R) hbase
    (N + 15) (by omega)
  let w := (List.replicate N a.toWord).flatten ++ u
  have hraw : L ++ (List.replicate (N + 15) a.toWord).flatten ++ (V ++ R) = L ++ w ++ R := by
    rw [List.replicate_add, List.flatten_append]
    simpa only [w, List.append_assoc] using congrArg (fun t => L ++ (List.replicate N
        a.toWord).flatten ++ t ++ R) hV
  rw [hraw] at hnew hnewRed
  let B := FreeGroup.mk (L ++ w ++ R)
  have hBword : B.toWord = L ++ w ++ R := by rw [FreeGroup.toWord_mk, hnewRed.reduce_eq]
  have hperiod : w <+: (List.replicate (N + K) a.toWord).flatten := by
    obtain ⟨Q, hQ⟩ := hu
    refine ⟨Q, ?_⟩
    rw [List.replicate_add, List.flatten_append]
    simpa only [w, List.append_assoc] using congrArg ((List.replicate N a.toWord).flatten ++ ·) hQ
  have huprefix : u <+: w := List.prefix_of_prefix_length_le
    (hu.trans (flatten_replicate_prefix a.toWord (by omega : K ≤ N + K))) hperiod
    (by simp only [w, List.length_append]; omega)
  have husuffix : u <:+ w := ⟨(List.replicate N a.toWord).flatten, rfl⟩
  exact ⟨B, hnew, hBword, hmax.of_prefix_and_suffix_enlargement m n hm hn hbound r hr hprev
    A B L u R w hBword huprefix husuffix ⟨a, N + K, ha, hperiod⟩⟩

end BurnsideX.Proof
