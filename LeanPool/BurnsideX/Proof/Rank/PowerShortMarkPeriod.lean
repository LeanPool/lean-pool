/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyMarkInterface
public import LeanPool.BurnsideX.Proof.Rank.PeriodicOverlap
public import LeanPool.BurnsideX.Proof.Powers.Quotients
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment
public import LeanPool.BurnsideX.ART.Word.PeriodCuts

/-! # The actual cyclic cut starting with a short positioned greedy mark -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_short_greedy_period_cut (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hshort : u.length ≤ B.toWord.length) :
    ∃ k : ℕ, ∃ D : FreeGroup (Fin m),
      D = FreeGroup.mk (B.toWord.rotate k) ∧ L.length = X.length + k ∧
      IsCyclicallyCanonical n r D ∧
      D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) ∧
      u <+: D.toWord ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) D) := by
  have hword := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmark.maximal).2.1
  obtain ⟨P, Q, hL, _, hperiodWord⟩ :=
    exists_pieces_of_literal_interval_containment A.toWord L u R X
      (List.replicate N B.toWord).flatten Y hword hmark.word
      (by have h := hmark.second_start.1; omega)
      (by
        have h := hmark.interior_end
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul, Nat.cast_id]
        omega)
  let D := FreeGroup.mk (B.toWord.rotate P.length)
  have hDword : D.toWord = B.toWord.rotate P.length := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate B.toWord hB.cyclicallyReduced P.length).isReduced.reduce_eq]
  have hDcyclic := IsCyclicallyCanonical.rotate_of_core m n hm hn hbound r hprev hB P.length
  have hprefixD : u <+: D.toWord := by
    have hprefix := prefix_rotated_period_after_cut B.toWord P u N
      (show P ++ u <+: (List.replicate N B.toWord).flatten from ⟨Q, hperiodWord.symm⟩)
    rw [← hDword] at hprefix
    have hone : D.toWord <+: (List.replicate N D.toWord).flatten := by
      simpa only [List.replicate_one, List.flatten_singleton] using
        flatten_replicate_prefix D.toWord (show 1 ≤ N by have h := hmark.periods; omega)
    apply List.prefix_of_prefix_length_le hprefix hone
    simpa only [hDword, List.length_rotate] using hshort
  have hBD : IsConj B D := by
    simpa only [FreeGroup.mk_toWord] using mk_rotate_isConj B.toWord P.length
  have hconj :=
    (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))).map_isConj hBD
  have hposition : L.length = X.length + P.length := by
    simpa only [List.length_append] using congrArg List.length hL
  refine ⟨P.length, D, rfl, hposition, hDcyclic, ?_, hprefixD, hconj⟩
  exact fun h => hnon (pow_mem_of_quotient_isConj _ B D n hconj h)

end BurnsideX.Proof
