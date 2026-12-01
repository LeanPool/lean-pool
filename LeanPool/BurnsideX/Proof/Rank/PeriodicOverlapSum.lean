/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicPowerOverlap
public import LeanPool.BurnsideX.Proof.Powers.Quotients

/-! # The sharper overlap bound for a long greedy mark

A trace aligned with a new relator and covering the sum of the two period
lengths would make the old period a conjugate power of the new relator root.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem new_relator_prefix_overlap_lt_sum_periods (m n s : ℕ)
    (hn : 0 < n) (hs : 0 < s)
    (B a : FreeGroup (Fin m)) (hB : FreeGroup.IsCyclicallyReduced B.toWord)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ s, relators n i))
    (ha : a ^ n ∈ relators n s) (N J : ℕ) (u : List (Fin m × Bool))
    (huB : u <:+: (List.replicate N B.toWord).flatten)
    (hua : u <+: (List.replicate J a.toWord).flatten) :
    u.length < B.toWord.length + a.toWord.length := by
  by_contra hshort
  obtain ⟨P, Q, hcut, hprefix⟩ := exists_cyclic_cut_of_replicate_infix B.toWord u N huB
  let D := FreeGroup.mk (Q ++ P)
  have hDcyc : FreeGroup.IsCyclicallyReduced (Q ++ P) :=
    cyclicallyReduced_append_comm P Q (by rw [← hcut]; exact hB)
  have hD : D.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk, hDcyc.isReduced.reduce_eq]
  have hDlen : D.toWord.length = B.toWord.length := by
    rw [hD, hcut, List.length_append, List.length_append, Nat.add_comm]
  obtain ⟨haprim, hacyc⟩ := root_properties_of_pow_mem_relators n s hn hs a ha
  let K := max (N + 1) J
  have hDu : u <+: (D ^ K).toWord := by
    rw [word_pow_of_cyclicallyReduced D (by rw [hD]; exact hDcyc) K, hD]
    exact hprefix.trans (flatten_replicate_prefix _ (Nat.le_max_left _ _))
  have hau : u <+: (a ^ K).toWord := by
    rw [word_pow_of_cyclicallyReduced a hacyc K]
    exact hua.trans (flatten_replicate_prefix _ (Nat.le_max_right _ _))
  obtain ⟨k, hDa⟩ := eq_pow_of_common_prefix_primitive D a
    (by rw [hD]; exact hDcyc) hacyc haprim K (by dsimp only [K]; omega) u hDu hau
    (by rw [hDlen]; omega)
  have hrotate : B.toWord.rotate P.length = Q ++ P := by
    rw [hcut, List.rotate_append_length_eq]
  have hconj : IsConj B D := by
    simpa only [hrotate, FreeGroup.mk_toWord] using mk_rotate_isConj B.toWord P.length
  have hmem : a ^ n ∈ Subgroup.normalClosure (⋃ i ≤ s, relators n i) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨le_rfl, ha⟩⟩)
  have hDmem : D ^ n ∈ Subgroup.normalClosure (⋃ i ≤ s, relators n i) := by
    rw [hDa, ← pow_mul, Nat.mul_comm k n, pow_mul]
    exact Subgroup.pow_mem _ hmem k
  exact hnon (pow_mem_of_quotient_isConj _ B D n
    ((QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i))).map_isConj hconj) hDmem)

end BurnsideX.Proof
