/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicOverlap

/-! # The sum-of-periods overlap bound at the actual two phases -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An absent primitive period and a current relator root have distinct
aligned rotations at any shared factor. Fine--Wilf therefore bounds that
factor by the sum of their period lengths, retaining both actual phases. -/
theorem new_relator_overlap_lt_sum_of_periods (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (hb : b ^ n ∈ relators n s)
    (N K : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate N a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten) :
    u.length < a.toWord.length + b.toWord.length := by
  obtain ⟨hbprim, hbcyc⟩ := root_properties_of_pow_mem_relators n s (by omega) hs b hb
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix a.toWord u N hua
  obtain ⟨S, T, hbcut, hbpre⟩ := exists_cyclic_cut_of_replicate_infix b.toWord u K hub
  let d := FreeGroup.mk (a.toWord.rotate P.length)
  let e := FreeGroup.mk (b.toWord.rotate S.length)
  have hdword : d.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate a.toWord hacyc P.length).isReduced.reduce_eq,
      hcut, List.rotate_append_length_eq]
  have heword : e.toWord = T ++ S := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate b.toWord hbcyc S.length).isReduced.reduce_eq,
      hbcut, List.rotate_append_length_eq]
  have hdcyc : FreeGroup.IsCyclicallyReduced d.toWord := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate a.toWord hacyc P.length).isReduced.reduce_eq]
    exact cyclicallyReduced_rotate a.toWord hacyc P.length
  have hecyc : FreeGroup.IsCyclicallyReduced e.toWord := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate b.toWord hbcyc S.length).isReduced.reduce_eq]
    exact cyclicallyReduced_rotate b.toWord hbcyc S.length
  have hdnot := rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound s hs
    hprev a hacyc hnot P.length
  have herel : e ^ n ∈ relators n s := by
    rw [pow_mk_rotate_of_cyclicallyReduced b hbcyc]
    exact relators_rotate_of_core m n hm hn hbound s hs hprev (b ^ n) hb S.length
  have hde : d ≠ e := by
    intro hsame
    exact hdnot (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨le_rfl, by simpa only [← hsame] using herel⟩⟩)
  let J := max (N + 1) (K + 1)
  have hup : u <+: (d ^ J).toWord := by
    rw [word_pow_of_cyclicallyReduced d hdcyc J, hdword]
    exact hpre.trans (flatten_replicate_prefix _ (Nat.le_max_left _ _))
  have huv : u <+: (e ^ J).toWord := by
    rw [word_pow_of_cyclicallyReduced e hecyc J, heword]
    exact hbpre.trans (flatten_replicate_prefix _ (Nat.le_max_right _ _))
  have hshort := common_prefix_length_lt_of_distinct_primitives d e
    (ha.rotate P.length) (hbprim.rotate S.length) hdcyc hecyc hde J
      (by have h := Nat.le_max_left (N + 1) (K + 1); omega) u hup huv
  have hdlen : d.toWord.length = a.toWord.length := by
    rw [hdword, hcut, List.length_append, List.length_append, Nat.add_comm]
  have helen : e.toWord.length = b.toWord.length := by
    rw [heword, hbcut, List.length_append, List.length_append, Nat.add_comm]
  exact (hshort.trans_le (Nat.sub_le _ _)).trans_le (by rw [hdlen, helen])

/-- Fifteen full periods of a same-rank root inside repetitions of another
root force that other root to be shorter than those fifteen periods.
Otherwise the actual factor would transfer to a forbidden cyclic nesting. -/
theorem relator_root_length_lt_fifteen_of_fifteen_power_infix {m n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (c b : FreeGroup (Fin m))
    (hc : c ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s) (K : ℕ)
    (hsub : (List.replicate 15 c.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten) : b.toWord.length < 15 * c.toWord.length := by
  by_contra hlong
  have hnest : IsCyclicPowerSubword c b :=
    isCyclicPowerSubword_of_infix_repetitions K hsub (by
      simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id] using le_of_not_gt hlong)
  exact not_cyclicPowerSubword_of_same_relator_rank n s hn hs c b hc hb hnest

end BurnsideX.Proof
