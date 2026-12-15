/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # Period-sensitive overlap of actual maximal occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART

/-- Ordered maximal occurrences of equal period intersect in strictly less than
one period. Across a full-period overlap, the period gluing lemma would extend
the first occurrence with its original phase. -/
theorem IsMaximalRankOccurrence.end_lt_start_add_of_equal_period
    {m n r : ℕ} (hn : 0 < n) (A : FreeGroup (Fin m))
    (L u R M v S : List (Fin m × Bool))
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v S)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hperiod : a.toWord.length = b.toWord.length) (hstart : L.length < M.length) :
    L.length + u.length < M.length + a.toWord.length := by
  by_cases hmeet : M.length ≤ L.length + u.length
  · have hend := huMax.end_lt_of_start_lt A L u R M v S hvMax hstart
    obtain ⟨hr, hwordU, _⟩ := (isMaximalRankOccurrence_iff n r A L u R).mp huMax
    have hwordV := ((isMaximalRankOccurrence_iff n r A M v S).mp hvMax).2.1
    obtain ⟨P, C, T, hM, hu', hv', hR⟩ := exists_pieces_of_crossing_literal_intervals
      A.toWord L u R M v S hwordU hwordV hstart.le hend.le hmeet
    have hMax : IsMaximalRankOccurrence n r A L (P ++ C) (T ++ S) := by
      simpa only [hu', hR] using huMax
    have hfirst : P ++ C <+: (List.replicate K a.toWord).flatten := hu' ▸ hu
    have hsecond : List.HasPeriod (C ++ T) a.toWord.length :=
      hperiod.symm ▸ (hasPeriod_flatten_replicate b.toWord J).infix (hv' ▸ hv).isInfix
    have hUnion : A.toWord = L ++ (P ++ C ++ T) ++ S := by
      simpa only [hu', hR, List.append_assoc] using hwordU
    have hNonempty : a.toWord ≠ [] := fun h =>
      (root_properties_of_pow_mem_relators n r hn hr a ha).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h)
    have ht : T ≠ [] := by
      intro h
      have heq : L.length + u.length = M.length + v.length := by
        simp only [hM, hu', hv', h, List.append_nil, List.length_append, Nat.add_assoc]
      exact (ne_of_lt hend) heq
    have hshort : C.length < a.toWord.length := by
      apply lt_of_not_ge
      intro hl
      exact ht (hMax.right_extension_eq_nil A L P C T (T ++ S) S a ha hNonempty K
        hfirst hsecond hl hUnion)
    simpa only [hM, hu', List.length_append, ← Nat.add_assoc] using
      Nat.add_lt_add_left hshort (L.length + P.length)
  · exact (lt_of_not_ge hmeet).trans_le (Nat.le_add_right _ _)

/-- The positioned overlap of two ordered maximal rank occurrences is below the
Fine--Wilf length of their periods. The inequality also covers disjoint intervals. -/
theorem IsMaximalRankOccurrence.end_lt_start_add_fine_wilf
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v S)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hstart : L.length < M.length) :
    L.length + u.length < M.length +
      (a.toWord.length + b.toWord.length - Nat.gcd a.toWord.length b.toWord.length) := by
  have hnpos := (Nat.succ_pos 490).trans_le hbound
  by_cases hperiod : a.toWord.length = b.toWord.length
  · have h := huMax.end_lt_start_add_of_equal_period hnpos A L u R M v S hvMax
      a b ha K J hu hv hperiod hstart
    simpa only [← hperiod, Nat.gcd_self, Nat.add_sub_cancel] using h
  by_cases hmeet : M.length ≤ L.length + u.length
  · have hend := huMax.end_lt_of_start_lt A L u R M v S hvMax hstart
    have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
    have hwordV := ((isMaximalRankOccurrence_iff n r A M v S).mp hvMax).2.1
    obtain ⟨P, C, T, hM, hu', hv', _⟩ := exists_pieces_of_crossing_literal_intervals
      A.toWord L u R M v S hwordU hwordV hstart.le hend.le hmeet
    have hfactor : C <:+: u := ⟨P, [], by rw [hu', List.append_nil]⟩
    obtain ⟨a', N, ha', hlen, hca'⟩ := exists_aligned_rank_period m n hm hn hbound r hr
      hprev a ha C K (hfactor.trans hu.isInfix)
    have hcb : C <+: (List.replicate J b.toWord).flatten :=
      (List.prefix_append C T).trans (hv' ▸ hv)
    have hne : a' ≠ b := by
      intro h
      exact hperiod (hlen.symm.trans (congrArg (fun c : FreeGroup (Fin m) => c.toWord.length) h))
    obtain ⟨hap, hacyc⟩ := root_properties_of_pow_mem_relators n r hnpos hr a' ha'
    obtain ⟨hbp, hbcyc⟩ := root_properties_of_pow_mem_relators n r hnpos hr b hb
    let W := max N (J + 1)
    have hW : 0 < W := (Nat.succ_pos J).trans_le (le_max_right _ _)
    have hcaW : C <+: (a' ^ W).toWord := by
      rw [word_pow_of_cyclicallyReduced a' hacyc W]
      exact hca'.trans (flatten_replicate_prefix _ (le_max_left _ _))
    have hcbW : C <+: (b ^ W).toWord := by
      rw [word_pow_of_cyclicallyReduced b hbcyc W]
      exact hcb.trans (flatten_replicate_prefix _ ((Nat.le_succ J).trans (le_max_right _ _)))
    have hshort := common_prefix_length_lt_of_distinct_primitives a' b hap hbp hacyc hbcyc
      hne W hW C hcaW hcbW
    rw [hlen] at hshort
    simpa only [hM, hu', List.length_append, ← Nat.add_assoc] using
      Nat.add_lt_add_left hshort (L.length + P.length)
  · exact (lt_of_not_ge hmeet).trans_le (Nat.le_add_right _ _)

/-- If the later period can contain the forbidden rank power in one copy,
the actual overlap stops before that many copies of the earlier period. -/
theorem IsMaximalRankOccurrence.end_lt_start_add_of_long_neighbour_period
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v S)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hstart : L.length < M.length) (hLarge : 15 * a.toWord.length ≤ b.toWord.length) :
    L.length + u.length < M.length + 15 * a.toWord.length := by
  by_cases hmeet : M.length ≤ L.length + u.length
  · have hend := huMax.end_lt_of_start_lt A L u R M v S hvMax hstart
    have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
    have hwordV := ((isMaximalRankOccurrence_iff n r A M v S).mp hvMax).2.1
    obtain ⟨P, C, T, hM, hu', hv', _⟩ := exists_pieces_of_crossing_literal_intervals
      A.toWord L u R M v S hwordU hwordV hstart.le hend.le hmeet
    have hfactor : C <:+: u := ⟨P, [], by rw [hu', List.append_nil]⟩
    obtain ⟨a', N, ha', hlen, hca'⟩ := exists_aligned_rank_period m n hm hn hbound r hr
      hprev a ha C K (hfactor.trans hu.isInfix)
    have hcb : C <+: (List.replicate J b.toWord).flatten :=
      (List.prefix_append C T).trans (hv' ▸ hv)
    let marker := (List.replicate 15 a'.toWord).flatten
    have hMarker : marker.length = 15 * a.toWord.length := by
      simp only [marker, List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id, hlen]
    have hshort : C.length < 15 * a.toWord.length := by
      apply lt_of_not_ge
      intro hlong
      let W := max N 15
      have hcW := hca'.trans (flatten_replicate_prefix _ (Nat.le_max_left N 15))
      have hmW : marker <+: (List.replicate W a'.toWord).flatten :=
        flatten_replicate_prefix _ (Nat.le_max_right N 15)
      have hmC := List.prefix_of_prefix_length_le hmW hcW (hMarker.trans_le hlong)
      have hNest := isCyclicPowerSubword_of_infix_repetitions J
        (hmC.trans hcb).isInfix (hMarker.trans_le hLarge)
      exact (not_cyclicPowerSubword_of_same_relator_rank n r
        ((Nat.succ_pos 490).trans_le hbound) hr a' b ha' hb) hNest
    simpa only [hM, hu', List.length_append, ← Nat.add_assoc] using
      Nat.add_lt_add_left hshort (L.length + P.length)
  · exact (lt_of_not_ge hmeet).trans_le (Nat.le_add_right _ _)

end BurnsideX.Proof
