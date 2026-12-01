/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ThresholdCostPartition
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.Proof.Turns.LongPrefixBoundaryMaximality
public import LeanPool.BurnsideX.Proof.Turns.Inversion

/-! # A literal cost partition through one designated long mark -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At the end of an actual prefix word the supplied long cropped prefix
is already maximal: the existing same-start extension has no room to grow. -/
theorem IsMaximalRankOccurrence.long_prefix_at_word_end (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (L u R v : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (ha : a ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hv : v <+: u)
    (hlong : 16 * a.toWord.length ≤ v.length)
    (hword : B.toWord = L ++ v) : IsMaximalRankOccurrence n r B L v [] := by
  obtain ⟨w, T, J, hnew, _hperiod, hvw⟩ :=
    exists_maximal_rank_occurrence_of_long_prefix_at_same_left_letter
      m n hm hn hbound r hr hprev A B L u R v L [] hmax a ha K hu hv hlong rfl
        (by simpa only [List.append_nil] using hword)
  have hnewword := ((isMaximalRankOccurrence_iff n r B L w T).mp hnew).2.1
  have hlen := congrArg List.length (hnewword.symm.trans hword)
  simp only [List.length_append] at hlen
  have hvlen := hvw.length_le
  have hweq : w = v := (hvw.eq_of_length (by omega)).symm
  have hTempty : T = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [hweq, hTempty] using hnew

/-- An actual counted maximal mark meeting a cut more than sixteen periods
inside a designated maximal mark is that same positioned mark, including
its aligned root. The cut is allowed to be an endpoint of the tested mark. -/
theorem rank_cut_meeting_mark_eq_of_deep_designated_mark (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (L u R : List (Fin m × Bool)) (cut K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (ha : a ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hleft : L.length + 16 * a.toWord.length ≤ cut)
    (hright : cut + 16 * a.toWord.length ≤ L.length + u.length)
    (p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m))
    (hp : p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).toFinset)
    (hbefore : cut ≤ p.1.1.length + p.1.2.1.length)
    (hafter : p.1.1.length ≤ cut) : p = ((L, u, R), a) := by
  obtain ⟨hpmax, hprel, J, hperiod, h47⟩ :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).mem_toFinset.mp hp
  have hocc : p.1 = (L, u, R) := by
    by_contra hne
    have hdistinct : ¬(L = p.1.1 ∧ u = p.1.2.1 ∧ R = p.1.2.2) := by
      intro heq
      apply hne
      exact Prod.ext heq.1.symm (Prod.ext heq.2.1.symm heq.2.2.symm)
    have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr
      hprev A L u R p.1.1 p.1.2.1 p.1.2.2 hmax hpmax hdistinct a p.2 ha hprel
      K J hu hperiod).1
    rcases lt_trichotomy p.1.1.length L.length with hlt | heq | hgt
    · have hend := hpmax.end_lt_of_start_lt A p.1.1 p.1.2.1 p.1.2.2 L u R hmax hlt
      rw [min_eq_right hend.le, max_eq_left hlt.le] at hsmall
      omega
    · exact hne (maximalRankOccurrence_start_injOn n r A hpmax hmax heq)
    · have hend := hmax.end_lt_of_start_lt A L u R p.1.1 p.1.2.1 p.1.2.2 hpmax hgt
      rw [min_eq_left hend.le, max_eq_right hgt.le] at hsmall
      omega
  have hbody : p.1.2.1 = u := congrArg (fun t => t.2.1) hocc
  have h16p : 16 * p.2.toWord.length ≤ u.length := by
    have h47p : 47 * p.2.toWord.length ≤ u.length := by
      rw [hbody] at h47
      exact_mod_cast h47
    omega
  have hroot : p.2 = a := by
    exact eq_of_aligned_rank_periods_long n r (by omega) hr p.2 a hprel ha u J K
      (by simpa only [hbody] using hperiod) hu h16p
  exact Prod.ext hocc hroot

/-- Cutting through one counted mark does not increase total cost when
both clipped pieces are actual counted maximal marks. Strict outside
interiors are transported by the existing prefix/suffix cost equalities. -/
theorem rank_occurrence_cost_le_two_piece_cost_of_single_cut_mark (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C a b : FreeGroup (Fin m)) (L uLeft uRight R : List (Fin m × Bool))
    (hwordA : A.toWord = L ++ uLeft ++ uRight ++ R)
    (hwordB : B.toWord = L ++ uLeft) (hwordC : C.toWord = uRight ++ R)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ) (hwhole : uLeft ++ uRight <+: (List.replicate Ka a.toWord).flatten)
    (hleft : uLeft <+: (List.replicate Ka a.toWord).flatten)
    (hright : uRight <+: (List.replicate Kb b.toWord).flatten)
    (hdenom : b.toWord.length = a.toWord.length)
    (hmaxA : IsMaximalRankOccurrence n r A L (uLeft ++ uRight) R)
    (hmaxB : IsMaximalRankOccurrence n r B L uLeft [])
    (hmaxC : IsMaximalRankOccurrence n r C [] uRight R)
    (hleftLong : (47 : ℚ) * a.toWord.length ≤ uLeft.length)
    (hrightLong : (47 : ℚ) * b.toWord.length ≤ uRight.length)
    (honly : ∀ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
        47 (by norm_num)).toFinset,
      B.toWord.length ≤ p.1.1.length + p.1.2.1.length →
      p.1.1.length ≤ B.toWord.length → p = ((L, uLeft ++ uRight, R), a)) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) +
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr C
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) := by
  classical
  let family (D : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr D 47 (by norm_num)).toFinset
  let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length
  let before (D : FreeGroup (Fin m)) :=
    ((family D).filter (fun p => p.1.1.length + p.1.2.1.length < B.toWord.length)).sum weight
  let after (D : FreeGroup (Fin m)) :=
    ((family D).filter (fun p => p.1.2.1.length + p.1.2.2.length < C.toWord.length)).sum weight
  let middle (D : FreeGroup (Fin m)) (P S : List (Fin m × Bool)) :=
    (family D).filter (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
      p.1.1.length ≤ P.length)
  have hw : A.toWord = B.toWord ++ [] ++ C.toWord := by
    simp only [hwordB, hwordC, List.append_nil, List.append_assoc, hwordA]
  have hpartA := occurrence_sum_eq_interior_add_affected_at_least n r (by omega) hr
    47 (by norm_num) A B.toWord [] C.toWord hw
  have hpartB := occurrence_sum_eq_interior_add_affected_at_least n r (by omega) hr
    47 (by norm_num) B B.toWord [] [] (by simp)
  have hpartC := occurrence_sum_eq_interior_add_affected_at_least n r (by omega) hr
    47 (by norm_num) C [] [] C.toWord (by simp)
  have hbefore := prefix_interior_occurrence_sum_eq_at_least m n hm hn hbound r hr hprev
    47 (by norm_num) A B B.toWord C.toWord [] (by simpa using hw) (by simp)
  have hafter := suffix_interior_occurrence_sum_eq_at_least m n hm hn hbound r hr hprev
    47 (by norm_num) A C B.toWord [] C.toWord (by simpa using hw) (by simp)
  have hwholeLong : (47 : ℚ) * a.toWord.length ≤ (uLeft ++ uRight).length := by
    simp only [List.length_append, Nat.cast_add]
    exact hleftLong.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hsingle : middle A B.toWord C.toWord = {((L, uLeft ++ uRight, R), a)} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨(finite_maximal_rank_occurrences_at_least n r (by omega) hr A
        47 (by norm_num)).mem_toFinset.mpr ⟨hmaxA, ha, Ka, hwhole, hwholeLong⟩, ?_⟩
      simp only [hwordB, List.length_append]
      omega
    · intro p hp
      obtain ⟨hp, hpos⟩ := Finset.mem_filter.mp hp
      exact honly p hp hpos.1 hpos.2
  have hmiddleA : (middle A B.toWord C.toWord).sum weight =
      ((uLeft.length : ℚ) + uRight.length) / a.toWord.length := by
    rw [hsingle, Finset.sum_singleton]
    simp only [List.length_append, Nat.cast_add]
  have hmiddleB : (uLeft.length : ℚ) / a.toWord.length ≤
      (middle B B.toWord []).sum weight := by
    apply Finset.single_le_sum (s := middle B B.toWord []) (f := weight) (a := ((L, uLeft, []), a))
      (fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    apply Finset.mem_filter.mpr
    refine ⟨(finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      47 (by norm_num)).mem_toFinset.mpr ⟨hmaxB, ha, Ka, hleft, hleftLong⟩, ?_⟩
    simp only [hwordB, List.length_append]
    omega
  have hmiddleC : (uRight.length : ℚ) / a.toWord.length ≤
      (middle C [] C.toWord).sum weight := by
    rw [← hdenom]
    apply Finset.single_le_sum (s := middle C [] C.toWord) (f := weight) (a := (([], uRight, R), b))
      (fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    apply Finset.mem_filter.mpr
    refine ⟨(finite_maximal_rank_occurrences_at_least n r (by omega) hr C
      47 (by norm_num)).mem_toFinset.mpr ⟨hmaxC, hb, Kb, hright, hrightLong⟩, ?_⟩
    simp only [List.length_nil]
    omega
  change (family A).sum weight = before A + after A +
    (middle A B.toWord C.toWord).sum weight at hpartA
  have hpartB' : (family B).sum weight = before B +
      (middle B B.toWord []).sum weight := by
    simpa only [List.length_nil, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty,
      add_zero] using hpartB
  have hpartC' : (family C).sum weight = after C +
      (middle C [] C.toWord).sum weight := by
    simpa only [family, weight, after, middle, List.length_nil, Nat.not_lt_zero,
      Finset.filter_false, Finset.sum_empty, zero_add] using hpartC
  change before A = before B at hbefore
  change after A = after C at hafter
  change (family A).sum weight ≤ (family B).sum weight + (family C).sum weight
  rw [hpartA, hpartB', hpartC', hbefore, hafter, hmiddleA, add_div]
  calc
    _ ≤ before B + after C + ((middle B B.toWord []).sum weight +
        (middle C [] C.toWord).sum weight) :=
      add_le_add (le_refl _) (add_le_add hmiddleB hmiddleC)
    _ = _ := by ac_rfl

/-- The two actual word pieces at a cut forty-seven periods from both
ends of one maximal occurrence dominate the ambient cost. This derives
the clipped maximal marks and the singleton crossing family explicitly. -/
theorem rank_occurrence_cost_le_two_piece_cost_of_deep_cut (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C a : FreeGroup (Fin m)) (L uLeft uRight R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L (uLeft ++ uRight) R)
    (hwordB : B.toWord = L ++ uLeft) (hwordC : C.toWord = uRight ++ R)
    (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : uLeft ++ uRight <+: (List.replicate K a.toWord).flatten)
    (hleftLong : 47 * a.toWord.length ≤ uLeft.length)
    (hrightLong : 47 * a.toWord.length ≤ uRight.length) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) +
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr C
      47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) := by
  have hleft := (List.prefix_append uLeft uRight).trans hu
  have hmaxB := hmax.long_prefix_at_word_end m n hm hn hbound r hr hprev
    A B a L (uLeft ++ uRight) R uLeft K ha hu (List.prefix_append _ _)
      (by omega) hwordB
  obtain ⟨c, J, hc, hclen, hInv⟩ := exists_inverse_rank_fractional_prefix
    m n hm hn hbound r hr hprev a ha (uLeft ++ uRight) K hu
  have hmaxInv := hmax.inv m n hm hn hbound r hprev
  have hmaxCInv := hmaxInv.long_prefix_at_word_end m n hm hn hbound r hr hprev
    A⁻¹ C⁻¹ c (FreeGroup.invRev R) (FreeGroup.invRev (uLeft ++ uRight))
      (FreeGroup.invRev L) (FreeGroup.invRev uRight) J hc hInv
      (by simpa only [FreeGroup.invRev_append] using
        List.prefix_append (FreeGroup.invRev uRight) (FreeGroup.invRev uLeft))
      (by simp only [FreeGroup.invRev_length, hclen]; omega)
      (by simp only [FreeGroup.toWord_inv, hwordC, FreeGroup.invRev_append])
  have hmaxC : IsMaximalRankOccurrence n r C [] uRight R := by
    simpa only [inv_inv, FreeGroup.invRev_invRev, FreeGroup.invRev_empty] using
      hmaxCInv.inv m n hm hn hbound r hprev
  obtain ⟨b, M, hb, hblen, hRight⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev a ha uRight K
      (List.infix_append_right.trans hu.isInfix)
  apply rank_occurrence_cost_le_two_piece_cost_of_single_cut_mark
    m n hm hn hbound r hr hprev A B C a b L uLeft uRight R
      (by simpa only [List.append_assoc] using
        ((isMaximalRankOccurrence_iff n r A L (uLeft ++ uRight) R).mp hmax).2.1)
      hwordB hwordC ha hb K M hu hleft hRight hblen hmax hmaxB hmaxC
      (by exact_mod_cast hleftLong) (by rw [hblen]; exact_mod_cast hrightLong)
  intro p hp hBefore hAfter
  apply rank_cut_meeting_mark_eq_of_deep_designated_mark
    m n hm hn hbound r hr hprev A a L (uLeft ++ uRight) R B.toWord.length K
      hmax ha hu
      (by rw [hwordB, List.length_append]; omega)
      (by rw [hwordB, List.length_append, List.length_append]; omega)
      p hp hBefore hAfter

end BurnsideX.Proof
