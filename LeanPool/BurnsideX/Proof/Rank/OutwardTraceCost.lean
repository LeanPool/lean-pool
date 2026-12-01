/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementTurnCost
public import LeanPool.BurnsideX.Proof.Word.RankAdjacent

/-! # Outward traces in the short-complement cost comparison

At either cut of a normalized turn, at most two counted occurrences cross the cut.
Only one of them can extend sixteen of its own periods toward the unchanged side.
This reduces the sum of the two outside charges from 188 to 126.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In a family of at most two charges, one may pay the full threshold and the
other pays at most the uniqueness threshold. Charges can be negative. -/
theorem sum_lt_add_of_at_most_one_large {α : Type*}
    (s : Finset α) (f : α → ℚ) (small large : ℚ)
    (hsmallPos : 0 ≤ small) (hgap : small < large) (hcard : s.card ≤ 2)
    (hbound : ∀ p ∈ s, f p < large)
    (hunique : ∀ p ∈ s, ∀ q ∈ s, small ≤ f p → small ≤ f q → p = q) :
    s.sum f < large + small := by
  classical
  have sum_le (t : Finset α) (ht : ∀ p ∈ t, f p ≤ small) :
      t.sum f ≤ (t.card : ℚ) * small := by
    calc
      t.sum f ≤ ∑ _ ∈ t, small := Finset.sum_le_sum ht
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  by_cases h : ∃ p ∈ s, small ≤ f p
  · obtain ⟨p, hp, hlarge⟩ := h
    have hsmall := sum_le (s.erase p) (by
      intro q hq
      obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
      exact le_of_not_ge (fun hqlarge => hne (hunique q hqs p hp hqlarge hlarge)))
    have hcardErase : (s.erase p).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hp]
      omega
    have hcardQ : ((s.erase p).card : ℚ) ≤ 1 := by exact_mod_cast hcardErase
    have he := mul_le_mul_of_nonneg_right hcardQ hsmallPos
    rw [← Finset.sum_erase_add s f hp]
    linarith only [hsmall, he, hbound p hp]
  · have hsmall := sum_le s (fun p hp => le_of_not_ge (fun hge => h ⟨p, hp, hge⟩))
    have hcardQ : (s.card : ℚ) ≤ 2 := by exact_mod_cast hcard
    have he := mul_le_mul_of_nonneg_right hcardQ hsmallPos
    linarith only [hsmall, he, hgap]

/-- At each boundary of a short turn only one residual charge can reach sixteen.
A second crossing occurrence contributes strictly less than sixteen on that side. -/
theorem rank_two_cut_residual_bounds_lt_63 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (leftCut rightCut : ℕ)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (hpos : ∀ p ∈ s, leftCut < p.1.1.length + p.1.2.1.length ∧ p.1.1.length < rightCut)
    (cx cz : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) → ℚ)
    (hcharges : ∀ p ∈ s, cx p < 47 ∧ cz p < 47 ∧
      cx p ≤ ((leftCut - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length ∧
      cz p ≤ ((p.1.1.length + p.1.2.1.length - rightCut : ℕ) : ℚ) / p.2.toWord.length) :
    s.sum cx < 63 ∧ s.sum cz < 63 := by
  classical
  let left := s.filter (fun p => p.1.1.length < leftCut ∧
    leftCut < p.1.1.length + p.1.2.1.length)
  let right := s.filter (fun p => p.1.1.length < rightCut ∧
    rightCut < p.1.1.length + p.1.2.1.length)
  have hleftSub : left ⊆ s := Finset.filter_subset _ _
  have hrightSub : right ⊆ s := Finset.filter_subset _ _
  have hleftCard : left.card ≤ 2 := by
    apply (Finset.card_le_card ?_).trans
      (maximal_long_occurrences_crossing_card_le_two m n hm hn hbound r hr hprev A leftCut)
    intro p hp
    obtain ⟨hp, hcross⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(finite_maximal_rank_occurrences_at_least n r (by omega)
      hr A 47 (by norm_num)).mem_toFinset.mpr (hdata p hp), hcross⟩
  have hrightCard : right.card ≤ 2 := by
    apply (Finset.card_le_card ?_).trans
      (maximal_long_occurrences_crossing_card_le_two m n hm hn hbound r hr hprev A rightCut)
    intro p hp
    obtain ⟨hp, hcross⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(finite_maximal_rank_occurrences_at_least n r (by omega)
      hr A 47 (by norm_num)).mem_toFinset.mpr (hdata p hp), hcross⟩
  have hLeftSum : s.sum cx ≤ left.sum cx := by
    apply Finset.sum_le_sum_of_subset_of_nonpos hleftSub
    intro p hp hnot
    have hfail : ¬(p.1.1.length < leftCut ∧ leftCut < p.1.1.length + p.1.2.1.length) := by
      intro hcross
      exact hnot (Finset.mem_filter.mpr ⟨hp, hcross⟩)
    have hposition := hpos p hp
    have hzero : leftCut - p.1.1.length = 0 := by omega
    simpa only [hzero, Nat.cast_zero, zero_div] using (hcharges p hp).2.2.1
  have hRightSum : s.sum cz ≤ right.sum cz := by
    apply Finset.sum_le_sum_of_subset_of_nonpos hrightSub
    intro p hp hnot
    have hfail : ¬(p.1.1.length < rightCut ∧ rightCut < p.1.1.length + p.1.2.1.length) := by
      intro hcross
      exact hnot (Finset.mem_filter.mpr ⟨hp, hcross⟩)
    have hposition := hpos p hp
    have hzero : p.1.1.length + p.1.2.1.length - rightCut = 0 := by omega
    simpa only [hzero, Nat.cast_zero, zero_div] using (hcharges p hp).2.2.2
  have hperiodPos (p) (hp : p ∈ s) : (0 : ℚ) < p.2.toWord.length :=
    Nat.cast_pos.mpr (List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz)))
  have hLeftLong (p) (hp : p ∈ left) (hlarge : 16 ≤ cx p) :
      p.1.1.length + 16 * p.2.toWord.length ≤ leftCut := by
    have hsize := (le_div_iff₀ (hperiodPos p (hleftSub hp))).mp
      (hlarge.trans (hcharges p (hleftSub hp)).2.2.1)
    have hnat : 16 * p.2.toWord.length ≤ leftCut - p.1.1.length := by exact_mod_cast hsize
    have hcross := (Finset.mem_filter.mp hp).2
    omega
  have hRightLong (p) (hp : p ∈ right) (hlarge : 16 ≤ cz p) :
      rightCut + 16 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length := by
    have hsize := (le_div_iff₀ (hperiodPos p (hrightSub hp))).mp
      (hlarge.trans (hcharges p (hrightSub hp)).2.2.2)
    have hnat : 16 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length - rightCut := by
      exact_mod_cast hsize
    have hcross := (Finset.mem_filter.mp hp).2
    omega
  have hLeftBound := sum_lt_add_of_at_most_one_large left cx 16 47 (by norm_num) (by norm_num)
      hleftCard
    (fun p hp => (hcharges p (hleftSub hp)).1) (by
      intro p hp q hq hlp hlq
      obtain ⟨hmp, hap, K, hup, _⟩ := hdata p (hleftSub hp)
      obtain ⟨hmq, haq, J, huq, _⟩ := hdata q (hleftSub hq)
      apply long_prefix_cut_family_subsingleton m n hm hn hbound r hprev A leftCut
      · exact ⟨hmp, hap, K, hup, hLeftLong p hp hlp, (Finset.mem_filter.mp hp).2.2.le⟩
      · exact ⟨hmq, haq, J, huq, hLeftLong q hq hlq, (Finset.mem_filter.mp hq).2.2.le⟩)
  have hRightBound := sum_lt_add_of_at_most_one_large right cz 16 47 (by norm_num) (by norm_num)
      hrightCard
    (fun p hp => (hcharges p (hrightSub hp)).2.1) (by
      intro p hp q hq hlp hlq
      obtain ⟨hmp, hap, K, hup, _⟩ := hdata p (hrightSub hp)
      obtain ⟨hmq, haq, J, huq, _⟩ := hdata q (hrightSub hq)
      apply long_suffix_cut_family_subsingleton m n hm hn hbound r hprev A rightCut
      · exact ⟨hmp, hap, K, hup, hRightLong p hp hlp, (Finset.mem_filter.mp hp).2.1.le⟩
      · exact ⟨hmq, haq, J, huq, hRightLong q hq hlq, (Finset.mem_filter.mp hq).2.1.le⟩)
  have h63 : (47 : ℚ) + 16 = 63 := by
    change ((47 : ℕ) : ℚ) + ↑(16 : ℕ) = ↑(63 : ℕ)
    rw [← Nat.cast_add]
  exact ⟨hLeftSum.trans_lt (h63 ▸ hLeftBound), hRightSum.trans_lt (h63 ▸ hRightBound)⟩

/-- Pair the left residual with the adjacent free cap, obtaining 78 there,
then 200 on the remaining interval and less than 63 on the right. -/
theorem original_short_turn_cost_lt_add_341_of_actual_cuts (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (P D u E S capLeft v capRight own : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ D ++ u ++ E ++ S)
    (hwordB : B.toWord = P ++ capLeft ++ v ++ capRight ++ own ++ S)
    (hturned : IsMaximalRankOccurrence n r A (P ++ D) u (E ++ S))
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hcounted : (47 : ℚ) * a.toWord.length ≤ u.length)
    (hfree : ∀ F ∈ [capLeft, capRight], ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: F)
    (c d : FreeGroup (Fin m))
    (hc : c ^ n ∈ relators n r) (hd : d ^ n ∈ relators n r) (Kc Kd : ℕ)
    (hv : v <:+: (List.replicate Kc c.toWord).flatten)
    (hown : own <:+: (List.replicate Kd d.toWord).flatten)
    (hvShort : v.length < 138 * c.toWord.length)
    (hownShort : own.length < 30 * d.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 47 (by norm_num)).toFinset,
      (p.1.2.1.length : ℚ) / p.2.toWord.length) + (u.length : ℚ) / a.toWord.length <
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47 (by norm_num)).toFinset,
      (p.1.2.1.length : ℚ) / p.2.toWord.length) + 341 := by
  classical
  let Q := capLeft ++ v ++ capRight ++ own
  let family (C : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C 47 (by norm_num)).toFinset
  let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length
  let old := (family A).filter (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
    p.1.1.length ≤ P.length + (D ++ u ++ E).length)
  let fresh := (family B).filter (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
    p.1.1.length ≤ P.length + Q.length)
  have hWordB : B.toWord = P ++ Q ++ S := by simpa only [Q, List.append_assoc] using hwordB
  obtain ⟨cx, cz, hcharges, houtside, hbudget⟩ := exists_cyclic_boundary_transport_budget
    m n hm hn hbound r hr hprev A B P D u E S Q hwordA hWordB hturned a ha K hu hcounted
    fresh (fun _ hp => hp)
  let inside := fresh.filter (fun p => P.length < p.1.1.length + p.1.2.1.length ∧
    p.1.1.length < P.length + Q.length)
  have hInsideSub : inside ⊆ fresh := Finset.filter_subset _ _
  have hdata (p) (hp : p ∈ inside) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 47 (by norm_num)).mem_toFinset.mp
      (Finset.mem_filter.mp (hInsideSub hp)).1
  let middle := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m) =>
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length
  let charge := fun p => cx p + middle p + cz p
  have hResidual := rank_two_cut_residual_bounds_lt_63 m n hm hn hbound r hr hprev B
    P.length (P.length + Q.length) inside hdata (fun p hp => (Finset.mem_filter.mp hp).2)
    cx cz (fun p hp => hcharges p (hInsideSub hp))
  let tail := v ++ capRight ++ own
  let leftMass := ∑ p ∈ inside,
    (↑(Burnside495.intersection p.1.1.length (p.1.1.length + p.1.2.1.length)
      P.length (P.length + capLeft.length)) : ℚ) / p.2.toWord.length
  let tailMass := ∑ p ∈ inside,
    ((min (p.1.1.length + p.1.2.1.length) ((P ++ capLeft).length + tail.length) -
      max p.1.1.length (P ++ capLeft).length : ℕ) : ℚ) / p.2.toWord.length
  have hMSplit : inside.sum middle = leftMass + tailMass := by
    dsimp only [middle, leftMass, tailMass, Burnside495.intersection, Q, tail]
    simpa only [List.append_assoc] using
      occurrence_intersection_mass_append P capLeft (v ++ capRight ++ own) inside
  have hLeftCap : inside.sum cx + leftMass ≤ 78 := by
    by_cases hcEmpty : capLeft = []
    · have hZero : leftMass = 0 := by
        dsimp only [leftMass, Burnside495.intersection]
        simp only [hcEmpty, List.length_nil, Nat.add_zero,
          Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (le_max_right _ _)),
          Nat.cast_zero, zero_div, Finset.sum_const_zero]
      rw [hZero, add_zero]
      exact hResidual.1.le.trans (Nat.cast_le.mpr (Nat.le_add_right 63 15))
    · exact rank_left_cap_residual_mass_le_78 hm hn hbound hr hprev B inside hdata
        P capLeft (tail ++ S) (by simpa only [Q, tail, List.append_assoc] using hWordB)
        hcEmpty (hfree capLeft List.mem_cons_self) cx
        (fun p hp => ⟨(hcharges p (hInsideSub hp)).1.le, (hcharges p (hInsideSub hp)).2.2.1⟩)
        (fun p hp => (Finset.mem_filter.mp hp).2.1)
  have hTail : tailMass ≤ 200 := short_turn_tail_mass_le_200 m n hm hn hbound r hr hprev
    B (P ++ capLeft) v capRight own S
    (by simpa only [Q, List.append_assoc] using hWordB) inside hdata
    (hfree capRight (List.mem_cons_of_mem _ List.mem_cons_self))
    c d hc hd Kc Kd hv hown hvShort hownShort hExclusive
  have hInside : inside.sum charge < 341 := by
    calc
      _ = (inside.sum cx + leftMass) + tailMass + inside.sum cz := by
        change (∑ p ∈ inside, (cx p + middle p + cz p)) = _
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hMSplit, ← add_assoc (inside.sum cx)]
      _ < (78 + 200 : ℚ) + 63 := add_lt_add_of_le_of_lt (add_le_add hLeftCap hTail) hResidual.2
      _ = 341 := by
        change ((78 : ℕ) : ℚ) + ↑(200 : ℕ) + ↑(63 : ℕ) = ↑(341 : ℕ)
        rw [← Nat.cast_add, ← Nat.cast_add]
  have hFreshLe : fresh.sum charge ≤ inside.sum charge := by
    apply Finset.sum_le_sum_of_subset_of_nonpos hInsideSub
    intro p hp hnot
    apply houtside p hp
    by_cases hbefore : p.1.1.length + p.1.2.1.length ≤ P.length
    · exact Or.inl hbefore
    · right
      have hfail : ¬(P.length < p.1.1.length + p.1.2.1.length ∧
          p.1.1.length < P.length + Q.length) := by
        intro hboth
        exact hnot (Finset.mem_filter.mpr ⟨hp, hboth⟩)
      omega
  have hAffected : fresh.sum weight + (u.length : ℚ) / a.toWord.length < old.sum weight + 341 :=
    hbudget.trans_lt (add_lt_add_of_le_of_lt (le_refl _) (hFreshLe.trans_lt hInside))
  exact occurrence_sum_lt_of_affected_bound_at_least m n hm hn hbound r hr hprev 47 (by norm_num)
    A B P (D ++ u ++ E) Q S (by simpa only [List.append_assoc] using hwordA) hWordB
      ((u.length : ℚ) / a.toWord.length) 341 hAffected

/-- The greedy turn on an original occurrence of measure greater than `n − 138`
has surcharge strictly below 341. This includes the empty complement. -/
theorem original_large_short_turn_cost_lt_add_341 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlarge : ((n : ℚ) - 138) * a.toWord.length < (u.length : ℚ))
    (hupper : u.length < (n + 15) * a.toWord.length)
    (hValue : B = rankCanonicalForm n r
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
      (by omega) B 47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) +
        (u.length : ℚ) / a.toWord.length <
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
      (by omega) A 47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + 341 := by
  have hRoot := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) a ha
  have hane : a.toWord ≠ [] := fun hz => hRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have haPos : 0 < a.toWord.length := List.length_pos_iff.mpr hane
  have hcounted : (47 : ℚ) * a.toWord.length ≤ u.length := by
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    have hcoef : (47 : ℚ) ≤ (n : ℚ) - 138 := by linarith only [hnQ]
    exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hlarge.le
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ := PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  have hlen : u.length = k * a.toWord.length + b.length := by
    rw [hdecomp, List.length_append, PowerRemainder.length_flatten_replicate]
  have hk : 15 ≤ k := by
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ 15 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have h47 : 47 * a.toWord.length ≤ u.length := by exact_mod_cast hcounted
    omega
  let raw := (a ^ n)⁻¹ * FreeGroup.mk u
  have hRawShort : raw.toWord.length < 138 * a.toWord.length :=
    greedy_raw_complement_length_lt_138 (by omega) a hRoot.2 hane u K hu hlarge hupper
  obtain ⟨P, capLeft, capRight, v, tail, hP, hTail, hTailLength, hOutput,
    hLeftFree, hRightFree, hvRaw, hCases⟩ := exists_actual_near_turn_output_cuts
      m n hm hn hbound r hprev A B a raw hA L u R b hmax ha k hb hbshort hk hdecomp rfl hValue
  have hRawPeriod : ∃ c : FreeGroup (Fin m), ∃ J : ℕ,
      c ^ n ∈ relators n (r + 1) ∧ c.toWord.length = a.toWord.length ∧
      raw.toWord <+: (List.replicate J c.toWord).flatten := by
    by_cases hNegative : u.length ≤ n * a.toWord.length
    · refine ⟨a⁻¹, n, ?_, ?_, ?_⟩
      · simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega)
          (fun i hi => hprev i (by omega)) (a ^ n) ha
      · simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
      · exact (complement_prefix_and_length a hRoot.2 n u K hu hNegative raw rfl).1
    · obtain ⟨J, hperiod, _, _⟩ := positive_complement_word_prefix_and_deletion a hRoot.2 hane
        n K u hu (by omega) raw rfl
      exact ⟨a, J, ha, rfl, hperiod⟩
  obtain ⟨c, J, hc, hcLength, hRawFraction⟩ := hRawPeriod
  have hvFraction : v <:+: (List.replicate J c.toWord).flatten := hvRaw.trans hRawFraction.isInfix
  have hvShort : v.length < 138 * c.toWord.length := by
    rw [hcLength]
    exact hvRaw.length_le.trans_lt hRawShort
  have hNoFifteen (F : FreeGroup (Fin m)) (hF : IsPowerFreeModulo n r 15 F) :
      ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 d.toWord).flatten <:+: F.toWord :=
    not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega) F
      (by simpa only [Nat.add_sub_cancel] using hF) F.toWord (List.infix_refl _)
  have hFree : ∀ F ∈ [capLeft.toWord, capRight.toWord],
      ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 15 d.toWord).flatten <:+: F := by
    intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact hNoFifteen capLeft hLeftFree
    · exact hNoFifteen capRight hRightFree
  obtain ⟨D, hL⟩ := hP
  have hSourceWord := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmax).2.1
  by_cases hTailSmall : tail.length ≤ R.length
  · have hTailInR : tail <:+ R := List.suffix_of_suffix_length_le hTail (List.suffix_append u R)
      hTailSmall
    obtain ⟨E, hR⟩ := hTailInR
    exact original_short_turn_cost_lt_add_341_of_actual_cuts m n hm hn hbound (r + 1) (by omega)
      (fun i hi => hprev i (by omega)) A B P.toWord D u E tail
      capLeft.toWord v capRight.toWord []
      (by simpa only [← hL, ← hR, List.append_assoc] using hSourceWord)
      (by simpa only [List.append_nil, List.append_assoc] using hOutput)
      (by simpa only [← hL, ← hR] using hmax) a ha K hu hcounted hFree c a hc ha J K hvFraction
      List.nil_infix hvShort (by simp only [List.length_nil]; omega) (Or.inr rfl)
  · have hRInTail : R <:+ tail := List.suffix_of_suffix_length_le
      (List.suffix_append u R) hTail (by omega)
    obtain ⟨own, hOwnWord⟩ := hRInTail
    obtain ⟨initial, hTailWord⟩ := hTail
    have hOwnInU : own <:+ u := by
      refine ⟨initial, ?_⟩
      apply List.append_cancel_right (bs := R)
      simpa only [← hOwnWord, List.append_assoc] using hTailWord
    have hOwnShort : own.length < 30 * a.toWord.length := by
      have hlenOwn := congrArg List.length hOwnWord
      simp only [List.length_append] at hlenOwn
      omega
    have hVEmpty : v = [] := by
      rcases hCases with hEmpty | hPositive | hNegative
      · exact hEmpty
      · have hlenTail := congrArg List.length hPositive.2.1
        omega
      · obtain ⟨d₁, d₂, e₁, e₂, _hD, _hE, _hLeft, hRight, _hRaw, _hSize⟩ := hNegative
        have hlenTail := congrArg List.length hRight
        simp only [List.length_append] at hlenTail
        omega
    exact original_short_turn_cost_lt_add_341_of_actual_cuts m n hm hn hbound (r + 1) (by omega)
      (fun i hi => hprev i (by omega)) A B P.toWord D u [] R
      capLeft.toWord v capRight.toWord own
      (by simpa only [← hL, List.append_nil, List.append_assoc] using hSourceWord)
      (by simpa only [← hOwnWord, List.append_assoc] using hOutput)
      (by simpa only [← hL, List.nil_append] using hmax) a ha K hu hcounted hFree c a hc ha J K
          hvFraction
      (hOwnInU.isInfix.trans hu.isInfix) hvShort hOwnShort (Or.inl hVEmpty)

end BurnsideX.Proof
