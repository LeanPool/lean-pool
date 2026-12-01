/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.FractionalIntervalIntersectionMass
public import LeanPool.BurnsideX.Proof.Semicanonical.FreeIntervalIntersectionMass
public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicBoundaryTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.ThresholdCostPartition
public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementSmoothingPeriod
public import LeanPool.BurnsideX.Proof.Turns.NearOutputCuts
public import Mathlib.Tactic.Linarith

/-! # The exact original-138 short-turn surcharge of 418 -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem sum_lt_ninetyfour_of_card_le_two {α : Type*}
    (s : Finset α) (f : α → ℚ) (hcard : s.card ≤ 2)
    (hf : ∀ p ∈ s, f p < 47) : s.sum f < 94 := by
  classical
  by_cases hs : s.Nonempty
  · calc
      _ < ∑ _p ∈ s, (47 : ℚ) := Finset.sum_lt_sum_of_nonempty hs hf
      _ = (s.card : ℚ) * 47 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * 47 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 94 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

/-- The two actual outside residual sums cost less than188. A row crossing
both cuts is included once in each corresponding sum, without imposing a
false one-spanning-row hypothesis. Noncrossing residuals are nonpositive. -/
theorem rank_two_cut_residual_sum_lt_188 (m n : ℕ)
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
    (s.sum cx) + s.sum cz < 188 := by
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
  have hLeftBound := sum_lt_ninetyfour_of_card_le_two left cx hleftCard
    (fun p hp => (hcharges p (hleftSub hp)).1)
  have hRightBound := sum_lt_ninetyfour_of_card_le_two right cz hrightCard
    (fun p hp => (hcharges p (hrightSub hp)).2.1)
  exact (add_le_add hLeftSum hRightSum).trans_lt (by
    simpa only [show (94 : ℚ) + 94 = 188 by norm_num] using add_lt_add hLeftBound hRightBound)

/-- The actual changed interval has two free caps and only one fractional
piece. The ORIGINAL raw bound138 gives170 for that piece, hence230 total.
This bounds positioned mass, rather than whole crossing occurrences. -/
theorem short_turn_changed_interval_mass_le_230 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B : FreeGroup (Fin m)) (P capLeft v capRight own R : List (Fin m × Bool))
    (hword : B.toWord = P ++ capLeft ++ v ++ capRight ++ own ++ R)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r B p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (hfree : ∀ F ∈ [capLeft, capRight], ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 138 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length)
      (P.length + (capLeft ++ v ++ capRight ++ own).length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) ≤ 230 := by
  classical
  have hFreeBound (F : List (Fin m × Bool)) (hF : F ∈ [capLeft, capRight])
      (L S : List (Fin m × Bool)) (hFS : B.toWord = L ++ F ++ S) :
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (L.length + F.length) -
        max p.1.1.length L.length : ℕ) : ℚ) / p.2.toWord.length) ≤ 30 :=
    (rank_free_interval_intersection_mass_lt_thirty m n hm hn hbound r hr hprev
      B L F S hFS (hfree F hF) s hdata).le
  have hFractionBound (F : List (Fin m × Bool)) (d : FreeGroup (Fin m)) (K : ℕ)
      (hd : d ^ n ∈ relators n r) (hF : F <:+: (List.replicate K d.toWord).flatten)
      (hShort : F.length < 138 * d.toWord.length)
      (L S : List (Fin m × Bool)) (hFS : B.toWord = L ++ F ++ S) :
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (L.length + F.length) -
        max p.1.1.length L.length : ℕ) : ℚ) / p.2.toWord.length) ≤ 170 := by
    have hdPos : (0 : ℚ) < d.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n r (by omega) hr d hd).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz)))
    have hmeasure : (F.length : ℚ) / d.toWord.length < 138 := by
      apply (div_lt_iff₀ hdPos).mpr
      exact_mod_cast hShort
    have hboundPiece : max ((F.length : ℚ) / d.toWord.length + 32) 64 ≤ 170 := by
      apply max_le
      · linarith only [hmeasure]
      · norm_num
    exact (rank_fractional_interval_intersection_mass_lt m n hm hn hbound r hr hprev
      B L F S hFS s hdata d hd K hF).le.trans hboundPiece
  rcases hExclusive with hEmpty | hEmpty
  · let pieces : List (List (Fin m × Bool) × ℚ) := [(capLeft, 30), (capRight, 30), (own, 170)]
    have hmass := occurrence_intersection_mass_le_piece_sum B s pieces (by
      intro w hw L S hFS
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hFreeBound capLeft (by simp) L S hFS
      · exact hFreeBound capRight (by simp) L S hFS
      · exact hFractionBound own b Kb hb hown
          (hownShort.trans_le (Nat.mul_le_mul_right _ (by omega : 30 ≤ 138))) L S hFS) P R (by
            simpa only [pieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil, hEmpty, List.nil_append, List.append_assoc] using hword)
    norm_num only [pieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.sum_cons, List.sum_nil] at hmass
    simpa only [hEmpty, List.append_nil, List.nil_append, List.append_assoc] using hmass
  · let pieces : List (List (Fin m × Bool) × ℚ) := [(capLeft, 30), (v, 170), (capRight, 30)]
    have hmass := occurrence_intersection_mass_le_piece_sum B s pieces (by
      intro w hw L S hFS
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hFreeBound capLeft (by simp) L S hFS
      · exact hFractionBound v a Ka ha hv hvShort L S hFS
      · exact hFreeBound capRight (by simp) L S hFS) P R (by
          simpa only [pieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, hEmpty, List.append_assoc] using hword)
    norm_num only [pieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.sum_cons, List.sum_nil] at hmass
    simpa only [hEmpty, List.append_nil, List.append_assoc] using hmass

theorem short_turn_tail_mass_le_200 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B : FreeGroup (Fin m)) (P v cap own R : List (Fin m × Bool))
    (hword : B.toWord = P ++ (v ++ cap ++ own) ++ R)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r B p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (hfree : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
      ¬(List.replicate 15 d.toWord).flatten <:+: cap)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 138 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length)
      (P.length + (v ++ cap ++ own).length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) ≤ 200 := by
  let letters := Fin m × Bool
  let mass (L F : List letters) :=
    ∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (L.length + F.length) -
        max p.1.1.length L.length : ℕ) : ℚ) / p.2.toWord.length
  have hForm (L S : List letters) (hLS : B.toWord = L ++ cap ++ S) : mass L cap ≤ 30 :=
    (rank_free_interval_intersection_mass_lt_thirty m n hm hn hbound r hr hprev
      B L cap S hLS hfree s hdata).le
  have hFrac (L F S : List letters) (d : FreeGroup (Fin m)) (K : ℕ)
      (hd : d ^ n ∈ relators n r) (hF : F <:+: (List.replicate K d.toWord).flatten)
      (hShort : F.length < 138 * d.toWord.length)
      (hFS : B.toWord = L ++ F ++ S) : mass L F ≤ 170 := by
    have hnPos := (Nat.zero_lt_succ 490).trans_le hbound
    have hdPos : (0 : ℚ) < d.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n r hnPos hr d hd).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz)))
    have hmeasure : (F.length : ℚ) / d.toWord.length ≤ 138 := by
      apply (div_le_iff₀ hdPos).mpr
      change (↑F.length : ℚ) ≤ (↑(138 : ℕ) : ℚ) * ↑d.toWord.length
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr hShort.le
    have hsum : (138 : ℚ) + 32 = 170 := by
      change ((138 : ℕ) : ℚ) + ↑(32 : ℕ) = ↑(170 : ℕ)
      rw [← Nat.cast_add]
    have hboundPiece : max ((F.length : ℚ) / d.toWord.length + 32) 64 ≤ 170 :=
      max_le ((add_le_add_left hmeasure 32).trans hsum.le)
        (Nat.cast_le.mpr (Nat.le_add_right 64 106))
    exact (rank_fractional_interval_intersection_mass_lt m n hm hn hbound r hr hprev
      B L F S hFS s hdata d hd K hF).le.trans hboundPiece
  have hsplit (L F G : List letters) : mass L (F ++ G) = mass L F + mass (L ++ F) G :=
    occurrence_intersection_mass_append L F G s
  change mass P (v ++ cap ++ own) ≤ 200
  rcases hExclusive with hEmpty | hEmpty
  · rw [hEmpty, List.nil_append] at hword ⊢
    have hcap := hForm P (own ++ R) (by simpa only [List.append_assoc] using hword)
    have htail := hFrac (P ++ cap) own R b Kb hb hown
      (hownShort.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right 30 108))) (by
        simpa only [List.append_assoc] using hword)
    rw [hsplit]
    exact (add_le_add hcap htail).trans (show (30 : ℚ) + 170 ≤ 200 by
      change ((30 : ℕ) : ℚ) + ↑(170 : ℕ) ≤ ↑(200 : ℕ)
      rw [← Nat.cast_add])
  · rw [hEmpty, List.append_nil] at hword ⊢
    have hcap := hForm (P ++ v) R (by simpa only [List.append_assoc] using hword)
    have htail := hFrac P v (cap ++ R) a Ka ha hv hvShort (by
      simpa only [List.append_assoc] using hword)
    rw [hsplit]
    exact (add_le_add htail hcap).trans (show (170 : ℚ) + 30 ≤ 200 by
      change ((170 : ℕ) : ℚ) + ↑(30 : ℕ) ≤ ↑(200 : ℕ)
      rw [← Nat.cast_add])


/-- The existing actual boundary transport spends the original source
occurrence. The two free caps and ORIGINAL138 fraction cost at most230
inside; the two residual sums cost less than188 outside. -/
theorem original_short_turn_cost_lt_add_418_of_actual_cuts (m n : ℕ)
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
      (p.1.2.1.length : ℚ) / p.2.toWord.length) + 418 := by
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
  have hMass : inside.sum middle ≤ 230 := short_turn_changed_interval_mass_le_230
    m n hm hn hbound r hr hprev B P capLeft v capRight own S hwordB inside hdata hfree
      c d hc hd Kc Kd hv hown hvShort hownShort hExclusive
  have hResidual := rank_two_cut_residual_sum_lt_188 m n hm hn hbound r hr hprev B
    P.length (P.length + Q.length) inside hdata (fun p hp => (Finset.mem_filter.mp hp).2)
      cx cz (fun p hp => hcharges p (hInsideSub hp))
  have hInside : inside.sum charge < 418 := by
    calc
      _ = inside.sum middle + (inside.sum cx + inside.sum cz) := by
        change (∑ p ∈ inside, (cx p + middle p + cz p)) = _
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc,
          add_left_comm (inside.sum cx) (inside.sum middle) (inside.sum cz)]
      _ < 230 + 188 := add_lt_add_of_le_of_lt hMass hResidual
      _ = 418 := by norm_num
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
  have hAffected : fresh.sum weight + (u.length : ℚ) / a.toWord.length < old.sum weight + 418 :=
    hbudget.trans_lt (add_lt_add_of_le_of_lt (le_refl _) (hFreshLe.trans_lt hInside))
  exact occurrence_sum_lt_of_affected_bound_at_least m n hm hn hbound r hr hprev 47 (by norm_num)
    A B P (D ++ u ++ E) Q S (by simpa only [List.append_assoc] using hwordA) hWordB
      ((u.length : ℚ) / a.toWord.length) 418 hAffected

/-- The actual original greedy turn has surcharge below418. Its source
and its raw bound138 are the supplied original mark throughout, including
the empty complement. No canonicality of an isolated period is inferred. -/
theorem original_large_short_turn_cost_lt_add_418 (m n : ℕ)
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
      (by omega) A 47 (by norm_num)).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) + 418 := by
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
    exact original_short_turn_cost_lt_add_418_of_actual_cuts m n hm hn hbound (r + 1) (by omega)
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
    exact original_short_turn_cost_lt_add_418_of_actual_cuts m n hm hn hbound (r + 1) (by omega)
      (fun i hi => hprev i (by omega)) A B P.toWord D u [] R
      capLeft.toWord v capRight.toWord own
      (by simpa only [← hL, List.append_nil, List.append_assoc] using hSourceWord)
      (by simpa only [← hOwnWord, List.append_assoc] using hOutput)
      (by simpa only [← hL, List.nil_append] using hmax) a ha K hu hcounted hFree c a hc ha J K
          hvFraction
      (hOwnInU.isInfix.trans hu.isInfix) hvShort hOwnShort (Or.inl hVEmpty)

end BurnsideX.Proof
