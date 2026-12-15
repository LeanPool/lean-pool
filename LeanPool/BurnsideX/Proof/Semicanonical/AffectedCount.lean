/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Cost
public import LeanPool.BurnsideX.Proof.Turns.CutFamilies
public import LeanPool.BurnsideX.Proof.Turns.OutsideTraces

/-! # At most two counted boundary occurrences for a 46-free middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- After removing the two strict outside interiors, at most two counted
maximal occurrences remain when the changed middle excludes rank-r 46th
powers. Boundary equality and an empty changed word are included. -/
theorem at_most_two_affected_occurrences_of_power_free_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P Q R : List (Fin m × Bool))
    (hword : A.toWord = P ++ Q ++ R)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q) :
    ((finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78 (by norm_num)).toFinset.filter
      (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + Q.length)).card ≤ 2 := by
  classical
  let s := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
      (by norm_num)).toFinset.filter
    (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + Q.length)
  let left := s.filter (fun p => p.1.1.length + 16 * p.2.toWord.length ≤ P.length)
  let right := s.filter (fun p => P.length + Q.length + 16 * p.2.toWord.length ≤
    p.1.1.length + p.1.2.1.length)
  have hleftSub : ∀ p ∈ left,
      IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
      ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        p.1.1.length + 16 * p.2.toWord.length ≤ P.length ∧
          P.length ≤ p.1.1.length + p.1.2.1.length := by
    intro p hp
    obtain ⟨hs, htrace⟩ := Finset.mem_filter.mp hp
    obtain ⟨hdata, hpos⟩ := Finset.mem_filter.mp hs
    obtain ⟨hmax, ha, K, hperiod, _⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
          (by norm_num)).mem_toFinset.mp hdata
    exact ⟨hmax, ha, K, hperiod, htrace, hpos.1⟩
  have hrightSub : ∀ p ∈ right,
      IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
      ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        P.length + Q.length + 16 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length ∧
          p.1.1.length ≤ P.length + Q.length := by
    intro p hp
    obtain ⟨hs, htrace⟩ := Finset.mem_filter.mp hp
    obtain ⟨hdata, hpos⟩ := Finset.mem_filter.mp hs
    obtain ⟨hmax, ha, K, hperiod, _⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
          (by norm_num)).mem_toFinset.mp hdata
    exact ⟨hmax, ha, K, hperiod, htrace, hpos.2⟩
  have hleftCard : left.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact (long_prefix_cut_family_subsingleton m n hm hn hbound r hprev A P.length)
      (hleftSub p hp) (hleftSub q hq)
  have hrightCard : right.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact (long_suffix_cut_family_subsingleton m n hm hn hbound r hprev A (P.length + Q.length))
      (hrightSub p hp) (hrightSub q hq)
  have hcover : s ⊆ left ∪ right := by
    intro p hp
    obtain ⟨hdata, hpos⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmax, ha, K, hperiod, hmeasure⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
          (by norm_num)).mem_toFinset.mp hdata
    have hcounted : 78 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast hmeasure
    have hw := ((isMaximalRankOccurrence_iff n r A p.1.1 p.1.2.1 p.1.2.2).mp hmax).2.1
    have htrace := free_middle_occurrence_has_boundary_trace m n hm hn hbound r hr hprev
      p.2 ha K A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R hperiod hw hword hcounted hpos.1 hpos.2 hfree
    rcases htrace with htrace | htrace
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, htrace⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, htrace⟩))
  change s.card ≤ 2
  calc
    s.card ≤ (left ∪ right).card := Finset.card_le_card hcover
    _ ≤ left.card + right.card := Finset.card_union_le left right
    _ ≤ 2 := by omega

end BurnsideX.Proof
