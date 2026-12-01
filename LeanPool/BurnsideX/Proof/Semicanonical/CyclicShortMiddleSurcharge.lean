/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CutCrossingBudget
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Threshold-47 charges meeting a sixteen-power-free middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At most four counted occurrences meet the open middle: each crosses
one of its two cuts. Each has less than sixteen periods inside the middle
and two residual charges below forty-seven, for a total below 440. -/
theorem short_middle_cyclic_boundary_surcharge_lt_440 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P Q R : List (Fin m × Bool))
    (hword : A.toWord = P ++ Q ++ R)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 16 b.toWord).flatten <:+: Q)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (hpos : ∀ p ∈ s, P.length < p.1.1.length + p.1.2.1.length ∧
      p.1.1.length < P.length + Q.length)
    (cx cz : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) → ℚ)
    (hcharges : ∀ p ∈ s, cx p < 47 ∧ cz p < 47) :
    s.sum (fun p => cx p +
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length + cz p) < 440 := by
  classical
  let family := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
    (by norm_num)).toFinset
  let left := family.filter (fun p => p.1.1.length < P.length ∧
    P.length < p.1.1.length + p.1.2.1.length)
  let right := family.filter (fun p => p.1.1.length < P.length + Q.length ∧
    P.length + Q.length < p.1.1.length + p.1.2.1.length)
  have hshort (p) (hp : p ∈ s) :
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length < 16 * p.2.toWord.length := by
    obtain ⟨hmax, hb, K, hperiod, _⟩ := hdata p hp
    exact rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
      p.2 hb K 16 (by omega) A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R
      ((isMaximalRankOccurrence_iff n r A p.1.1 p.1.2.1 p.1.2.2).mp hmax).2.1
      hword hperiod hfree
  have hsubset : s ⊆ left ∪ right := by
    intro p hp
    have hfamily : p ∈ family :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
        (by norm_num)).mem_toFinset.mpr (hdata p hp)
    have hposition := hpos p hp
    by_cases hleft : p.1.1.length < P.length
    · exact Finset.mem_union_left right (Finset.mem_filter.mpr ⟨hfamily, hleft, hposition.1⟩)
    · apply Finset.mem_union_right left
      apply Finset.mem_filter.mpr
      refine ⟨hfamily, hposition.2, ?_⟩
      have h47 : 47 * p.2.toWord.length ≤ p.1.2.1.length := by
        exact_mod_cast (hdata p hp).2.2.choose_spec.2
      have h16 := hshort p hp
      omega
  have hcard : s.card ≤ 4 := by
    have hl : left.card ≤ 2 := maximal_long_occurrences_crossing_card_le_two
      m n hm hn hbound r hr hprev A P.length
    have hright : right.card ≤ 2 := maximal_long_occurrences_crossing_card_le_two
      m n hm hn hbound r hr hprev A (P.length + Q.length)
    exact (Finset.card_le_card hsubset).trans
      ((Finset.card_union_le left right).trans (by omega))
  have hcharge (p) (hp : p ∈ s) : cx p +
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length + cz p < 110 := by
    have hpositive : (0 : ℚ) < p.2.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h)))
    have hmiddle :
        ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
          max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length < 16 := by
      apply (div_lt_iff₀ hpositive).mpr
      exact_mod_cast hshort p hp
    have h := add_lt_add (add_lt_add (hcharges p hp).1 hmiddle) (hcharges p hp).2
    norm_num at h ⊢
    exact h
  by_cases hs : s.Nonempty
  · calc
      _ < s.sum (fun _ => (110 : ℚ)) := Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (s.card : ℚ) * 110 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * 110 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 440 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

/-- Touching or outside occurrences contribute no positive residual.
Restrict the sum to the open middle before using the four-crossing bound. -/
theorem closed_short_middle_cyclic_boundary_surcharge_lt_440 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P Q R : List (Fin m × Bool))
    (hword : A.toWord = P ++ Q ++ R)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 16 b.toWord).flatten <:+: Q)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (cx cz : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) → ℚ)
    (hcharges : ∀ p ∈ s, cx p < 47 ∧ cz p < 47)
    (houtside : ∀ p ∈ s,
      p.1.1.length + p.1.2.1.length ≤ P.length ∨ P.length + Q.length ≤ p.1.1.length →
        cx p + ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
          max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length + cz p ≤ 0) :
    s.sum (fun p => cx p +
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length + cz p) < 440 := by
  classical
  let inside := s.filter (fun p => P.length < p.1.1.length + p.1.2.1.length ∧
    p.1.1.length < P.length + Q.length)
  let charge := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => cx p +
        ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
          max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length + cz p
  have hinside := short_middle_cyclic_boundary_surcharge_lt_440 m n hm hn hbound r hr
    hprev A P Q R hword hfree inside
    (fun p hp => hdata p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2) cx cz
    (fun p hp => hcharges p (Finset.mem_filter.mp hp).1)
  have hle : s.sum charge ≤ inside.sum charge := by
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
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
  exact hle.trans_lt hinside

end BurnsideX.Proof
