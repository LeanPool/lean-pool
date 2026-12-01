/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AffectedCount
public import LeanPool.BurnsideX.ART.Semicanonical.BoundaryBudget

/-! # Actual boundary surcharges for a 46-free replacement middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- For actual counted maximal occurrences meeting a 46-free middle,
discarding credited outside traces leaves total surcharge less than 280.
The two supplied charges are bounded by their actual outside trace measures
and are each strictly below 78. No occurrence transport is assumed here. -/
theorem free_middle_boundary_surcharge_lt (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P Q R : List (Fin m × Bool))
    (hword : A.toWord = P ++ Q ++ R)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (78 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (hpos : ∀ p ∈ s, P.length ≤ p.1.1.length + p.1.2.1.length ∧
      p.1.1.length ≤ P.length + Q.length)
    (cx cz : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) → ℚ) :
    let left := fun p : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) => ((P.length - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length;
    let middle := fun p : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) =>
        ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
          max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length;
    let right := fun p : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) =>
        ((p.1.1.length + p.1.2.1.length - (P.length + Q.length) : ℕ) : ℚ) / p.2.toWord.length;
    (∀ p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m), p ∈ s → cx p < 78 ∧ cz p < 78 ∧ cx p ≤ left p ∧ cz p ≤ right p) →
      s.sum (fun p => cx p + middle p + cz p) < 280 := by
  classical
  intro left middle right hcharges
  have hapos (p) (hp : p ∈ s) : 0 < p.2.toWord.length :=
    List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
  have hleftIff (p) (hp : p ∈ s) :
      16 ≤ left p ↔ p.1.1.length + 16 * p.2.toWord.length ≤ P.length := by
    change (16 : ℚ) ≤ ((P.length - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length ↔ _
    rw [le_div_iff₀ (Nat.cast_pos.mpr (hapos p hp))]
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_le]
    have hpositive := hapos p hp
    omega
  have hrightIff (p) (hp : p ∈ s) :
      16 ≤ right p ↔ P.length + Q.length + 16 * p.2.toWord.length ≤
        p.1.1.length + p.1.2.1.length := by
    change (16 : ℚ) ≤ ((p.1.1.length + p.1.2.1.length - (P.length + Q.length) : ℕ) : ℚ) /
      p.2.toWord.length ↔ _
    rw [le_div_iff₀ (Nat.cast_pos.mpr (hapos p hp))]
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_le]
    have hpositive := hapos p hp
    omega
  have hmiddle (p) (hp : p ∈ s) : middle p < 46 := by
    obtain ⟨hmax, ha, K, hperiod, _⟩ := hdata p hp
    have hw := ((isMaximalRankOccurrence_iff n r A p.1.1 p.1.2.1 p.1.2.2).mp hmax).2.1
    obtain ⟨x, y, z, hu, hyQ, hxpos, hypos⟩ := exists_positioned_middle_intersection
      A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R hw hword (hpos p hp).1 (hpos p hp).2
    have hylen : y.length = min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length := by omega
    have hyperiod : y <:+: (List.replicate K p.2.toWord).flatten :=
      (show y <:+: p.1.2.1 from ⟨x, z, hu.symm⟩).trans hperiod.isInfix
    have hshort := rank_fractional_infix_length_lt_of_rank_power_free
      m n hm hn hbound r hr hprev p.2 ha 46 K Q y hfree hyQ hyperiod
    change ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length < 46
    rw [← hylen, div_lt_iff₀ (Nat.cast_pos.mpr (hapos p hp))]
    exact_mod_cast hshort
  apply sum_boundary_surcharges_lt_280 s left right (fun p => cx p + middle p + cz p)
  · apply (Finset.card_le_card ?_).trans
      (at_most_two_affected_occurrences_of_power_free_middle m n hm hn hbound r hr hprev A P Q R
          hword hfree)
    intro p hp
    exact Finset.mem_filter.mpr ⟨
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 78
          (by norm_num)).mem_toFinset.mpr
        (hdata p hp), hpos p hp⟩
  · intro p hp
    obtain ⟨hmax, ha, K, hperiod, hmeasure⟩ := hdata p hp
    have hw := ((isMaximalRankOccurrence_iff n r A p.1.1 p.1.2.1 p.1.2.2).mp hmax).2.1
    have hcounted : 78 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast hmeasure
    rcases free_middle_occurrence_has_boundary_trace m n hm hn hbound r hr hprev p.2 ha K
      A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R hperiod hw hword hcounted
        (hpos p hp).1 (hpos p hp).2 hfree with h | h
    · exact Or.inl ((hleftIff p hp).mpr h)
    · exact Or.inr ((hrightIff p hp).mpr h)
  · intro p hp q hq hpl hql
    obtain ⟨hm₁, ha, K, hu, _⟩ := hdata p hp
    obtain ⟨hm₂, hb, J, hv, _⟩ := hdata q hq
    exact (long_prefix_cut_family_subsingleton m n hm hn hbound r hprev A P.length)
      ⟨hm₁, ha, K, hu, (hleftIff p hp).mp hpl, (hpos p hp).1⟩
      ⟨hm₂, hb, J, hv, (hleftIff q hq).mp hql, (hpos q hq).1⟩
  · intro p hp q hq hpr hqr
    obtain ⟨hm₁, ha, K, hu, _⟩ := hdata p hp
    obtain ⟨hm₂, hb, J, hv, _⟩ := hdata q hq
    exact (long_suffix_cut_family_subsingleton m n hm hn hbound r hprev A (P.length + Q.length))
      ⟨hm₁, ha, K, hu, (hrightIff p hp).mp hpr, (hpos p hp).2⟩
      ⟨hm₂, hb, J, hv, (hrightIff q hq).mp hqr, (hpos q hq).2⟩
  · intro p hp
    obtain ⟨hcx, hcz, hx, hz⟩ := hcharges p hp
    exact (boundary_surcharge_bounds (left p) (middle p) (right p) (cx p) (cz p)
      hcx hcz hx hz (hmiddle p hp)).1
  · intro p hp hshort
    obtain ⟨hcx, hcz, hx, hz⟩ := hcharges p hp
    exact (boundary_surcharge_bounds (left p) (middle p) (right p) (cx p) (cz p)
      hcx hcz hx hz (hmiddle p hp)).2 hshort

end BurnsideX.Proof
