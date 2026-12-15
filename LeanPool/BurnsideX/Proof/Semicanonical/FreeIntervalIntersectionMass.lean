/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CutFamilies
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Threshold-47 intersection mass in a current fifteen-power-free interval -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (P Q R : List (Fin m × Bool))
    (hword : A.toWord = P ++ Q ++ R)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: Q)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)

include hm hn hbound hr hprev hword hfree hdata

/-- A counted mark meeting the free interval has a sixteen-period outside
trace at one of its two cuts. The existing cut-family theorem bounds the
number of such marks by two; each contributes less than fifteen periods. -/
theorem rank_free_interval_intersection_mass_lt_thirty_of_meets
    (hpos : ∀ p ∈ s, P.length ≤ p.1.1.length + p.1.2.1.length ∧
      p.1.1.length ≤ P.length + Q.length) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) < 30 := by
  classical
  have hshort (p) (hp : p ∈ s) :
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length < 15 * p.2.toWord.length := by
    obtain ⟨hmax, hb, K, hperiod, _hLong⟩ := hdata p hp
    exact rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
      p.2 hb K 15 (by omega) A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R
      ((isMaximalRankOccurrence_iff n r A _ _ _).mp hmax).2.1 hword hperiod hfree
  have hcard : s.card ≤ 2 := by
    apply long_cut_families_card_le_two m n hm hn hbound r hprev A P.length (P.length + Q.length) s
      (fun p hp => by
        obtain ⟨hmax, hb, K, hperiod, _hLong⟩ := hdata p hp
        exact ⟨hmax, hb, K, hperiod⟩) hpos
    intro p hp
    have hcount : 47 * p.2.toWord.length ≤ p.1.2.1.length := by
      exact_mod_cast (hdata p hp).2.2.choose_spec.2
    have hmiddle := hshort p hp
    have hposition := hpos p hp
    have hparts : p.1.2.1.length = (P.length - p.1.1.length) +
        (min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) - max p.1.1.length P.length) +
        (p.1.1.length + p.1.2.1.length - (P.length + Q.length)) := by omega
    omega
  have hcharge (p) (hp : p ∈ s) :
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length < 15 := by
    have hpositive : (0 : ℚ) < p.2.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h)))
    apply (div_lt_iff₀ hpositive).mpr
    exact_mod_cast hshort p hp
  by_cases hs : s.Nonempty
  · calc
      _ < ∑ _p ∈ s, (15 : ℚ) := Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (s.card : ℚ) * 15 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * 15 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 30 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

/-- Disjoint and touching members have zero intersection mass, so the
same bound applies to the whole supplied actual maximal family. -/
theorem rank_free_interval_intersection_mass_lt_thirty :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) < 30 := by
  classical
  let t := s.filter (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
    p.1.1.length ≤ P.length + Q.length)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hsum :
      (∑ p ∈ t, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) =
      ∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length := by
    apply Finset.sum_subset ht
    intro p hp hNot
    have hOutside : ¬(P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + Q.length) := by
      intro hInside
      exact hNot (Finset.mem_filter.mpr ⟨hp, hInside⟩)
    have hzero : min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div]
  rw [← hsum]
  exact rank_free_interval_intersection_mass_lt_thirty_of_meets m n hm hn hbound r hr hprev
    A P Q R hword hfree t (fun p hp => hdata p (ht hp))
    (fun p hp => (Finset.mem_filter.mp hp).2)

/-- At a word edge there is only one outside long-trace family. Thus a
current-fifteen-free edge interval has normalized intersection mass below
fifteen, including members disjoint from the interval. -/
theorem rank_edge_free_interval_intersection_mass_lt_fifteen
    (hEdge : P = [] ∨ R = []) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) < 15 := by
  classical
  let t := s.filter (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
    p.1.1.length ≤ P.length + Q.length)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hpos (p) (hp : p ∈ t) := (Finset.mem_filter.mp hp).2
  have hshort (p) (hp : p ∈ t) :
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length < 15 * p.2.toWord.length := by
    obtain ⟨hmax, hb, K, hperiod, _hLong⟩ := hdata p (ht hp)
    exact rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
      p.2 hb K 15 (by omega) A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R
      ((isMaximalRankOccurrence_iff n r A _ _ _).mp hmax).2.1 hword hperiod hfree
  have hcard : t.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hmaxP, hbP, K, hperiodP, hlongP⟩ := hdata p (ht hp)
    obtain ⟨hmaxQ, hbQ, J, hperiodQ, hlongQ⟩ := hdata q (ht hq)
    have hcountP : 47 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast hlongP
    have hcountQ : 47 * q.2.toWord.length ≤ q.1.2.1.length := by exact_mod_cast hlongQ
    have hshortP := hshort p hp
    have hshortQ := hshort q hq
    have hposP := hpos p hp
    have hposQ := hpos q hq
    rcases hEdge with hEdge | hEdge
    · have hprefix : P.length = 0 := by rw [hEdge]; rfl
      apply (long_suffix_cut_family_subsingleton m n hm hn hbound r hprev A
        (P.length + Q.length))
      · exact ⟨hmaxP, hbP, K, hperiodP, by omega, hposP.2⟩
      · exact ⟨hmaxQ, hbQ, J, hperiodQ, by omega, hposQ.2⟩
    · have hlenP := congrArg List.length
        (((isMaximalRankOccurrence_iff n r A _ _ _).mp hmaxP).2.1.symm.trans hword)
      have hlenQ := congrArg List.length
        (((isMaximalRankOccurrence_iff n r A _ _ _).mp hmaxQ).2.1.symm.trans hword)
      have hsuffix : R.length = 0 := by rw [hEdge]; rfl
      simp only [List.length_append] at hlenP hlenQ
      apply (long_prefix_cut_family_subsingleton m n hm hn hbound r hprev A P.length)
      · exact ⟨hmaxP, hbP, K, hperiodP, by omega, hposP.1⟩
      · exact ⟨hmaxQ, hbQ, J, hperiodQ, by omega, hposQ.1⟩
  have hcharge (p) (hp : p ∈ t) :
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length < 15 := by
    have hpositive : (0 : ℚ) < p.2.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p (ht hp)).2.1).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h)))
    apply (div_lt_iff₀ hpositive).mpr
    exact_mod_cast hshort p hp
  have hsum :
      (∑ p ∈ t, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) =
      ∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length := by
    apply Finset.sum_subset ht
    intro p hp hNot
    have hOutside : ¬(P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + Q.length) := by
      intro hInside
      exact hNot (Finset.mem_filter.mpr ⟨hp, hInside⟩)
    have hzero : min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div]
  rw [← hsum]
  by_cases hs : t.Nonempty
  · calc
      _ < ∑ _p ∈ t, (15 : ℚ) := Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (t.card : ℚ) * 15 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * 15 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 15 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

end

end BurnsideX.Proof
