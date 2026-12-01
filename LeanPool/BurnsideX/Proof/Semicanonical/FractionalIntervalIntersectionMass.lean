/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CutCrossingBudget
public import LeanPool.BurnsideX.Proof.Turns.CutFamilies
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.ART.Word.FiniteCentralCharge

/-! # Positioned threshold-47 mass in one fractional interval -/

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
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)

include hm hn hbound hr hprev hdata

/-- Noncentral marks with less than sixteen periods inside the interval
are covered by the two existing long-trace families when none spans it. -/
theorem rank_nonspanning_intersection_mass_lt_thirtytwo
    (hpos : ∀ p ∈ s, P.length ≤ p.1.1.length + p.1.2.1.length ∧
      p.1.1.length ≤ P.length + Q.length)
    (hgeometry : ∀ p ∈ s,
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length < 16 * p.2.toWord.length ∧
      ¬(p.1.1.length ≤ P.length ∧
        P.length + Q.length ≤ p.1.1.length + p.1.2.1.length)) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) < 32 := by
  classical
  have hcard : s.card ≤ 2 := by
    apply long_cut_families_card_le_two m n hm hn hbound r hprev A P.length (P.length + Q.length) s
      (fun p hp => ⟨(hdata p hp).1, (hdata p hp).2.1,
        (hdata p hp).2.2.choose, (hdata p hp).2.2.choose_spec.1⟩) hpos
    intro p hp
    have hcount : 47 * p.2.toWord.length ≤ p.1.2.1.length := by
      exact_mod_cast (hdata p hp).2.2.choose_spec.2
    have hmiddle := (hgeometry p hp).1
    have hnospan := (hgeometry p hp).2
    have hposition := hpos p hp
    have hparts : p.1.2.1.length = (P.length - p.1.1.length) +
        (min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) - max p.1.1.length P.length) +
        (p.1.1.length + p.1.2.1.length - (P.length + Q.length)) := by omega
    omega
  have hcharge (p) (hp : p ∈ s) :
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length < 16 := by
    have hpositive : (0 : ℚ) < p.2.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h)))
    apply (div_lt_iff₀ hpositive).mpr
    exact_mod_cast (hgeometry p hp).1
  by_cases hs : s.Nonempty
  · calc
      _ < ∑ _p ∈ s, (16 : ℚ) := Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (s.card : ℚ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * 16 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 32 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

include hword

/-- At a word edge there is only one long-trace family. This applies to
both noncentral marks and a short fractional interval without a centre. -/
theorem rank_edge_intersection_mass_lt_sixteen
    (hEdge : P = [] ∨ R = [])
    (hpos : ∀ p ∈ s, P.length ≤ p.1.1.length + p.1.2.1.length ∧
      p.1.1.length ≤ P.length + Q.length)
    (hshort : ∀ p ∈ s,
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length < 16 * p.2.toWord.length) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) < 16 := by
  classical
  have houtside (p) (hp : p ∈ s) :
      (P = [] → P.length + Q.length + 16 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length) ∧
      (R = [] → p.1.1.length + 16 * p.2.toWord.length ≤ P.length) := by
    have hcount : 47 * p.2.toWord.length ≤ p.1.2.1.length := by
      exact_mod_cast (hdata p hp).2.2.choose_spec.2
    have hmiddle := hshort p hp
    have hposition := hpos p hp
    have hlen := congrArg List.length
      (((isMaximalRankOccurrence_iff n r A _ _ _).mp (hdata p hp).1).2.1.symm.trans hword)
    simp only [List.length_append] at hlen
    constructor <;> intro he
    · have hz : P.length = 0 := by rw [he]; rfl
      omega
    · have hz : R.length = 0 := by rw [he]; rfl
      omega
  have hcard : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hmp, hap, K, hup, _⟩ := hdata p hp
    obtain ⟨hmq, haq, J, huq, _⟩ := hdata q hq
    rcases hEdge with hP | hR
    · exact (long_suffix_cut_family_subsingleton m n hm hn hbound r hprev A (P.length + Q.length))
        ⟨hmp, hap, K, hup, (houtside p hp).1 hP, (hpos p hp).2⟩
        ⟨hmq, haq, J, huq, (houtside q hq).1 hP, (hpos q hq).2⟩
    · exact (long_prefix_cut_family_subsingleton m n hm hn hbound r hprev A P.length)
        ⟨hmp, hap, K, hup, (houtside p hp).2 hR, (hpos p hp).1⟩
        ⟨hmq, haq, J, huq, (houtside q hq).2 hR, (hpos q hq).1⟩
  have hcharge (p) (hp : p ∈ s) :
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length < 16 := by
    have hpositive : (0 : ℚ) < p.2.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h)))
    apply (div_lt_iff₀ hpositive).mpr
    exact_mod_cast hshort p hp
  by_cases hs : s.Nonempty
  · calc
      _ < ∑ _p ∈ s, (16 : ℚ) := Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (s.card : ℚ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * 16 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 16 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

/-- The actual mass in a sixteen-power-free interval is below sixty-four.
Only the four already bounded cut-crossing families can meet its interior. -/
theorem rank_sixteen_free_interval_intersection_mass_lt_sixtyfour
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 16 b.toWord).flatten <:+: Q) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) < 64 := by
  classical
  let t := s.filter (fun p => P.length < p.1.1.length + p.1.2.1.length ∧
    p.1.1.length < P.length + Q.length)
  let family := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
    (by norm_num)).toFinset
  let left := family.filter (fun p => p.1.1.length < P.length ∧
    P.length < p.1.1.length + p.1.2.1.length)
  let right := family.filter (fun p => p.1.1.length < P.length + Q.length ∧
    P.length + Q.length < p.1.1.length + p.1.2.1.length)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hshort (p) (hp : p ∈ s) :
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length < 16 * p.2.toWord.length := by
    obtain ⟨hmax, hb, K, hperiod, _⟩ := hdata p hp
    exact rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
      p.2 hb K 16 (by omega) A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R
      ((isMaximalRankOccurrence_iff n r A _ _ _).mp hmax).2.1 hword hperiod hfree
  have hsubset : t ⊆ left ∪ right := by
    intro p hp
    have hfamily : p ∈ family :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
        (by norm_num)).mem_toFinset.mpr (hdata p (ht hp))
    have hposition := (Finset.mem_filter.mp hp).2
    by_cases hleft : p.1.1.length < P.length
    · exact Finset.mem_union_left right (Finset.mem_filter.mpr ⟨hfamily, hleft, hposition.1⟩)
    · apply Finset.mem_union_right left
      apply Finset.mem_filter.mpr
      refine ⟨hfamily, hposition.2, ?_⟩
      have h47 : 47 * p.2.toWord.length ≤ p.1.2.1.length := by
        exact_mod_cast (hdata p (ht hp)).2.2.choose_spec.2
      have h16 := hshort p (ht hp)
      omega
  have hcard : t.card ≤ 4 := by
    have hl : left.card ≤ 2 := maximal_long_occurrences_crossing_card_le_two
      m n hm hn hbound r hr hprev A P.length
    have hright : right.card ≤ 2 := maximal_long_occurrences_crossing_card_le_two
      m n hm hn hbound r hr hprev A (P.length + Q.length)
    exact (Finset.card_le_card hsubset).trans
      ((Finset.card_union_le left right).trans (by omega))
  have hsum :
      (∑ p ∈ t, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) =
      ∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length := by
    apply Finset.sum_subset ht
    intro p hp hNot
    have hOutside : ¬(P.length < p.1.1.length + p.1.2.1.length ∧
        p.1.1.length < P.length + Q.length) := by
      intro hInside
      exact hNot (Finset.mem_filter.mpr ⟨hp, hInside⟩)
    have hzero : min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div]
  rw [← hsum]
  have hcharge (p) (hp : p ∈ t) :
      ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length < 16 := by
    have hpositive : (0 : ℚ) < p.2.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun h =>
        (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p (ht hp)).2.1).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp h)))
    apply (div_lt_iff₀ hpositive).mpr
    exact_mod_cast hshort p (ht hp)
  by_cases hs : t.Nonempty
  · calc
      _ < ∑ _p ∈ t, (16 : ℚ) := Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (t.card : ℚ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * 16 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 64 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

/-- The actual maximal extension of the long fractional interval excludes
every other positioned maximal mark from spanning that interval. -/
theorem rank_fractional_interval_noncentral_geometry
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) (J : ℕ)
    (hQ : Q <+: (List.replicate J b.toWord).flatten)
    (hQlong : 16 * b.toWord.length ≤ Q.length)
    (L₀ u₀ R₀ : List (Fin m × Bool))
    (hmax₀ : IsMaximalRankOccurrence n r A L₀ u₀ R₀)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (I : ℕ)
    (hu₀ : u₀ <+: (List.replicate I c.toWord).flatten)
    (hu₀long : 16 * c.toWord.length ≤ u₀.length)
    (hstart : L₀.length ≤ P.length) (hend : P.length + Q.length ≤ L₀.length + u₀.length)
    (p) (hp : p ∈ s) (hneRecord : p ≠ ((L₀, u₀, R₀), c)) :
    min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length < 16 * p.2.toWord.length ∧
    ¬(p.1.1.length ≤ P.length ∧
      P.length + Q.length ≤ p.1.1.length + p.1.2.1.length) := by
  obtain ⟨hmax, hd, M, hbody, _⟩ := hdata p hp
  have hne : ¬(p.1.1 = L₀ ∧ p.1.2.1 = u₀ ∧ p.1.2.2 = R₀) := by
    intro heq
    have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr c p.2 hc hd
      u₀ I M hu₀ (by simpa only [heq.2.1] using hbody) hu₀long
    exact hneRecord (Prod.ext (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)) hroot.symm)
  have hmeet := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    A p.1.1 p.1.2.1 p.1.2.2 L₀ u₀ R₀ hmax hmax₀ hne p.2 c hd hc M I hbody hu₀).1
  constructor
  · omega
  · intro hcontains
    apply hne
    exact IsMaximalRankOccurrence.eq_of_contains_long_occurrence m n hm hn hbound r hprev A
      P Q R hword b hb J hQ hQlong p.1.1 p.1.2.1 p.1.2.2 L₀ u₀ R₀ hmax hmax₀
      hcontains.1 hcontains.2 hstart hend

/-- A long fractional interval is charged at its own measure. Every other
maximal mark contributes less than thirty-two in total, or sixteen when
the interval touches an end of the actual word. -/
theorem rank_long_fractional_interval_intersection_mass_lt
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hperiod : Q <:+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ Q.length) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) <
        (Q.length : ℚ) / a.toWord.length + 32 ∧
    (P = [] ∨ R = [] →
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) <
          (Q.length : ℚ) / a.toWord.length + 16) := by
  classical
  obtain ⟨b, J, hb, hblen, hQ⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev
    a ha Q K hperiod
  have hQlong : 16 * b.toWord.length ≤ Q.length := by simpa only [hblen] using hlong
  obtain ⟨L₀, u₀, R₀, c, I, hmax₀, hc, hu₀, hclen, hstart, hend, _⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      A P Q R hword b hb J hQ hQlong
  have hcLen : c.toWord.length = a.toWord.length := hclen.trans hblen
  have hu₀long : 16 * c.toWord.length ≤ u₀.length := by omega
  let Occ := (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m)
  let mass (p : Occ) : ℚ :=
    ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length
  let central : Occ := ((L₀, u₀, R₀), c)
  let t := s.filter (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
    p.1.1.length ≤ P.length + Q.length)
  let selected := t.erase central
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hselected : selected ⊆ s := (Finset.erase_subset _ _).trans ht
  have hpos (p : Occ) (hp : p ∈ selected) :
      P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + Q.length :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
  have hgeometry (p : Occ) (hp : p ∈ selected) :
      min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length < 16 * p.2.toWord.length ∧
      ¬(p.1.1.length ≤ P.length ∧
        P.length + Q.length ≤ p.1.1.length + p.1.2.1.length) := by
    exact rank_fractional_interval_noncentral_geometry m n hm hn hbound r hr hprev A P Q R hword s
        hdata
      b hb J hQ hQlong L₀ u₀ R₀ hmax₀ c hc I hu₀ hu₀long hstart hend p (hselected hp)
      (Finset.mem_erase.mp hp).1
  have hresidual := rank_nonspanning_intersection_mass_lt_thirtytwo
    m n hm hn hbound r hr hprev A P Q selected
      (fun p hp => hdata p (hselected hp)) hpos hgeometry
  have hsum : t.sum mass = s.sum mass := by
    apply Finset.sum_subset ht
    intro p hp hNot
    have hOutside : ¬(P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + Q.length) := by
      intro hInside
      exact hNot (Finset.mem_filter.mpr ⟨hp, hInside⟩)
    have hzero : min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
        max p.1.1.length P.length = 0 := by omega
    simp only [hzero, Nat.cast_zero, zero_div]
  have hcentralMass : mass central = (Q.length : ℚ) / a.toWord.length := by
    have hlength : min (L₀.length + u₀.length) (P.length + Q.length) -
        max L₀.length P.length = Q.length := by omega
    simpa only [mass, central, hcLen] using congrArg
      (fun k : ℕ => (k : ℚ) / c.toWord.length) hlength
  have hnonnegative : (0 : ℚ) ≤ (Q.length : ℚ) / a.toWord.length :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨sum_lt_central_add_of_erased_sum_lt s t mass central _ 32 hsum hcentralMass hnonnegative
      hresidual, ?_⟩
  intro hEdge
  have hEdgeResidual := rank_edge_intersection_mass_lt_sixteen m n hm hn hbound r hr hprev A P Q R
      hword
    selected (fun p hp => hdata p (hselected hp)) hEdge hpos
    (fun p hp => (hgeometry p hp).1)
  exact sum_lt_central_add_of_erased_sum_lt s t mass central _ 16 hsum hcentralMass hnonnegative
      hEdgeResidual

/-- Uniform mass bound for an arbitrary literal factor of a current-rank
power. The long case pays its own measure plus thirty-two; the short case
pays less than sixty-four. -/
theorem rank_fractional_interval_intersection_mass_lt
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hperiod : Q <:+: (List.replicate K a.toWord).flatten) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) <
        max ((Q.length : ℚ) / a.toWord.length + 32) 64 := by
  by_cases hlong : 16 * a.toWord.length ≤ Q.length
  · exact (rank_long_fractional_interval_intersection_mass_lt
      m n hm hn hbound r hr hprev A P Q R hword s hdata a ha K hperiod hlong).1.trans_le
        (le_max_left _ _)
  · have hfree := not_rank_power_sixteen_in_short_fractional m n hm hn hbound r hr hprev
      a ha Q K hperiod (by omega)
    exact (rank_sixteen_free_interval_intersection_mass_lt_sixtyfour
      m n hm hn hbound r hr hprev A P Q R hword s hdata hfree).trans_le (le_max_right _ _)

/-- A fractional interval at either word edge has only one noncentral
cut family. In particular splitting one actual fractional piece across
the cyclic cut pays sixteen at each end, not two whole-piece allowances. -/
theorem rank_edge_fractional_interval_intersection_mass_lt
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hperiod : Q <:+: (List.replicate K a.toWord).flatten)
    (hEdge : P = [] ∨ R = []) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) <
        (Q.length : ℚ) / a.toWord.length + 16 := by
  classical
  by_cases hlong : 16 * a.toWord.length ≤ Q.length
  · exact (rank_long_fractional_interval_intersection_mass_lt
      m n hm hn hbound r hr hprev A P Q R hword s hdata a ha K hperiod hlong).2 hEdge
  · have hfree := not_rank_power_sixteen_in_short_fractional m n hm hn hbound r hr hprev
      a ha Q K hperiod (by omega)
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
    have hbound16 := rank_edge_intersection_mass_lt_sixteen m n hm hn hbound r hr hprev
      A P Q R hword t (fun p hp => hdata p (ht hp)) hEdge
        (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
          obtain ⟨hmax, hb, J, hbody, _⟩ := hdata p (ht hp)
          exact rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
            p.2 hb J 16 (by omega) A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R
            ((isMaximalRankOccurrence_iff n r A _ _ _).mp hmax).2.1 hword hbody hfree)
    exact hbound16.trans_le
      (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

end

/-- Positioned intersection mass adds across a literal interval cut. No
period or canonicity hypothesis is used in this finite identity. -/
theorem occurrence_intersection_mass_append {m : ℕ}
    (P Q₁ Q₂ : List (Fin m × Bool))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m))) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + (Q₁ ++ Q₂).length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) =
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + Q₁.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) +
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) ((P ++ Q₁).length + Q₂.length) -
      max p.1.1.length (P ++ Q₁).length : ℕ) : ℚ) / p.2.toWord.length) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  have hSplit : min (p.1.1.length + p.1.2.1.length) (P.length + (Q₁ ++ Q₂).length) -
      max p.1.1.length P.length =
      (min (p.1.1.length + p.1.2.1.length) (P.length + Q₁.length) - max p.1.1.length P.length) +
      (min (p.1.1.length + p.1.2.1.length) ((P ++ Q₁).length + Q₂.length) -
        max p.1.1.length (P ++ Q₁).length) := by
    simp only [List.length_append]
    omega
  rw [hSplit, Nat.cast_add, add_div]

/-- Assemble actual piece estimates in their literal order. Each premise
is an estimate at an actual occurrence of that same piece in the supplied
word; this statement makes no identification of unrelated positions. -/
theorem occurrence_intersection_mass_le_piece_sum {m : ℕ}
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (pieces : List (List (Fin m × Bool) × ℚ))
    (hPiece : ∀ v ∈ pieces, ∀ P R : List (Fin m × Bool), A.toWord = P ++ v.1 ++ R →
      (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length) (P.length + v.1.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length) ≤ v.2)
    (P R : List (Fin m × Bool))
    (hword : A.toWord = P ++ (pieces.map Prod.fst).flatten ++ R) :
    (∑ p ∈ s, ((min (p.1.1.length + p.1.2.1.length)
      (P.length + (pieces.map Prod.fst).flatten.length) - max p.1.1.length P.length : ℕ) : ℚ) /
        p.2.toWord.length) ≤ (pieces.map Prod.snd).sum := by
  induction pieces generalizing P with
  | nil =>
    have hzero (p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m)) : min (p.1.1.length + p.1.2.1.length) P.length -
        max p.1.1.length P.length = 0 := by omega
    simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero,
      hzero, Nat.cast_zero, zero_div, Finset.sum_const_zero, List.sum_nil, le_refl]
  | cons v rest ih =>
    have hfirst := hPiece v (by simp) P
      ((rest.map Prod.fst).flatten ++ R) (by
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using hword)
    have hrest := ih (fun w hw => hPiece w (List.mem_cons_of_mem v hw)) (P ++ v.1) (by
      simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using hword)
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    rw [occurrence_intersection_mass_append]
    exact add_le_add hfirst hrest

end BurnsideX.Proof
