/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CutUniqueness

/-! # The two single-occurrence boundary families used in cost accounting -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At most one positioned maximal occurrence, including its aligned root,
crosses a fixed cut with a sixteen-period prefix before it. -/
theorem long_prefix_cut_family_subsingleton (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (cut : ℕ) :
    Set.Subsingleton {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m) |
      IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
      ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        p.1.1.length + 16 * p.2.toWord.length ≤ cut ∧
          cut ≤ p.1.1.length + p.1.2.1.length} := by
  intro x hx y hy
  rcases x with ⟨⟨L₁, u₁, R₁⟩, a⟩
  rcases y with ⟨⟨L₂, u₂, R₂⟩, b⟩
  obtain ⟨hmax₁, ha, K, hu₁, htrace₁, hcross₁⟩ := hx
  obtain ⟨hmax₂, hb, M, hu₂, htrace₂, hcross₂⟩ := hy
  obtain ⟨hL, hu, hR⟩ := hmax₁.eq_of_long_prefixes_at_cut m n hm hn hbound r hprev
    A L₁ u₁ R₁ L₂ u₂ R₂ hmax₂ a b ha hb K M hu₁ hu₂ cut htrace₁ htrace₂ hcross₁ hcross₂
  subst L₂
  subst u₂
  subst R₂
  have hr := ((isMaximalRankOccurrence_iff n r A L₁ u₁ R₁).mp hmax₁).1
  dsimp only at htrace₁ hcross₁
  have hab := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb u₁ K M hu₁ hu₂ (by omega)
  subst b
  rfl

/-- At most one positioned maximal occurrence, including its aligned root,
crosses a fixed cut with a sixteen-period suffix after it. -/
theorem long_suffix_cut_family_subsingleton (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (cut : ℕ) :
    Set.Subsingleton {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m) |
      IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
      ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        cut + 16 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length ∧
          p.1.1.length ≤ cut} := by
  intro x hx y hy
  rcases x with ⟨⟨L₁, u₁, R₁⟩, a⟩
  rcases y with ⟨⟨L₂, u₂, R₂⟩, b⟩
  obtain ⟨hmax₁, ha, K, hu₁, htrace₁, hcross₁⟩ := hx
  obtain ⟨hmax₂, hb, M, hu₂, htrace₂, hcross₂⟩ := hy
  obtain ⟨hL, hu, hR⟩ := hmax₁.eq_of_long_suffixes_at_cut m n hm hn hbound r hprev
    A L₁ u₁ R₁ L₂ u₂ R₂ hmax₂ a b ha hb K M hu₁ hu₂ cut htrace₁ htrace₂ hcross₁ hcross₂
  subst L₂
  subst u₂
  subst R₂
  have hr := ((isMaximalRankOccurrence_iff n r A L₁ u₁ R₁).mp hmax₁).1
  dsimp only at htrace₁ hcross₁
  have hab := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb u₁ K M hu₁ hu₂ (by omega)
  subst b
  rfl

/-- Any finite family covered by the two long-trace boundary families has
at most two members. The changed middle need not itself be power-free. -/
theorem long_cut_families_card_le_two (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (leftCut rightCut : ℕ)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten)
    (hpos : ∀ p ∈ s, leftCut ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ rightCut)
    (hcover : ∀ p ∈ s, p.1.1.length + 16 * p.2.toWord.length ≤ leftCut ∨
      rightCut + 16 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length) : s.card ≤ 2 := by
  classical
  let l := s.filter (fun p => p.1.1.length + 16 * p.2.toWord.length ≤ leftCut)
  let t := s.filter (fun p => rightCut + 16 * p.2.toWord.length ≤ p.1.1.length + p.1.2.1.length)
  have hl : l.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hql⟩ := Finset.mem_filter.mp hq
    obtain ⟨hmp, hap, K, hup⟩ := hdata p hp
    obtain ⟨hmq, haq, J, huq⟩ := hdata q hq
    exact (long_prefix_cut_family_subsingleton m n hm hn hbound r hprev A leftCut)
      ⟨hmp, hap, K, hup, hpl, (hpos p hp).1⟩ ⟨hmq, haq, J, huq, hql, (hpos q hq).1⟩
  have ht : t.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hmp, hap, K, hup⟩ := hdata p hp
    obtain ⟨hmq, haq, J, huq⟩ := hdata q hq
    exact (long_suffix_cut_family_subsingleton m n hm hn hbound r hprev A rightCut)
      ⟨hmp, hap, K, hup, hpr, (hpos p hp).2⟩ ⟨hmq, haq, J, huq, hqr, (hpos q hq).2⟩
  have hsub : s ⊆ l ∪ t := by
    intro p hp
    rcases hcover p hp with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, h⟩))
  calc
    s.card ≤ (l ∪ t).card := Finset.card_le_card hsub
    _ ≤ l.card + t.card := Finset.card_union_le l t
    _ ≤ 2 := by omega

end BurnsideX.Proof
