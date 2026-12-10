/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Zorn
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Nat.Pairing

/-!
# Infinite maximal almost-disjoint families on the naturals

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set

namespace TopologyByExample

/-- An almost-disjoint family consists of infinite sets with finite pairwise intersections. -/
structure IsAlmostDisjointFamily (𝒜 : Set (Set ℕ)) : Prop where
  /-- Each member is infinite. -/
  infinite_members : ∀ A ∈ 𝒜, A.Infinite
  /-- Distinct members meet in a finite set. -/
  finite_inter : 𝒜.Pairwise fun A B => (A ∩ B).Finite

/-- A maximal almost-disjoint family meets every infinite set infinitely in some member. -/
structure IsMaximalAlmostDisjointFamily (𝒜 : Set (Set ℕ)) : Prop
    extends IsAlmostDisjointFamily 𝒜 where
  /-- Every infinite set has infinite intersection with a member. -/
  meets_infinite : ∀ B : Set ℕ, B.Infinite → ∃ A ∈ 𝒜, (A ∩ B).Infinite

/-- Every almost-disjoint family extends to a maximal almost-disjoint family. -/
theorem IsAlmostDisjointFamily.exists_maximal_extension {𝒮 : Set (Set ℕ)}
    (h𝒮 : IsAlmostDisjointFamily 𝒮) :
    ∃ 𝒜, 𝒮 ⊆ 𝒜 ∧ IsMaximalAlmostDisjointFamily 𝒜 := by
  classical
  have hbound : ∀ c ⊆ {𝒜 | IsAlmostDisjointFamily 𝒜},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {𝒜 | IsAlmostDisjointFamily 𝒜}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    constructor
    · intro A hA
      obtain ⟨s, hs, hAs⟩ := hA
      exact (hc hs).infinite_members A hAs
    · intro A hA B hB hAB
      obtain ⟨s, hs, hAs⟩ := hA
      obtain ⟨t, ht, hBt⟩ := hB
      rcases hchain.total hs ht with hst | hts
      · exact (hc ht).finite_inter (hst hAs) hBt hAB
      · exact (hc hs).finite_inter hAs (hts hBt) hAB
  obtain ⟨𝒜, hsub, hmax⟩ := zorn_subset_nonempty
    {𝒜 | IsAlmostDisjointFamily 𝒜} hbound 𝒮 h𝒮
  refine ⟨𝒜, hsub, hmax.1, ?_⟩
  intro B hB
  by_contra hn
  have hfin : ∀ A ∈ 𝒜, (A ∩ B).Finite := by
    intro A hA
    exact not_infinite.mp (fun hi => hn ⟨A, hA, hi⟩)
  have hins : IsAlmostDisjointFamily (insert B 𝒜) := by
    constructor
    · intro A hA
      rcases hA with rfl | hA
      · exact hB
      · exact hmax.1.infinite_members A hA
    · intro C hC D hD hCD
      rcases hC with rfl | hC <;> rcases hD with rfl | hD
      · exact (hCD rfl).elim
      · simpa only [inter_comm] using hfin D hD
      · exact hfin C hC
      · exact hmax.1.finite_inter hC hD hCD
  have hBA : B ∈ 𝒜 := hmax.2 hins (subset_insert B 𝒜) (mem_insert B 𝒜)
  exact hB (by simpa using hfin B hBA)

/-- One column of the standard pairing of pairs of naturals with naturals. -/
def natPairColumn (n : ℕ) : Set ℕ := range (Nat.pair n)

/-- Every pairing column is infinite. -/
theorem infinite_natPairColumn (n : ℕ) : (natPairColumn n).Infinite := by
  apply infinite_range_of_injective
  intro a b hab
  exact (Nat.pair_eq_pair.mp hab).2

/-- Distinct pairing columns are disjoint. -/
theorem disjoint_natPairColumn {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (natPairColumn m) (natPairColumn n) := by
  apply disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  exact hmn (Nat.pair_eq_pair.mp hb).1.symm

/-- The pairing columns form an infinite family. -/
theorem infinite_range_natPairColumn : (range natPairColumn).Infinite := by
  apply infinite_range_of_injective
  intro m n hmn
  by_contra hne
  have hd := disjoint_natPairColumn hne
  have hm : Nat.pair m 0 ∈ natPairColumn m := mem_range_self 0
  exact disjoint_left.mp hd hm (hmn ▸ hm)

/-- The pairing columns form an almost-disjoint family. -/
theorem almostDisjoint_natPairColumns : IsAlmostDisjointFamily (range natPairColumn) := by
  constructor
  · rintro A ⟨n, rfl⟩
    exact infinite_natPairColumn n
  · rintro A ⟨m, rfl⟩ B ⟨n, rfl⟩ hmn
    have hd := disjoint_natPairColumn (fun h => hmn (congrArg natPairColumn h))
    rw [hd.inter_eq]
    exact finite_empty

/-- There exists an infinite maximal almost-disjoint family on the naturals. -/
theorem exists_infinite_maximalAlmostDisjointFamily :
    ∃ 𝒜 : Set (Set ℕ), 𝒜.Infinite ∧ IsMaximalAlmostDisjointFamily 𝒜 := by
  obtain ⟨𝒜, hsub, h𝒜⟩ := almostDisjoint_natPairColumns.exists_maximal_extension
  exact ⟨𝒜, infinite_range_natPairColumn.mono hsub, h𝒜⟩

end TopologyByExample
