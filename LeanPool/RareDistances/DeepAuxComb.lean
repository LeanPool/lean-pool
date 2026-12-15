/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Lemma 4.4 (Deep vertices), auxiliary file 1: the combinatorics.

* `exists_large_fiber`: the pigeonhole principle;
* `exists_indep`: a relation of bounded degree has a large independent set (greedy);
* `exists_indep_of_card_pairs`: a relation with few related pairs has a large independent
  set (a weak form of Turán's theorem).

Everything here is stated with explicit decidability instances, so that the lemmas apply
whatever instances are found at the use site.
-/

@[expose] public section

open Finset

namespace RareDistances.DeepAux

/-- Pigeonhole: some fibre of a map from `s` to `t` has at least `#s / #t` elements. -/
theorem exists_large_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) (hs : s.Nonempty) :
    ∃ y ∈ t, #s ≤ #t * #(s.filter fun a => f a = y) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨y, hy, hmax⟩ :=
    t.exists_max_image (fun y => #(s.filter fun a => f a = y)) ⟨f a, hf a ha⟩
  refine ⟨y, hy, ?_⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to hf _ hmax

/-- A relation in which every point of `P` is related (in either direction) to at most `Δ`
other points of `P` has an independent set of size at least `#P / (Δ + 1)`. -/
theorem exists_indep {α : Type*} [DecidableEq α] (P : Finset α) (r : α → α → Prop)
    [DecidableRel r] (Δ : ℕ)
    (hdeg : ∀ p ∈ P, #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ) :
    ∃ I ⊆ P, (∀ p ∈ I, ∀ q ∈ I, p ≠ q → ¬ r p q) ∧ #P ≤ (Δ + 1) * #I := by
  set 𝓘 := P.powerset.filter fun I => ∀ p ∈ I, ∀ q ∈ I, p ≠ q → ¬ r p q with h𝓘
  have hne : 𝓘.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨I, hI, hmax⟩ := 𝓘.exists_max_image card hne
  obtain ⟨hIP, hind⟩ := mem_filter.1 hI
  rw [mem_powerset] at hIP
  refine ⟨I, hIP, hind, ?_⟩
  have hcover : P ⊆ I ∪ I.biUnion fun u => P.filter fun q => q ≠ u ∧ (r u q ∨ r q u) := by
    intro v hv
    by_cases hvI : v ∈ I
    · exact mem_union_left _ hvI
    · refine mem_union_right _ ?_
      by_contra hno
      have hins : insert v I ∈ 𝓘 := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hv hIP), ?_⟩
        intro p hp q hq hpq hr
        rcases mem_insert.1 hp with hpv | hp
        · rcases mem_insert.1 hq with hqv | hq
          · exact hpq (hpv.trans hqv.symm)
          · rw [hpv] at hpq hr
            exact hno (mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨hv, hpq, Or.inr hr⟩⟩)
        · rcases mem_insert.1 hq with hqv | hq
          · rw [hqv] at hpq hr
            exact hno (mem_biUnion.2
              ⟨p, hp, mem_filter.2 ⟨hv, fun h => hpq h.symm, Or.inl hr⟩⟩)
          · exact hind p hp q hq hpq hr
      have := hmax _ hins
      rw [card_insert_of_notMem hvI] at this
      omega
  calc #P ≤ #(I ∪ I.biUnion fun u => P.filter fun q => q ≠ u ∧ (r u q ∨ r q u)) :=
        card_le_card hcover
    _ ≤ #I + #(I.biUnion fun u => P.filter fun q => q ≠ u ∧ (r u q ∨ r q u)) :=
        card_union_le _ _
    _ ≤ #I + #I * Δ :=
        Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ fun u hu => hdeg u (hIP hu)) _
    _ = (Δ + 1) * #I := by ring

/-- Counting related pairs by their first point. -/
theorem card_filter_product_fst {α : Type*} (P : Finset α) (r : α → α → Prop)
    [DecidableRel r] :
    #((P ×ˢ P).filter fun t => r t.1 t.2) = ∑ p ∈ P, #(P.filter fun q => r p q) := by
  simp only [card_filter, sum_product]

/-- Counting related pairs by their second point. -/
theorem card_filter_product_snd {α : Type*} (P : Finset α) (r : α → α → Prop)
    [DecidableRel r] :
    #((P ×ˢ P).filter fun t => r t.1 t.2) = ∑ p ∈ P, #(P.filter fun q => r q p) := by
  simp only [card_filter, sum_product_right]

/-- The points related to more than `Δ` others account for many related pairs. -/
theorem card_high_degree {α : Type*} [DecidableEq α] (P : Finset α) (r : α → α → Prop)
    [DecidableRel r] (Δ : ℕ) :
    #(P.filter fun p => ¬ #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ) * (Δ + 1) ≤
      2 * #((P ×ˢ P).filter fun t => r t.1 t.2) := by
  have hdeg : ∀ p ∈ P, #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤
      #(P.filter fun q => r p q) + #(P.filter fun q => r q p) := by
    intro p _
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro q hq
    obtain ⟨hqP, -, h | h⟩ := mem_filter.1 hq
    · exact mem_union_left _ (mem_filter.2 ⟨hqP, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hqP, h⟩)
  calc #(P.filter fun p => ¬ #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ) * (Δ + 1)
      ≤ ∑ p ∈ P.filter fun p => ¬ #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ,
          #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun p hp => ?_
        have := (mem_filter.1 hp).2
        omega
    _ ≤ ∑ p ∈ P, #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ ∑ p ∈ P, (#(P.filter fun q => r p q) + #(P.filter fun q => r q p)) :=
        sum_le_sum hdeg
    _ = 2 * #((P ×ˢ P).filter fun t => r t.1 t.2) := by
        rw [sum_add_distrib, ← card_filter_product_fst, ← card_filter_product_snd]
        ring

/-- A weak form of Turán's theorem: a relation on `P` with `e` related ordered pairs has,
for every `Δ`, an independent set `I` with `(Δ + 1) #P ≤ (Δ + 1)² #I + 2 e`. -/
theorem exists_indep_of_card_pairs {α : Type*} (P : Finset α)
    (r : α → α → Prop) [DecidableRel r] (Δ : ℕ) :
    ∃ I ⊆ P, (∀ p ∈ I, ∀ q ∈ I, p ≠ q → ¬ r p q) ∧
      (Δ + 1) * #P ≤ (Δ + 1) ^ 2 * #I + 2 * #((P ×ˢ P).filter fun t => r t.1 t.2) := by
  classical
  set P' := P.filter fun p => #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ with hP'
  have hdeg : ∀ p ∈ P', #(P'.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ := by
    intro p hp
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (mem_filter.1 hp).2
  obtain ⟨I, hI, hind, hcard⟩ := exists_indep P' r Δ hdeg
  refine ⟨I, hI.trans (filter_subset _ _), hind, ?_⟩
  have hsplit : #P' +
      #(P.filter fun p => ¬ #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ) = #P :=
    card_filter_add_card_filter_not _
  have hhigh := card_high_degree P r Δ
  have h1 : (Δ + 1) * #P' ≤ (Δ + 1) * ((Δ + 1) * #I) := Nat.mul_le_mul_left _ hcard
  have h2 : (Δ + 1) * ((Δ + 1) * #I) = (Δ + 1) ^ 2 * #I := by ring
  have h3 : (Δ + 1) * #P = (Δ + 1) * #P' +
      #(P.filter fun p => ¬ #(P.filter fun q => q ≠ p ∧ (r p q ∨ r q p)) ≤ Δ) * (Δ + 1) := by
    rw [← hsplit]
    ring
  omega

end RareDistances.DeepAux
