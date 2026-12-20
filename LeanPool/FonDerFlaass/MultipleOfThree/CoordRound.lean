/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordScale
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordUniform

/-! # Coord Round -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}

variable {W : Type}

open scoped Classical in
/-- Membership in `A` is constant along every fibre indexed by `R` over `T`. -/
def coordFixed (R : Finset V) (T : Finset W) (A : Finset (V × W)) : Prop :=
  ∀ v ∈ R, ∀ t ∈ T, ∀ t' ∈ T, (v, t) ∈ A ↔ (v, t') ∈ A

open scoped Classical in
theorem coord_fixed_next {S R : Finset V} {T : Finset W} {A A' : Finset (V × W)}
    {v : V} (hv : v ∈ S) (hvr : v ∉ R)
    (ha : A ⊆ S ×ˢ T) (hfa : coordFixed R T A)
    (h : A' = A \ ({v} ×ˢ T) ∨ A' = (A \ ({v} ×ˢ T)) ∪ ({v} ×ˢ T)) :
    A' ⊆ S ×ˢ T ∧ coordFixed (insert v R) T A' := by
  have hsub : {v} ×ˢ T ⊆ S ×ˢ T := by
    intro q hq
    obtain ⟨hx, hy⟩ := mem_product.mp hq
    exact mem_product.mpr ⟨by rwa [mem_singleton.mp hx], hy⟩
  have h0 : A \ ({v} ×ˢ T) ⊆ S ×ˢ T := sdiff_subset.trans ha
  constructor
  · rcases h with rfl | rfl
    · exact h0
    · exact union_subset h0 hsub
  intro w hw t ht t' ht'
  rcases mem_insert.mp hw with rfl | hwR
  · rcases h with rfl | rfl <;> simp [ht, ht']
  · have hne : w ≠ v := fun h => hvr (h ▸ hwR)
    rcases h with rfl | rfl <;> simpa [hne, Ne.symm hne, ht, ht'] using hfa w hwR t ht t' ht'

open scoped Classical in
theorem coord_fixed_eq {S : Finset V} {T : Finset W} {A : Finset (V × W)}
    {t : W} (ht : t ∈ T) (ha : A ⊆ S ×ˢ T) (hfa : coordFixed S T A) :
    A = (S.filter fun v => (v, t) ∈ A) ×ˢ T := by
  ext ⟨v, w⟩
  constructor
  · intro h
    obtain ⟨hv, hw⟩ := mem_product.mp (ha h)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hv, (hfa v hv w hw t ht).mp h⟩, hw⟩
  · intro h
    obtain ⟨hv, hw⟩ := mem_product.mp h
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    exact (hfa v hv w hw t ht).mpr hv'

open scoped Classical in
theorem coord_round {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (T : Finset W) (n : ℤ) (ht : T.Nonempty)
    (h : hasCore (coordLift G) (S ×ˢ T) (n * T.card)) : hasCore G S n := by
  let N := n * (T.card : ℤ)
  obtain ⟨t, ht⟩ := ht
  have hp : ∀ R : Finset V, R ⊆ S →
      ∃ A B : Finset (V × W), A ⊆ S ×ˢ T ∧ B ⊆ S ×ˢ T ∧ Disjoint A B ∧
      N < (A.card : ℤ) ∧ N < (B.card : ℤ) ∧ 0 < score (coordLift G) A B N ∧
      coordFixed R T A ∧ coordFixed R T B := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨A, B, ha, hb, hd, hna, hnb, hscore⟩ := h
      exact ⟨A, B, ha, hb, hd, hna, hnb, hscore, by simp [coordFixed], by simp [coordFixed]⟩
    | @insert v R hvr ih =>
      intro hr
      have hv := hr (mem_insert_self v R)
      obtain ⟨A, B, ha, hb, hd, hna, hnb, hscore, hfa, hfb⟩ :=
        ih ((subset_insert v R).trans hr)
      have hf : ∀ x ∈ {v} ×ˢ T, ∀ y : V × W, adj (coordLift G) x y ↔
          adj (coordLift G) (v, t) y := by
        intro x hx y
        have hh : x.1 = v := mem_singleton.mp (mem_product.mp hx).1
        simp [adj, coordLift, hh]
      obtain ⟨A', B', ha', hb', hd', hna', hnb', hs'⟩ :=
        coord_flat_round (lift_oriented ho) A B ({v} ×ˢ T) N (v, t) hf hd hna hnb hscore
      have auxA : A' = A \ ({v} ×ˢ T) ∨ A' = (A \ ({v} ×ˢ T)) ∪ ({v} ×ˢ T) := by
        rcases ha' with rfl | rfl
        · left; ext x; simp
        · right; ext x; simp only [mem_union, mem_sdiff]
      have auxB : B' = B \ ({v} ×ˢ T) ∨ B' = (B \ ({v} ×ˢ T)) ∪ ({v} ×ˢ T) := by
        rcases hb' with rfl | rfl
        · left; ext x; simp
        · right; ext x; simp only [mem_union, mem_sdiff]
      obtain ⟨hasa, hfa'⟩ := coord_fixed_next hv hvr ha hfa auxA
      obtain ⟨hasb, hfb'⟩ := coord_fixed_next hv hvr hb hfb auxB
      exact ⟨A', B', hasa, hasb, hd', hna', hnb', hs', hfa', hfb'⟩
  obtain ⟨A, B, ha, hb, hd, hna, hnb, hs, hfa, hfb⟩ := hp S Subset.rfl
  let X := S.filter fun v => (v, t) ∈ A
  let Y := S.filter fun v => (v, t) ∈ B
  have hA : A = X ×ˢ T := coord_fixed_eq ht ha hfa
  have hB : B = Y ×ˢ T := coord_fixed_eq ht hb hfb
  have hxy : Disjoint X Y := by
    exact disjoint_left.mpr fun v hx hy =>
      disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [hA, card_product, Nat.cast_mul] at hna
  rw [hB, card_product, Nat.cast_mul] at hnb
  rw [hA, hB, lift_score] at hs
  have ht0 : (0 : ℤ) ≤ T.card := by omega
  refine ⟨X, Y, filter_subset _ _, filter_subset _ _, hxy, ?_, ?_, ?_⟩
  · exact lt_of_mul_lt_mul_right hna ht0
  · exact lt_of_mul_lt_mul_right hnb ht0
  · by_contra! h
    exact (not_le_of_gt hs) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
end Fdf
