/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.CopySize

/-!
# Classification of the first crossing

A label outside the two core sides keeps all d copies unless it is y,
which keeps d - k. If y is outside, the core gains k vertices and the
same size estimate applies. The only smaller case has denominator two.
-/

@[expose] public section

open Finset Fdf
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {x y : V} {S A B : Finset V}
  {k d : ℕ} {t s : ℤ}

open scoped Classical in
private theorem moving_disjoint (h : Disjoint A B) (S : Finset V) (x y : V) (k d : ℕ) :
    Disjoint (movingSet S x y k d A) (movingSet S x y k d B) :=
  disjoint_left.mpr fun _ hu hv => disjoint_left.mp h (mem_filter.mp hu).2 (mem_filter.mp hv).2

open scoped Classical in
private theorem positive_excess (ha : A ⊆ S) (h0 : t ≤ (A.card : ℤ))
    (h1 : t < ((copiedSet S x y A).card : ℤ)) (hk : 0 < k) (hkd : k < d) :
    t * d < ((movingSet S x y k d A).card : ℤ) := by
  apply sub_pos.mp
  rw [moving_excess S A ha x y hkd.le]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (show 0 ≤ (d : ℤ) - k by omega) (sub_nonneg.mpr h0))
    (mul_pos (show 0 < (k : ℤ) by omega) (sub_pos.mpr h1))

open scoped Classical in
private theorem FirstCopy.exterior (h : FirstCopy G S x y t A B k d)
    (hx : x ∈ S) (hy : y ∈ S) (hxa : x ∈ A) (hn : (S.card : ℤ) = 3 * t + 2 * s)
    (hwide : 2 * s - 1 ≤ (A.card : ℤ) + B.card - 2 * t) :
    ExteriorTwins (movingGraph G x y k)
      ((S ×ˢ range d) \ (movingSet S x y k d A ∪ movingSet S x y k d B)) (t * d) := by
  let U := movingSet S x y k d A
  let W := movingSet S x y k d B
  let C := (S ×ˢ range d) \ (U ∪ W)
  have hsub : U ∪ W ⊆ S ×ˢ range d := union_subset (filter_subset _ _) (filter_subset _ _)
  have htot : (C.card : ℤ) + ((U.card : ℤ) + W.card) = (3 * t + 2 * s) * d := by
    have hc := card_sdiff_add_card_eq_card hsub
    rw [card_union_of_disjoint (show Disjoint U W from moving_disjoint h.disj S x y k d),
      card_product, card_range] at hc
    rw [← hn]
    exact_mod_cast hc
  intro z hz
  let v := movingLabel x y k z
  have hv : v ∈ S := movingLabel_mem hx y k (mem_sdiff.mp hz).1
  have hvout : v ∉ A ∪ B := by
    intro hmem
    apply (mem_sdiff.mp hz).2
    rcases mem_union.mp hmem with ha | hb
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hb⟩)
  refine ⟨movingSet S x y k d {v}, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hwP, hwv⟩ := mem_filter.mp hw
    refine mem_sdiff.mpr ⟨hwP, ?_⟩
    intro hw'
    apply hvout
    rw [← mem_singleton.mp hwv]
    rcases mem_union.mp hw' with hu | hw
    · exact mem_union_left _ (mem_filter.mp hu).2
    · exact mem_union_right _ (mem_filter.mp hw).2
  · have hk := h.before
    have hw0 := mul_le_mul_of_nonneg_left hwide (show 0 ≤ (d : ℤ) - k by omega)
    obtain ⟨_, _, hyin, hyout⟩ := h.card_bounds hxa hy
    have hw1 : 2 * s ≤ ((copiedSet S x y A).card : ℤ) + (copiedSet S x y B).card - 2 * t +
        (copiedSet S x y {v}).card := by
      by_cases hmem : y ∈ A ∪ B
      · have hne : v ≠ y := fun h => hvout (h.symm ▸ hmem)
        have hv' : v ∈ copiedSet S x y {v} :=
          mem_filter.mpr ⟨hv, by simp [coordCopy, hne]⟩
        have hp := card_pos.mpr ⟨v, hv'⟩
        have hc' := hyin hmem
        omega
      · have hc' := hyout hmem
        omega
    have hw1' := mul_le_mul_of_nonneg_left hw1 (Int.natCast_nonneg k)
    change (C.card : ℤ) - t * d ≤ _
    unfold U W at htot
    rw [moving_card S A h.subA _ _ hk.le, moving_card S B h.subB _ _ hk.le] at htot
    rw [moving_card S {v} (singleton_subset_iff.mpr hv) _ _ hk.le, card_singleton, Nat.cast_one]
    unfold segment at htot ⊢
    linarith only [htot, hw0, hw1']
  · intro w hw z'
    have he : movingLabel x y k w = movingLabel x y k z :=
      mem_singleton.mp (mem_filter.mp hw).2
    simp only [adj, movingGraph, he]

open scoped Classical in
private theorem FirstCopy.small (h : FirstCopy G S x y t A B k d)
    (ho : oriented G) (hy : y ∈ S) (hxa : x ∈ A) (hs : s = 1 ∨ s = 2)
    (h0 : ¬hasCore G S t) (hw : ¬WeakCore G S t)
    (hnarrow : ¬ 2 * s - 1 ≤ (A.card : ℤ) + B.card - 2 * t) :
    d = 2 ∧ s = 2 ∧ ((movingSet S x y k d A).card : ℤ) = 2 * t + 1 ∧
      ((movingSet S x y k d B).card : ℤ) = 2 * t + 4 := by
  obtain ⟨hk, hb, hstep⟩ := h.growth ho hxa hy h0 hw
  obtain ⟨ha', hb', hyin, _⟩ := h.card_bounds hxa hy
  have ha := h.startA
  have hA := h.endA
  have hkd := h.before
  have hyout : y ∉ A ∪ B := by
    intro hmem
    have := hyin hmem
    omega
  have hd := hstep hyout
  rw [moving_card S A h.subA _ _ hkd.le, moving_card S B h.subB _ _ hkd.le]
  have hk1 : k = 1 := by omega
  have hd2 : d = 2 := by omega
  rw [hk1, hd2, segment, segment]
  omega

open scoped Classical in
/-- A first crossing either produces a nontrivial zero core in the original
graph or an integer boundary graph with controlled exterior classes. -/
theorem copy_boundary (ho : oriented G) (S : Finset V) (t s : ℤ)
    (hs : s = 1 ∨ s = 2) (hn : (S.card : ℤ) = 3 * t + 2 * s)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (_hne : x ≠ y) (hna : ¬adj G x y)
    (h0 : ¬hasCore G S t) (h1 : hasCore (coordRemap G (coordCopy x y)) S t) :
    WeakCore G S t ∨ ∃ k d : ℕ, 0 < k ∧ k < d ∧
      ¬hasCore (movingGraph G x y k) (S ×ˢ range d) (t * d) ∧
      ∃ A B : Finset (V × ℕ), A ⊆ S ×ˢ range d ∧ B ⊆ S ×ˢ range d ∧ Disjoint A B ∧
      t * d ≤ (A.card : ℤ) ∧ t * d ≤ (B.card : ℤ) ∧ 1 ≤ (A.card : ℤ) + B.card - 2 * (t * d) ∧
      score (movingGraph G x y k) A B (t * d) = 0 ∧
      (ExteriorTwins (movingGraph G x y k) ((S ×ˢ range d) \ (A ∪ B)) (t * d) ∨
        (d = 2 ∧ s = 2 ∧ (A.card : ℤ) = 2 * t + 1 ∧ (B.card : ℤ) = 2 * t + 4)) := by
  by_cases hw : WeakCore G S t
  · exact Or.inl hw
  right
  obtain ⟨A, B, k, d, h, hxa⟩ :
      ∃ A B : Finset V, ∃ k d : ℕ, FirstCopy G S x y t A B k d ∧ x ∈ A := by
    obtain ⟨A, B, k, d, h⟩ := obtain_firstCopy ho S t hx hy hna h0 h1
    rcases h.contains h0 with ha | hb
    · exact ⟨A, B, k, d, h, ha⟩
    · exact ⟨B, A, k, d, h.swap, hb⟩
  have hk := (h.growth ho hxa hy h0 hw).1
  have ha := positive_excess h.subA h.startA h.endA hk h.before
  have hb := positive_excess h.subB h.startB h.endB hk h.before
  refine ⟨k, d, hk, h.before, h.noPos, movingSet S x y k d A, movingSet S x y k d B,
    filter_subset _ _, filter_subset _ _, moving_disjoint h.disj S x y k d,
    ha.le, hb.le, by omega, h.zero, ?_⟩
  by_cases hwide : 2 * s - 1 ≤ (A.card : ℤ) + B.card - 2 * t
  · exact Or.inl (h.exterior hx hy hxa hn hwide)
  · exact Or.inr (h.small ho hy hxa hs h0 hw hwide)

end FonDerFlaassV2
