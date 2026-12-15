/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Janson.Setup

/-!
# Counting loop and double labels

Elementary counting facts about the labels of bad structures in a configuration model:

* `numDoubles_add_sameVertex`: `D + #{(p, q) ∈ L × L | f p.1 = f q.1} = L ^ 2`;
* `sameVertex_le`: under a degree bound `Δ`, `#{(p, q) ∈ L × L | f p.1 = f q.1} ≤ Δ ^ 2 L`;
* `numLoops_le`: under a degree bound `Δ`, `L ≤ Δ · #α`;
* `sum_powersetCard_badLabels`: splitting the `k`-subsets of bad labels according to the
  number of loop labels they contain.
-/

@[expose] public section

namespace SharpSingularity
open Finset

/-! ### A general splitting lemma for subsets of a disjoint sum -/

theorem card_filter_isLeft_eq_card_toLeft {X Y : Type*}
    (T : Finset (X ⊕ Y)) : (T.filter fun b => b.isLeft).card = T.toLeft.card := by
  classical
  have : T.filter (fun b => b.isLeft) = T.toLeft.map Function.Embedding.inl := by
    ext x
    cases x <;> simp
  rw [this, card_map]

theorem card_powersetCard_filter_toLeft {X Y : Type*}
    (A : Finset X) (D : Finset Y) (k a : ℕ) (ha : a ≤ k) :
    (((A.disjSum D).powersetCard k).filter fun T => T.toLeft.card = a).card =
      A.card.choose a * D.card.choose (k - a) := by
  classical
  rw [← card_powersetCard a A, ← card_powersetCard (k - a) D, ← card_product]
  refine card_nbij' (fun T => (T.toLeft, T.toRight)) (fun p => p.1.disjSum p.2)
    ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hsub, hcard⟩, hl⟩ := hT
    rw [subset_disjSum] at hsub
    have h2 := card_toLeft_add_card_toRight (u := T)
    simp only [mem_coe, mem_product, mem_powersetCard]
    refine ⟨⟨hsub.1, hl⟩, hsub.2, by omega⟩
  · rintro ⟨U, W⟩ hp
    simp only [mem_coe, mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hU, hUc⟩, hW, hWc⟩ := hp
    simp only [mem_coe, mem_filter, mem_powersetCard, toLeft_disjSum, card_disjSum]
    refine ⟨⟨disjSum_mono hU hW, by omega⟩, hUc⟩
  · intro T _
    exact toLeft_disjSum_toRight
  · rintro ⟨U, W⟩ _
    simp

theorem sum_powersetCard_disjSum {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (D : Finset Y) (k : ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ (A.map Function.Embedding.inl ∪ D.map Function.Embedding.inr).powersetCard k,
        g (T.filter fun b => b.isLeft).card =
      ∑ a ∈ range (k + 1), ((A.card.choose a * D.card.choose (k - a) : ℕ) : ℝ) * g a := by
  have hU : A.map Function.Embedding.inl ∪ D.map Function.Embedding.inr = A.disjSum D := by
    rw [← map_inl_disjUnion_map_inr, disjUnion_eq_union]
  rw [hU]
  simp_rw [card_filter_isLeft_eq_card_toLeft]
  have hmaps : ∀ T ∈ (A.disjSum D).powersetCard k, T.toLeft.card ∈ range (k + 1) := by
    intro T hT
    rw [mem_powersetCard] at hT
    have := card_toLeft_le (u := T)
    rw [mem_range]
    omega
  refine (sum_fiberwise_of_maps_to' hmaps g).symm.trans ?_
  refine sum_congr rfl fun a ha => ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard_filter_toLeft A D k a
    (Nat.lt_succ_iff.mp (mem_range.mp ha))]

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V] (f : α → V)

/-! ### Double count identity -/

omit [Fintype V] [DecidableEq α] in
theorem numDoubles_add_sameVertex :
    numDoubles f + ((loopLabels f ×ˢ loopLabels f).filter fun t => f t.1.1 = f t.2.1).card =
      numLoops f ^ 2 := by
  set L := loopLabels f
  have h1 : numDoubles f = ∑ p ∈ L, ∑ q ∈ L, (if f p.1 < f q.1 then 1 else 0) +
      ∑ p ∈ L, ∑ q ∈ L, (if f p.1 < f q.1 then 1 else 0) := by
    rw [numDoubles, doubleLabels, card_filter, sum_product, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_product, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_bool]
  have h2 : ((L ×ˢ L).filter fun t => f t.1.1 = f t.2.1).card =
      ∑ p ∈ L, ∑ q ∈ L, (if f p.1 = f q.1 then 1 else 0) := by
    rw [card_filter, sum_product]
  have h3 : numLoops f ^ 2 = ∑ p ∈ L, ∑ q ∈ L, 1 := by
    simp [numLoops, sq, L]
  have hswap : ∑ p ∈ L, ∑ q ∈ L, (if f p.1 < f q.1 then 1 else 0) =
      ∑ p ∈ L, ∑ q ∈ L, (if f q.1 < f p.1 then 1 else 0) := sum_comm
  rw [h1, h2, h3]
  nth_rw 2 [hswap]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy (f p.1) (f q.1) with h | h | h
  · simp [h, h.ne, lt_asymm h]
  · simp [h]
  · simp [h, h.ne', lt_asymm h]

/-! ### Same-vertex bound -/

omit [Fintype V] [LinearOrder V] [LinearOrder α] [DecidableEq α] in
theorem card_filter_vertex_prod_le (Δ : ℕ)
    (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ) (v : V) :
    ((univ.filter fun x => f x = v) ×ˢ (univ.filter fun x => f x = v)).card ≤ Δ ^ 2 := by
  rw [card_product, sq]
  exact Nat.mul_le_mul (hΔ v) (hΔ v)

omit [Fintype V] [DecidableEq α] [LinearOrder V] in
theorem sameVertex_le (Δ : ℕ) (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ) :
    ((loopLabels f ×ˢ loopLabels f).filter fun t => f t.1.1 = f t.2.1).card ≤
      Δ ^ 2 * numLoops f := by
  set L := loopLabels f
  have h : ((L ×ˢ L).filter fun t => f t.1.1 = f t.2.1).card =
      ∑ p ∈ L, (L.filter fun q => f p.1 = f q.1).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter]
  rw [h, numLoops, mul_comm]
  refine (sum_le_card_nsmul _ _ (Δ ^ 2) fun p _ => ?_).trans (by simp [L])
  refine le_trans (card_le_card ?_) (card_filter_vertex_prod_le f Δ hΔ (f p.1))
  intro q hq
  simp only [mem_filter, L, loopLabels, mem_univ, true_and] at hq
  simp only [mem_product, mem_filter, mem_univ, true_and]
  exact ⟨hq.2.symm, hq.1.2.symm.trans hq.2.symm⟩

/-! ### Loop count bound -/

omit [Fintype V] [LinearOrder V] in
omit [DecidableEq α] in
theorem numLoops_le (Δ : ℕ) (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ) :
    numLoops f ≤ Δ * Fintype.card α := by
  classical
  rw [numLoops, ← card_univ (α := α)]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _) Δ ?_
  intro x _
  refine le_trans ?_ (hΔ (f x))
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    simp only [coe_filter, loopLabels, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hp.1.2, hp.2]
  · intro p hp q hq hpq
    simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq

/-! ### Splitting subsets of bad labels -/

omit [Fintype V] in
theorem sum_powersetCard_badLabels (k : ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ (badLabels f).powersetCard k, g (T.filter fun b => b.isLeft).card =
      ∑ a ∈ range (k + 1), ((numLoops f).choose a * (numDoubles f).choose (k - a) : ℝ) * g a := by
  rw [badLabels, sum_powersetCard_disjSum]
  simp [numLoops, numDoubles]

end SharpSingularity
