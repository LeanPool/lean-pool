/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.KLevel

/-! # Oriented k-edges and their incidence counts -/

@[expose] public section

namespace Halving

open Finset KSets

/-- The is kedge data in the halving construction. -/
def IsKEdge (S : Finset Pt) (k : ℕ) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    ((S.filter fun r => 0 < orient p q r).card = k ∨
      (S.filter fun r => orient p q r < 0).card = k)

open Classical in
/--
The filtered set `(S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q`
used by `Halving`.
-/
noncomputable def kEdges (S : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsKEdge S k p q

open Classical in
private noncomputable def vertexPair {n : ℕ} (P : Fin n → Pt) (a b : Fin n → ℝ) (v : Pt) :
    Finset Pt :=
  (univ.filter fun r => lineValue a b r v.1 = v.2).image P

private theorem pair_mem_vertices {n : ℕ} (P : Fin n → Pt) {a b : Fin n → ℝ}
    (ha : Function.Injective a)
    (ht : ∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
      lineValue a b i s = lineValue a b j s → lineValue a b i s ≠ lineValue a b r s)
    {i j : Fin n} (hij : i ≠ j) {s : ℝ} (he : lineValue a b i s = lineValue a b j s)
    {k : ℕ} (hc : (univ.filter fun r => lineValue a b r s < lineValue a b i s).card = k) :
    {P i, P j} ∈ (kLevelVertices a b k).image (vertexPair P a b) := by
  classical
  let v := (s, lineValue a b i s)
  have hInt : lineIntersection a b i j = v := by
    have hs : (b i - b j) / (a j - a i) = s := by
      rw [div_eq_iff (sub_ne_zero.mpr (ha.ne hij.symm))]
      unfold lineValue at he
      linarith
    simp only [lineIntersection, hs, v]
  refine mem_image.mpr ⟨v, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, hInt⟩
  · exact subset_closure (show v ∈ {p : Pt | (∃ r, lineValue a b r p.1 = p.2) ∧
      levelBelow a b p = k} from ⟨⟨i, rfl⟩, hc⟩)
  · have hp : (univ.filter fun r => lineValue a b r v.1 = v.2) = {i, j} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, v]
      constructor
      · intro h
        by_contra! hn
        exact ht s i j r hij hn.1.symm hn.2.symm he h.symm
      · rintro (rfl | rfl)
        · rfl
        · exact he.symm
    unfold vertexPair
    rw [hp, image_insert, image_singleton]

private theorem side_counts {S : Finset Pt} {n : ℕ} {P : Fin n → Pt}
    {hP : Function.Injective P} (hSP : S = univ.map ⟨P, hP⟩) {t : ℝ} {C : Sweep (Fin n)}
    (hx : ∀ r, C.x r = (P r).1 + t * (P r).2) (hy : ∀ r, C.y r = (P r).2)
    {i j : Fin n} {k : ℕ} (he : IsKEdge S k (P i) (P j)) :
    (univ.filter fun r => C.val r (sl C i j) < C.val i (sl C i j)).card = k ∨
    (univ.filter fun r => C.val i (sl C i j) < C.val r (sl C i j)).card = k := by
  have hij : i ≠ j := fun e => he.2.2.1 (congrArg P e)
  have hc := he.2.2.2
  rw [hSP, filter_map, filter_map, card_map, card_map] at hc
  have hor (r : Fin n) : orient (P i) (P j) (P r) =
      -((C.x j - C.x i) * (C.val r (sl C i j) - C.val i (sl C i j))) :=
    by rw [orient_val C P t hx hy hij r, neg_neg]
  rcases lt_or_gt_of_ne (C.hx.ne hij.symm) with h | h
  · simp only [Function.comp_apply, Function.Embedding.coeFn_mk, hor, neg_pos, neg_lt_zero,
      mul_neg_iff,
      mul_pos_iff, sub_pos, sub_neg, h, not_lt_of_ge h.le, false_and,
      true_and, false_or] at hc
    exact hc.symm
  · simp only [Function.comp_apply, Function.Embedding.coeFn_mk, hor, neg_pos, neg_lt_zero,
      mul_neg_iff,
      mul_pos_iff, sub_pos, sub_neg, h, not_lt_of_ge h.le, false_and,
      true_and, or_false] at hc
    exact hc

theorem kEdges_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 2 * (k + 1) ≤ S.card →
      ((kEdges S k).card : ℝ) ≤ C * S.card * ((k + 1 : ℕ) : ℝ) ^ ε := by
  classical
  obtain ⟨K, hK, hb⟩ := kLevel_upper ε hε
  refine ⟨2 * K, by positivity, fun S hS k hk => ?_⟩
  obtain ⟨P, hPinj, t, C, hSP, -, hx, hy⟩ := exists_shear S ∅
  have hPS : ∀ r, P r ∈ S := by
    intro r
    rw [hSP]
    exact mem_map_of_mem _ (mem_univ r)
  have hsurj : ∀ p ∈ S, ∃ r, P r = p := by
    intro p hp
    rw [hSP] at hp
    obtain ⟨r, -, hr⟩ := mem_map.mp hp
    exact ⟨r, hr⟩
  have ht := noTriple_of_shear hS hPinj hPS hx hy
  have hv (i s) : lineValue C.x (-C.y) i s = C.val i s := by
    simp [lineValue, Sweep.val, mul_comm, sub_eq_add_neg]
  have hw (i s) : lineValue (-C.x) C.y i s = -C.val i s := by
    simp [lineValue, Sweep.val]
    ring
  have ha : Function.Injective (-C.x) := fun _ _ he => C.hx (neg_inj.mp he)
  have hp : ∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
      lineValue C.x (-C.y) i s = lineValue C.x (-C.y) j s →
      lineValue C.x (-C.y) i s ≠ lineValue C.x (-C.y) r s := by
    simp only [hv]
    exact ht
  have hn : ∀ s i j r, i ≠ j → i ≠ r → j ≠ r →
      lineValue (-C.x) C.y i s = lineValue (-C.x) C.y j s →
      lineValue (-C.x) C.y i s ≠ lineValue (-C.x) C.y r s := by
    simp only [hw, neg_inj, ne_eq]
    exact ht
  have hsub : kEdges S k ⊆
      (kLevelVertices C.x (-C.y) k).image (vertexPair P C.x (-C.y)) ∪
      (kLevelVertices (-C.x) C.y k).image (vertexPair P (-C.x) C.y) := by
    intro T hT
    obtain ⟨p, q, rfl, he⟩ := (mem_filter.mp hT).2
    obtain ⟨i, rfl⟩ := hsurj p he.1
    obtain ⟨j, rfl⟩ := hsurj q he.2.1
    have hij : i ≠ j := fun e => he.2.2.1 (congrArg P e)
    rcases side_counts hSP hx hy he with h | h
    · exact mem_union_left _ (pair_mem_vertices P C.hx hp hij (s := sl C i j)
        (by rw [hv, hv, val_sl C hij]) (by simpa only [hv] using h))
    · exact mem_union_right _ (pair_mem_vertices P ha hn hij (s := sl C i j)
        (by rw [hw, hw, val_sl C hij]) (by simpa only [hw, neg_lt_neg_iff] using h))
  have hcard := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)
  have hvb := hb S.card C.x (-C.y) C.hx hp k (by omega)
  have hwb := hb S.card (-C.x) C.y ha hn k (by omega)
  have hsum := (Nat.cast_le.mpr hcard : ((kEdges S k).card : ℝ) ≤ _)
  rw [Nat.cast_add] at hsum
  linarith

end Halving
