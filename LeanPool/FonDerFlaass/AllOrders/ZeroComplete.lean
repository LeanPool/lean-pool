/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedDeficit
public import LeanPool.FonDerFlaass.AllOrders.ShiftedZero

/-!
# Complete exterior of a zero-score core

The vanishing mixed term makes the core independent on both sides. If the
exterior were larger than the threshold, it and the larger side would have
positive score. For thresholds at least two, the directed estimate on the
two sides now forces a positive deficit. At threshold one a count of arcs
suffices.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {A B C : Finset V}

open scoped Classical in
private theorem complete_directed (ho : oriented G) (hclean : clean G)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (t : ℤ)
    (ha : 2 ≤ (A.card : ℤ)) (hb : 2 ≤ (B.card : ℤ)) (hC : (C.card : ℤ) ≤ t)
    (he : err G A B = 0) (hx : arcs G B = 0) : 2 ≤ deficit G (A ∪ B ∪ C) (t + 2) := by
  have hq := qsum_ferrers G A B 2 ho hclean hd (by omega) ha hb hx
  rw [he] at hq
  have h := qsum_le_deficit G (A ∪ B) C (t + 2) 2 hc (by omega)
  omega

open scoped Classical in
private theorem complete_small (ho : oriented G)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hN : (A.card : ℤ) + B.card + C.card = 7) (hC : (C.card : ℤ) ≤ 1)
    (hs : (A.card : ℤ) = 1 ∨ (B.card : ℤ) = 1)
    (hx : arcs G A = 0) (hy : arcs G B = 0) (hz : arcs G C = 0) :
    2 ≤ deficit G (A ∪ B ∪ C) (1 + 2) := by
  have h := deficit_tangent G (A ∪ B ∪ C) (1 + 2) 1
  rw [card_union_of_disjoint hc, Nat.cast_add, card_union_of_disjoint hd, Nat.cast_add, hN,
    arcs_union ho _ _ hc, arcs_union ho _ _ hd, hx, hy, hz] at h
  have h1 := links_missing G A B
  have h2 := links_missing G (A ∪ B) C
  rw [card_union_of_disjoint hd, Nat.cast_add] at h2
  have hm1 := miss_nonneg G A B
  have hm2 := miss_nonneg G (A ∪ B) C
  have hc' : (C.card : ℤ) = 0 ∨ (C.card : ℤ) = 1 := by omega
  rcases hs with hh | hh <;> rcases hc' with hh' | hh' <;>
    rw [hh] at h1 <;> rw [hh, hh'] at h2 <;> omega

open scoped Classical in
private theorem complete_size (t : ℤ) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hc : Disjoint (A ∪ B) C) (hl : t < (A.card : ℤ) ∨ t < (B.card : ℤ))
    (hx : arcs G A = 0) (hy : arcs G B = 0) (hz : arcs G C = 0)
    (hfull : ∀ i ∈ C, ∀ v ∈ A ∪ B, adj G i v) : (C.card : ℤ) ≤ t := by
  by_contra! h
  have side (X : Finset V) (hX : X ⊆ A ∪ B) (hx' : arcs G X = 0) (ht : t <
    (X.card : ℤ)) : False := by
    apply hno
    refine ⟨C, X, subset_union_right, hX.trans subset_union_left, (hc.mono_left hX).symm, h, ht, ?_⟩
    have hm : miss G C X = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun v hv => ?_
      simp [bit, hfull i hi v (hX hv)]
    rw [score, err, hz, hx', hm, zero_add, zero_add, sub_zero]
    exact mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)
  exact hl.elim (side A subset_union_left hx) (side B subset_union_right hy)

open scoped Classical in
theorem zeroCore_complete (ho : oriented G) (hclean : clean G)
    (t α β : ℤ) (ht : 0 < t) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 1 ≤ α + β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 4 - (α + β)) (hz : score G A B t = 0)
    (hp : 0 < (C.card : ℤ)) (hmix : shiftedMixed4 G A B C = 0) (hm : miss G A B = 0)
    (hfull : ∀ i ∈ C, ∀ v ∈ A ∪ B, adj G i v) (hind : ∀ i ∈ C, ∀ j ∈ C, ¬adj G i j) :
    2 ≤ deficit G (A ∪ B ∪ C) (t + 2) := by
  rw [shiftedMixed4_complete ho hd hfull] at hmix
  have hi := (mul_eq_zero.mp hmix).resolve_left (ne_of_gt (mul_pos (by omega) hp))
  have h0 := arcs_nonneg G A
  have h1 := arcs_nonneg G B
  have hx : arcs G A = 0 := by omega
  have hy : arcs G B = 0 := by omega
  have hc0 : arcs G C = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have hn : ¬G i j := fun h => hind i hi j hj (Or.inl h)
    simp [bit, hn]
  have he : err G A B = 0 := by rw [err, hi, hm, zero_add]
  have hsize := complete_size t hno hc (by omega) hx hy hc0 hfull
  by_cases ht2 : 2 ≤ t
  · exact complete_directed ho hclean hd hc t (by omega) (by omega) hsize he hy
  · have hs : α = 0 ∨ β = 0 := by
      apply mul_eq_zero.mp
      rw [score, ha, hb, he, sub_zero] at hz
      linarith only [hz]
    rw [show t = 1 by omega]
    exact complete_small ho hd hc (by omega) (by omega)
      (by omega) hx hy hc0

end FonDerFlaassV2
