/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.MovingBoundary
public import LeanPool.FonDerFlaass.AllOrders.ShiftedDefs

/-!
# Size restrictions on the first boundary

If the original graph already has a nontrivial zero core, no enlargement
is needed. Otherwise deleting the copied vertex from the final positive
pair gives a strictly negative score in the original graph. The opposite
side must therefore have excess at least two.
-/

@[expose] public section

open Finset Fdf
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {x y : V} {S A B : Finset V} {k d : ℕ} {t : ℤ}

open scoped Classical in
private theorem erased_score (G : V → V → Prop) (t : ℤ) (A B : Finset V) (x y : V) :
    score G (A.erase y) (B.erase y) t =
      score (coordRemap G (coordCopy x y)) (A.erase y) (B.erase y) t := by
  have ne (u : V) (hu : u ∈ A.erase y ∪ B.erase y) : u ≠ y := by
    rcases mem_union.mp hu with h | h <;> exact (mem_erase.mp h).1
  apply coord_score_eq
  intro u hu v hv
  simp [coordRemap, coordCopy, ne u hu, ne v hv]

open scoped Classical in
theorem FirstCopy.contains (h : FirstCopy G S x y t A B k d) (h0 : ¬hasCore G S t) :
    x ∈ A ∨ x ∈ B := by
  by_contra! hn
  have hp := h.endPos
  have ha := h.endA
  have hb := h.endB
  rw [copiedSet_out h.subA hn.1] at hp ha
  rw [copiedSet_out h.subB hn.2] at hp hb
  rw [← erased_score] at hp
  exact h0 ⟨_, _, (erase_subset _ _).trans h.subA, (erase_subset _ _).trans h.subB,
    (h.disj.mono_left (erase_subset _ _)).mono_right (erase_subset _ _), ha, hb, hp⟩

open scoped Classical in
private theorem strict_score (h0 : ¬hasCore G S t) (hw : ¬WeakCore G S t)
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hta : t ≤ (A.card : ℤ)) (htb : t < (B.card : ℤ)) : score G A B t < 0 := by
  have h := no_core_score h0 ha hb hd hta htb.le
  exact lt_of_le_of_ne h fun he => hw ⟨A, B, ha, hb, hd, hta, htb.le, by omega, he⟩

open scoped Classical in
theorem FirstCopy.growth (h : FirstCopy G S x y t A B k d) (ho : oriented G)
    (hxa : x ∈ A) (hy : y ∈ S) (h0 : ¬hasCore G S t) (hw : ¬WeakCore G S t) :
    0 < k ∧ t + 2 ≤ ((copiedSet S x y B).card : ℤ) ∧
      (y ∉ A ∪ B → (d : ℤ) ≤ (B.card : ℤ) - t) := by
  have hxb := disjoint_left.mp h.disj hxa
  have hA := copiedSet_in hy h.subA hxa
  have hB := copiedSet_out (y := y) h.subB hxb
  have ha := h.endA
  have hb := h.endB
  have hp := h.endPos
  rw [hA] at ha hp
  rw [hB] at hb hp ⊢
  have hcard : ((A.erase y).card : ℤ) = ((insert y A).card : ℤ) - 1 := by
    have hc := card_erase_add_one (mem_insert_self y A)
    rw [erase_insert_eq_erase] at hc
    omega
  have hneg := strict_score h0 hw ((erase_subset y A).trans h.subA)
    ((erase_subset y B).trans h.subB)
    ((h.disj.mono_left (erase_subset _ _)).mono_right (erase_subset _ _)) (by omega) hb
  let R := coordRemap G (coordCopy x y)
  have hdel := score_erase_left (coord_remap_oriented ho (coordCopy x y))
    (insert y A) (B.erase y) t y (mem_insert_self _ _)
  rw [erase_insert_eq_erase, ← erased_score] at hdel
  have hle : score R (insert y A) (B.erase y) t - (((B.erase y).card : ℤ) - t) ≤
      score G (A.erase y) (B.erase y) t := by
    rw [hdel]
    exact le_trans (le_add_of_nonneg_right (deg_nonneg _ _ _))
      (le_add_of_nonneg_right (deg_nonneg _ _ _))
  change 0 < score R (insert y A) (B.erase y) t at hp
  have htb : t < (B.card : ℤ) := hb.trans_le (Int.ofNat_le.mpr (card_le_card (erase_subset _ _)))
  have horig := strict_score h0 hw h.subA h.subB h.disj h.startA htb
  have hk := h.numerator
  refine ⟨by omega, by omega, ?_⟩
  intro hn
  have ha' : y ∉ A := fun h => hn (mem_union_left _ h)
  have hb' : y ∉ B := fun h => hn (mem_union_right _ h)
  have hd := h.denominator
  rw [hA, hB] at hd
  change (d : ℤ) = score R (insert y A) (B.erase y) t - score G A B t at hd
  rw [erase_eq_of_notMem ha', erase_eq_of_notMem hb'] at hle
  rw [erase_eq_of_notMem hb'] at hd
  omega

open scoped Classical in
theorem FirstCopy.card_bounds (h : FirstCopy G S x y t A B k d) (hxa : x ∈ A)
    (hy : y ∈ S) :
    ((copiedSet S x y A).card : ℤ) ≤ (A.card : ℤ) + 1 ∧
    ((copiedSet S x y B).card : ℤ) ≤ (B.card : ℤ) ∧
    (y ∈ A ∪ B →
      ((copiedSet S x y A).card : ℤ) + (copiedSet S x y B).card = (A.card : ℤ) + B.card) ∧
    (y ∉ A ∪ B →
      ((copiedSet S x y A).card : ℤ) + (copiedSet S x y B).card = (A.card : ℤ) + B.card + 1) := by
  have hxb := disjoint_left.mp h.disj hxa
  rw [copiedSet_in hy h.subA hxa, copiedSet_out h.subB hxb]
  by_cases ha : y ∈ A
  · have hb := disjoint_left.mp h.disj ha
    rw [insert_eq_of_mem ha, erase_eq_of_notMem hb]
    simp [ha]
  by_cases hb : y ∈ B
  · rw [card_insert_of_notMem ha]
    have hh := card_erase_add_one hb
    simp [hb]
    omega
  · rw [card_insert_of_notMem ha, erase_eq_of_notMem hb]
    simp [ha, hb]
    ring

end FonDerFlaassV2
