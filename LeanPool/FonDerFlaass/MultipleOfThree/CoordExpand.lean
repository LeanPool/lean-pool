/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPairs

/-! # Coord Expand -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_extend_value {G : V → V → Prop} (ho : oriented G)
    (A B U X Y : Finset V) (n : ℤ) (P : V → Prop)
    (hx : ∀ v ∈ X, P v) (hy : ∀ v ∈ Y, ¬ P v) (hu : U = X ∪ Y)
    (hxy : Disjoint X Y) (hax : Disjoint A X) (hby : Disjoint B Y) :
    (∑ z ∈ U, 2 * (if P z then deg (adj G) A z - deg (adj G) B z + n
      else deg (adj G) B z - deg (adj G) A z + n))
      + (∑ z ∈ U, ∑ w ∈ U, (if (P z ↔ P w) then 1 else - 1) * bit (adj G z w)) =
      2 * (score G A B n - score G (A ∪ X) (B ∪ Y) n) := by
  let f := fun z => 2 * (if P z then deg (adj G) A z - deg (adj G) B z + n
      else deg (adj G) B z - deg (adj G) A z + n)
  let g := fun z w => (if (P z ↔ P w) then 1 else - 1) * bit (adj G z w)
  have hx1 : (∑ z ∈ X, f z) = 2 * (links G X A - links G X B + (X.card : ℤ) * n) := by
    calc
      _ = ∑ z ∈ X, 2 * (deg (adj G) A z - deg (adj G) B z + n) := by
        refine sum_congr rfl fun z hz => ?_
        simp [f, hx z hz]
      _ = _ := by rw [← mul_sum, sum_add_distrib, sum_sub_distrib]; simp [links]
  have hy1 : (∑ z ∈ Y, f z) = 2 * (links G Y B - links G Y A + (Y.card : ℤ) * n) := by
    calc
      _ = ∑ z ∈ Y, 2 * (deg (adj G) B z - deg (adj G) A z + n) := by
        refine sum_congr rfl fun z hz => ?_
        simp [f, hy z hz]
      _ = _ := by rw [← mul_sum, sum_add_distrib, sum_sub_distrib]; simp [links]
  have hxx : (∑ z ∈ X, ∑ w ∈ X, g z w) = links G X X := by
    refine sum_congr rfl fun z hz => sum_congr rfl fun w hw => ?_
    simp [g, hx z hz, hx w hw]
  have hyy : (∑ z ∈ Y, ∑ w ∈ Y, g z w) = links G Y Y := by
    refine sum_congr rfl fun z hz => sum_congr rfl fun w hw => ?_
    simp [g, hy z hz, hy w hw]
  have hxx' : (∑ z ∈ X, ∑ w ∈ Y, g z w) = -links G X Y := by
    unfold links deg
    simp_rw [← sum_neg_distrib]
    refine sum_congr rfl fun z hz => sum_congr rfl fun w hw => ?_
    simp [g, hx z hz, hy w hw]
  have hyy' : (∑ z ∈ Y, ∑ w ∈ X, g z w) = -links G Y X := by
    unfold links deg
    simp_rw [← sum_neg_distrib]
    refine sum_congr rfl fun z hz => sum_congr rfl fun w hw => ?_
    simp [g, hy z hz, hx w hw]
  change (∑ z ∈ U, f z) + (∑ z ∈ U, ∑ w ∈ U, g z w) = _
  rw [hu, sum_union hxy, hx1, hy1, sum_union hxy]
  simp_rw [sum_union hxy, sum_add_distrib]
  rw [hxx, hyy, hxx', hyy', links_diag ho, links_diag ho, links_reverse G Y X,
    score_add ho A B X Y n hax hby]
  ring

open scoped Classical in
theorem coord_extend (G : V → V → Prop) (A B C : Finset V) (n : ℤ) (P : V → Prop)
    (ho : oriented G) (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (ha : n < (A.card : ℤ)) (hb : n < (B.card : ℤ)) (hp : 0 < score G A B n)
    (hbest : ∀ X Y : Finset V, X ⊆ A ∪ B ∪ C → Y ⊆ A ∪ B ∪ C → Disjoint X Y →
      n ≤ (X.card : ℤ) → n ≤ (Y.card : ℤ) → pot G X Y n ≤ pot G A B n)
    (U : Finset V) (hu : U ⊆ C) :
    0 ≤ (∑ z ∈ U, 2 * (if P z then deg (adj G) A z - deg (adj G) B z + n
      else deg (adj G) B z - deg (adj G) A z + n))
      + ∑ z ∈ U, ∑ w ∈ U, (if (P z ↔ P w) then 1 else - 1) * bit (adj G z w) := by
  let X := U.filter P
  let Y := U.filter fun v => ¬ P v
  have hx : X ⊆ C := (filter_subset P U).trans hu
  have hy : Y ⊆ C := (filter_subset _ U).trans hu
  have hxy : Disjoint X Y := by
    exact disjoint_left.mpr fun v hv hw => (mem_filter.mp hw).2 (mem_filter.mp hv).2
  have hun : U = X ∪ Y := by
    ext v
    by_cases h : P v <;> simp [X, Y, h]
  have hca := (disjoint_union_left.mp hc).1
  have hcb := (disjoint_union_left.mp hc).2
  have hax := hca.mono_right hx
  have hby := hcb.mono_right hy
  have hup : Disjoint (A ∪ X) (B ∪ Y) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd, hca.mono_right hy⟩,
      disjoint_union_right.mpr ⟨(hcb.mono_right hx).symm, hxy⟩⟩
  have ha' : A ⊆ A ∪ X := subset_union_left
  have hb' : B ⊆ B ∪ Y := subset_union_left
  have haf := card_le_card ha'
  have hbf := card_le_card hb'
  have hsa : A ∪ X ⊆ A ∪ B ∪ C :=
    union_subset (subset_union_left.trans subset_union_left) (hx.trans subset_union_right)
  have hsb : B ∪ Y ⊆ A ∪ B ∪ C :=
    union_subset (subset_union_right.trans subset_union_left) (hy.trans subset_union_right)
  have h := hbest (A ∪ X) (B ∪ Y) hsa hsb hup (by omega) (by omega)
  rw [coord_extend_value ho A B U X Y n P (fun _ hz => (mem_filter.mp hz).2)
    (fun _ hz => (mem_filter.mp hz).2) hun hxy hax hby]
  unfold pot at h
  have hl : score G (A ∪ X) (B ∪ Y) n ≤ score G A B n := by
    by_contra! hn
    have h1 := mul_lt_mul_of_pos_left hn
      (show 0 < (A.card : ℤ) + B.card - 2 * n by omega)
    have h2 := mul_le_mul_of_nonneg_right
      (show (A.card : ℤ) + B.card - 2 * n ≤ ((A ∪ X).card : ℤ) + (B ∪ Y).card - 2 * n by omega)
      (le_trans hp.le hn.le)
    exact (not_lt_of_ge h) (h1.trans_le h2)
  omega
end Fdf
