/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPart

/-! # Coord Multipartite -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_cost_mono (n a b : ℤ) (hn : 0 ≤ n) (hab : a ≤ b) (hb : b ≤ n) :
    coordPartCost n b ≤ coordPartCost n a := by
  unfold coordPartCost
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 3 * n - a - b by omega)]

open scoped Classical in
theorem coord_cost_sum (n : ℤ) (S : Finset V) (T : Finset V) (f : V → ℤ)
    (hf : ∀ u ∈ T, f u ≤ (S.card : ℤ)) (hn : (S.card : ℤ) ≤ n) :
    (T.card : ℤ) * coordPartCost n S.card ≤ ∑ u ∈ T, coordPartCost n (f u) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_le_sum fun u hu => coord_cost_mono n _ _ (by omega) (hf u hu) hn

open scoped Classical in
theorem coord_flat_cost {G : V → V → Prop} (S : Finset V) (n : ℤ)
    (hs : (S.card : ℤ) = 3 * n) (hf : coordFlat G S) (h0 : ¬hasCore G S n) :
    0 ≤ ∑ u ∈ S, coordPartCost n ((coordClass G S u).card: ℤ) := by
  let f := fun u => ((coordClass G S u).card: ℤ)
  let g := fun u => coordPartCost n (f u)
  have hn : 0 ≤ n := by omega
  change 0 ≤ ∑ u ∈ S, g u
  by_cases h : ∀ u ∈ S, 0 ≤ g u
  · exact sum_nonneg h
  simp only [not_forall, not_le] at h
  obtain ⟨x, hx, hneg⟩ := h
  let X := coordClass G S x
  let W := S \ X
  let a := (X.card : ℤ)
  have ha : n < a ∧ a < 2 * n := by
    change (a - n) * (a - 2 * n) < 0 at hneg
    constructor
    · by_contra! hle
      exact (not_le_of_gt hneg) (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
    · by_contra! hge
      exact (not_le_of_gt hneg) (mul_nonneg (by omega) (by omega))
  have hxS : X ⊆ S := filter_subset _ _
  have hdX : Disjoint X W := sdiff_disjoint.symm
  have huX : X ∪ W = S := union_sdiff_of_subset hxS
  have hw : (W.card : ℤ) = 3 * n - a := by
    have hc := card_union_of_disjoint hdX
    rw [huX] at hc
    omega
  have sumclass (v : V) (hv : v ∈ S) :
      (∑ w ∈ coordClass G S v, g w) = f v * coordPartCost n (f v) := by
    calc
      _ = ∑ _w ∈ coordClass G S v, coordPartCost n (f v) :=
        sum_congr rfl fun w hw' => by simp only [g, f, coord_class_eq hf hv hw']
      _ = _ := by simp [f]
  have hsum : (∑ u ∈ S, g u) = a * coordPartCost n a + ∑ u ∈ W, g u := by
    have h0' := sum_union (f:=g) hdX
    have h1' : (∑ u ∈ X, g u) = a * coordPartCost n a := sumclass x hx
    rw [huX, h1'] at h0'
    exact h0'
  rw [hsum]
  by_cases hh : ∀ y ∈ W, f y ≤ 2 * n - a
  · have hlow : (W.card : ℤ) * coordPartCost n (2 * n - a) ≤ ∑ u ∈ W, g u := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun y hy => coord_cost_mono _ _ _ hn (hh y hy) (by omega)
    rw [hw] at hlow
    have hpos : 0 ≤ n * a * (a - n) :=
      mul_nonneg (mul_nonneg hn (by omega)) (by omega)
    unfold coordPartCost at hlow ⊢
    linarith only [hpos, hlow]
  simp only [not_forall, not_le] at hh
  obtain ⟨y, hy, hybig⟩ := hh
  let Y := coordClass G S y
  let T := W \ Y
  let b := (Y.card : ℤ)
  let c := (T.card : ℤ)
  have hyS := (mem_sdiff.mp hy).1
  have hyW : Y ⊆ W := coord_class_out hf hx hy
  have hyT : Disjoint Y T := sdiff_disjoint.symm
  have huy : Y ∪ T = W := union_sdiff_of_subset hyW
  have hb : b ≤ n := coord_class_small hf h0 hx ha.1 hy
  have hcy : 2 * n - a < b := hybig
  have hc : c = 3 * n - a - b := by
    have hc' := card_union_of_disjoint hyT
    rw [huy] at hc'
    omega
  have hsmall : ∀ w ∈ T, f w ≤ (T.card : ℤ) := by
    intro w hwt
    obtain ⟨hwW, hnY⟩ := mem_sdiff.mp hwt
    have h1 : coordClass G S w ⊆ W := coord_class_out hf hx hwW
    have hws : w ∈ S := (mem_sdiff.mp hwW).1
    have h2 : coordClass G S w ⊆ S \ Y := coord_class_out hf hyS (mem_sdiff.mpr ⟨hws, hnY⟩)
    have h3' : coordClass G S w ⊆ T := by
      intro v hv
      exact mem_sdiff.mpr ⟨h1 hv, (mem_sdiff.mp (h2 hv)).2⟩
    exact Int.ofNat_le.mpr (card_le_card h3')
  have hsumy : (∑ u ∈ W, g u) = b * coordPartCost n b + ∑ u ∈ T, g u := by
    have h0' := sum_union (f:=g) hyT
    have h1' : (∑ u ∈ Y, g u) = b * coordPartCost n b := sumclass y hyS
    rw [huy, h1'] at h0'
    exact h0'
  rw [hsumy]
  have hlow : c * coordPartCost n c ≤ ∑ u ∈ T, g u :=
    coord_cost_sum n T T f hsmall (by omega)
  rw [hc] at hlow
  have hpos : 0 ≤ (a - n) * (n - b) * (a + b - 2 * n) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  unfold coordPartCost at hlow ⊢
  linarith only [hpos, hlow]

open scoped Classical in
theorem coord_flat_nonpos {G : V → V → Prop} (ho : oriented G) (S : Finset V) (n : ℤ)
    (hs : (S.card : ℤ) = 3 * n) (hf : coordFlat G S) (h0 : ¬hasCore G S n) :
    h3 G S n ≤ 0 := by
  rw [coord_flat_h3 ho S n hs hf]
  exact neg_nonpos.mpr (coord_flat_cost S n hs hf h0)

end Fdf
