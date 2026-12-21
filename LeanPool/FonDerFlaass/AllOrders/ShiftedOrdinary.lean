/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedPay
public import LeanPool.FonDerFlaass.AllOrders.ShiftedSame
public import LeanPool.FonDerFlaass.AllOrders.ShiftedDistance

/-!
# Exterior estimate in the ordinary range

It suffices to bound the exterior degree of each vertex. In particular
a class of independent twins need not be charged for its diagonal.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2
variable {V : Type}

open scoped Classical in
private def sameFee (R : V → V → Prop) (P : V → Prop) (W : V → ℤ)
    (i j : V) : ℤ :=
  if (P i ↔ P j) ∧ R i j then min (W i) (W j) else 0

open scoped Classical in
private def pairBudget (R : V → V → Prop) (P S : V → Prop) (u x : V → ℤ)
    (D : ℤ) (i j : V) : ℤ :=
  D * (2 * u i * bit (R i j) + outerExtra P S x i j)

open scoped Classical in
private theorem fee_spec {R : V → V → Prop} (hr : symm0 R)
    (P : V → Prop) (W : V → ℤ) (D : ℤ) (i j : V)
    (hi : 0 ≤ W i ∧ W i ≤ D) (hj : 0 ≤ W j ∧ W j ≤ D) :
    0 ≤ sameFee R P W i j ∧ sameFee R P W i j ≤ D ∧
    sameFee R P W i j = sameFee R P W j i ∧
    (sameFee R P W i j ≠ 0 → (P i ↔ P j) ∧ R i j) := by
  have h : ((P j ↔ P i) ∧ R j i) ↔ ((P i ↔ P j) ∧ R i j) :=
    ⟨fun f => ⟨f.1.symm, hr.2 _ _ f.2⟩, fun f => ⟨f.1.symm, hr.2 _ _ f.2⟩⟩
  unfold sameFee
  simp only [h, min_comm (W j) (W i)]
  split <;> simp_all
  omega

open scoped Classical in
private theorem fee_row (R : V → V → Prop) (C : Finset V) (P : V → Prop)
    (W : V → ℤ) (t D x : ℤ) (i : V) (hx : 0 ≤ x)
    (hw : W i ≤ 2 * x) (hdeg : deg R C i ≤ t) (hd : 2 * t ≤ D) :
    ∑ j ∈ C, sameFee R P W i j ≤ D * x := by
  calc
    _ ≤ ∑ j ∈ C, 2 * x * bit (R i j) := by
      refine sum_le_sum fun j _ => ?_
      by_cases he : R i j
      · simp only [sameFee, Fdf.bit, he, and_true, ↓reduceIte, mul_one]
        split <;> omega
      · simp [sameFee, Fdf.bit, he]
    _ = 2 * x * deg R C i := (mul_sum _ _ _).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show 2 * deg R C i ≤ D by omega) hx
      linarith only [hh]

open scoped Classical in
private theorem budget_row (R : V → V → Prop) (C : Finset V) (P : V → Prop)
    (u x c : V → ℤ) (t r v : ℤ) (i : V)
    (hd : 0 < 2 * t + r) (hu : 0 ≤ u i) (hx : 0 ≤ x i) (hc : 0 ≤ c i)
    (hdeg : deg R C i ≤ t - v) :
    let D := 2 * t + r
    let S := outerChosen C P c
    let W := outerLamb t r S x
    D * (W i * (2 * c i)) + 4 * (∑ j ∈ C, pairBudget R P S u x D i j) ≤
      4 * D * (x i * c i + 2 * t * u i - 2 * v * u i) := by
  intro D S W
  have he : W i * c i + 2 * (∑ j ∈ C, outerExtra P S x i j) ≤ 2 * x i * c i := by
    by_cases h : S i
    · simp only [W, outerLamb, outerExtra, h, ↓reduceIte, sum_const_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (outerWeight_le_size _ _ _) hc
    · have hle : outerOpp C P i ≤ c i := le_of_not_gt h
      simp only [W, outerLamb, outerExtra, h, ↓reduceIte, zero_mul, zero_add, ← sum_mul]
      change 2 * (outerOpp C P i * x i) ≤ 2 * x i * c i
      linarith only [mul_le_mul_of_nonneg_right hle hx]
  have hbudget : (∑ j ∈ C, pairBudget R P S u x D i j) =
      D * (2 * u i * deg R C i + ∑ j ∈ C, outerExtra P S x i j) := by
    simp only [pairBudget, sum_add_distrib, ←mul_sum, deg]
  rw [hbudget]
  have hn : 0 ≤ D := hd.le
  have h1 := mul_le_mul_of_nonneg_left he hn
  have h2 := mul_le_mul_of_nonneg_left hdeg (mul_nonneg hn hu)
  linarith only [h1, h2]

open scoped Classical in
private theorem ordinary_same {R : V → V → Prop} {A B C : Finset V}
    (t α β : ℤ) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (i j : V) (hp : outerType R A B i ↔ outerType R A B j) (he : R i j) :
    let P := outerType R A B
    let x := outerSize R A B
    let u := outerSmall R A B
    let c := outerDelta R A B t
    let S := outerChosen C P c
    let W := outerLamb t (α + β) S x
    let F := outerPair R (A ∪ B) t (α + β)
    let D := 2 * t + (α + β)
    W i * W j ≤ 2 * D * (F i j + 2 * (u i + u j)) + 2 * min (W i) (W j) * outerOpp C P i := by
  intro P x u c S W F D
  have hx (z : V) : 0 ≤ x z := abs_nonneg _
  have hw (z : V) : 0 ≤ W z := by
    by_cases h : S z
    · simpa only [W, outerLamb, ite_eq_left h] using
        outerWeight_nonneg t (α + β) (x z) ht.le (by omega) (hx z)
    · simp [W, outerLamb, h]
  have ho : 0 ≤ outerOpp C P i := sum_nonneg fun _ _ => bit_nonneg _
  have hh := shifted_same_lower hd t α β ha hb i j he hp
  have hF : 0 ≤ F i j + 2 * (u i + u j) := by
    apply le_trans _ hh
    exact add_nonneg (by split <;> omega) (abs_nonneg _)
  have hnon := add_nonneg
    (mul_nonneg (show 0 ≤ 2 * D by unfold D; omega) hF)
    (mul_nonneg (show 0 ≤ 2 * min (W i) (W j) by have := hw i; have := hw j; omega) ho)
  by_cases hi : S i
  swap
  · simpa only [show W i = 0 by simp [W, outerLamb, hi], zero_mul] using hnon
  by_cases hj : S j
  swap
  · simpa only [show W j = 0 by simp [W, outerLamb, hj], mul_zero] using hnon
  have hsame : outerOpp C P j = outerOpp C P i := by
    unfold outerOpp
    refine sum_congr rfl fun z _ => ?_
    rw [show P j ↔ P i from hp.symm]
  change outerDelta R A B t i < outerOpp C P i at hi
  change outerDelta R A B t j < outerOpp C P j at hj
  have hwi : W i = min (2 * x i) D := ite_eq_left hi
  have hwj : W j = min (2 * x j) D := ite_eq_left hj
  rw [hwi, hwj]
  rw [shifted_delta_formula R A B t α β ha hb] at hi hj
  rw [hsame] at hj
  by_cases h : outerType R A B i
  · simp only [ite_eq_left h, ite_eq_left (hp.mp h)] at hi hj hh
    exact shifted_same_ordinary t α β (x i) (x j) (u i) (u j) (F i j)
      (outerOpp C P i) ht.le hα hβ (hx i) (hx j) ho hi.le hj.le hh
  · have hj' : ¬outerType R A B j := fun a => h (hp.mpr a)
    simp only [ite_eq_right h, ite_eq_right hj'] at hi hj hh
    have h' := shifted_same_ordinary t β α (x i) (x j) (u i) (u j) (F i j)
      (outerOpp C P i) ht.le hβ hα (hx i) (hx j) ho hi.le hj.le hh
    rw [add_comm β α] at h'
    exact h'

open scoped Classical in
private theorem ordinary_opposite {R : V → V → Prop} {A B C : Finset V}
    (t α β : ℤ) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (i j : V) (hp : ¬(outerType R A B i ↔ outerType R A B j)) (he : R i j) :
    let P := outerType R A B
    let x := outerSize R A B
    let u := outerSmall R A B
    let c := outerDelta R A B t
    let S := outerChosen C P c
    let W := outerLamb t (α + β) S x
    let F := outerPair R (A ∪ B) t (α + β)
    let D := 2 * t + (α + β)
    let p := outerExtra P S x
    (-(W i * W j)) ≤ 2 * D * (F i j + 2 * (u i + u j) + p i j + p j i) := by
  intro P x u c S W F D p
  have hsize (z : V) : x z ≤ t + (α + β) := shifted_size_upper R A B t α β hα hβ ha hb z
  have hnon (z : V) : 0 ≤ x z := abs_nonneg _
  have hd0 : 0 ≤ 2 * D := by unfold D; omega
  obtain ⟨hxy, _, hpair⟩ := shifted_opposite_lower hd t α β ha hb i j hp
  have hdiff : t + (α + β) - x i - x j ≤ F i j + 2 * (u i + u j) := by
    unfold F
    rw [outerPair, ite_eq_left he]
    change outerDiff R (A ∪ B) i j ≤ x i + x j + 2 * (u i + u j) at hpair
    omega
  have hp' : ¬(P j ↔ P i) := fun h => hp h.symm
  change ¬(P i ↔ P j) at hp
  have hi0 := hnon i
  have hj0 := hnon j
  have hi1 := hsize i
  have hj1 := hsize j
  by_cases hi : S i
  · by_cases hj : S j
    · have hu := outer_cross_hi t (α + β) (x i) (x j) ht.le (by omega) hi1 hj1 hxy
      simp only [W, p, outerExtra, outerLamb, ite_eq_left hi, ite_eq_left hj, add_zero]
      apply le_trans _ (mul_le_mul_of_nonneg_left hdiff hd0)
      unfold D
      linarith only [hu]
    · simp only [outerLamb, hi, ↓reduceIte, hj, mul_zero, neg_zero, outerExtra, add_zero, Fdf.bit,
        hp', not_false_eq_true, one_mul, ge_iff_le, W, p]
      exact mul_nonneg hd0 (by omega)
  · have hpp : 0 ≤ p j i := by
      by_cases h : S j <;> simp [p, outerExtra, h, hp', Fdf.bit, hj0]
    rw [show W i = 0 by simp [W, outerLamb, hi], zero_mul, neg_zero]
    rw [show p i j = x i by simp [p, outerExtra, hi, hp, Fdf.bit]]
    exact mul_nonneg hd0 (by omega)

open scoped Classical in
theorem shiftedExterior_ordinary {R : V → V → Prop} (hr : symm0 R)
    (A B C : Finset V) (t α β v : ℤ)
    (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hv : 0 ≤ v) (hdeg : ∀ i ∈ C, deg R C i ≤ t - v)
    (hext : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ i ∈ U, 2 * outerDelta R A B t i)+
        ∑ i ∈ U, ∑ j ∈ U, outerBias R (outerType R A B) i j) :
    12 * v * (∑ i ∈ C, outerSmall R A B i) ≤ shiftedExterior6 R A B C t α β := by
  let D := 2 * t + (α + β)
  let P := outerType R A B
  let c := outerDelta R A B t
  let x := outerSize R A B
  let u := outerSmall R A B
  let S := outerChosen C P c
  let W := outerLamb t (α + β) S x
  let K := sameFee R P W
  let F := outerPair R (A ∪ B) t (α + β)
  let p := outerExtra P S x
  let B' := pairBudget R P S u x D
  let pt := fun i => outerPoint R A B t α β i - 2 * v * u i
  have hD : 0 < D := by unfold D; omega
  have hx (i : V) : 0 ≤ x i := abs_nonneg _
  have hu (i : V) : 0 ≤ u i := le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _)
  have hc (i : V) (hi : i ∈ C) : 0 ≤ c i := by
    have h := hext {i} (singleton_subset_iff.mpr hi)
    simp [outerBias, Fdf.bit, hr.1 i] at h
    unfold c
    omega
  have hw (i : V) : 0 ≤ W i ∧ W i ≤ D ∧ W i ≤ 2 * x i := by
    by_cases h : S i
    · simp only [W, outerLamb, ite_eq_left h]
      exact ⟨outerWeight_nonneg _ _ _ ht.le (by omega) (hx i), outerWeight_le_cap _ _ _,
        outerWeight_le_size _ _ _⟩
    · simp only [W, outerLamb, ite_eq_right h]
      have := hx i
      omega
  have hw' (i : V) (_ : i ∈ C) : 0 ≤ W i ∧ W i ≤ D := ⟨(hw i).1, (hw i).2.1⟩
  have hbudget (i : V) (hi : i ∈ C) :
      D * (W i * (2 * c i)) + 4 * (∑ j ∈ C, B' i j) ≤ 4 * D * pt i := by
    unfold pt
    rw [shifted_point_formula R A B t α β ha hb]
    exact budget_row R C P u x c t (α + β) v i hD (hu i) (hx i) (hc i hi) (hdeg i hi)
  have hpair (i : V) (_ : i ∈ C) (j : V) (_ : j ∈ C) :
      D * (W i * W j * outerBias R P i j) ≤
        2 * D * (D * F i j + B' i j + B' j i + K i j * outerOpp C P i -
          D * (bit (outerCrossFree R P i j) * (x i + x j))) := by
    have hsym : R j i ↔ R i j := ⟨hr.2 _ _, hr.2 _ _⟩
    by_cases he : R i j
    · by_cases hp : P i ↔ P j
      · have hm : W i * W j ≤ 2 * D * (F i j + 2 * (u i + u j)) + 2 * min (W i) (W j)
        * outerOpp C P i :=
          ordinary_same (C:=C) t α β ht hα hβ hd ha hb i j hp he
        have h1 : B' i j = D * (2 * u i) := by
          simp [B', pairBudget, outerExtra, Fdf.bit, hp, he]
        have h2 : B' j i = D * (2 * u j) := by
          simp [B', pairBudget, outerExtra, Fdf.bit, hp.symm, hsym.mpr he]
        rw [h1, h2]
        simp only [K, sameFee, hp, he, outerBias, outerCrossFree, Fdf.bit, ↓reduceIte,
          true_and, not_true_eq_false, false_and, mul_one, zero_mul, mul_zero, sub_zero]
        linarith only [mul_le_mul_of_nonneg_left hm hD.le]
      · have hm : -(W i * W j) ≤ 2 * D * (F i j + 2 * (u i + u j) + p i j + p j i) :=
          ordinary_opposite (C:=C) t α β ht hα hβ hd ha hb i j hp he
        have h1 : B' i j = D * (2 * u i + p i j) := by
          simp [B', pairBudget, p, Fdf.bit, he]
        have h2 : B' j i = D * (2 * u j + p j i) := by
          simp [B', pairBudget, p, Fdf.bit, hsym.mpr he]
        rw [h1, h2]
        simp [K, sameFee, hp, he, outerBias, outerCrossFree, Fdf.bit]
        linarith only [mul_le_mul_of_nonneg_left hm hD.le]
    · have hB (a b : V) : 0 ≤ B' a b := by
        apply mul_nonneg hD.le
        apply add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hu a)) (bit_nonneg _))
        unfold outerExtra
        split
        · exact le_rfl
        · exact mul_nonneg (bit_nonneg _) (hx a)
      have hF : bit (outerCrossFree R P i j) * (x i + x j) ≤ F i j := by
        unfold F
        rw [outerPair, ite_eq_right he]
        by_cases hp : P i ↔ P j
        · rw [show bit (outerCrossFree R P i j) = 0 by simp [outerCrossFree, hp, Fdf.bit], zero_mul]
          exact sum_nonneg fun _ _ => bit_nonneg _
        · rw [show bit (outerCrossFree R P i j) = 1 by simp [outerCrossFree, hp, he, Fdf.bit],
          one_mul]
          exact (shifted_opposite_lower hd t α β ha hb i j hp).2.1
      rw [show K i j = 0 by simp [K, sameFee, he], zero_mul,
        show outerBias R P i j = 0 by simp [outerBias, he, Fdf.bit], mul_zero, mul_zero]
      apply mul_nonneg (show 0 ≤ 2 * D by omega)
      linarith only [mul_le_mul_of_nonneg_left hF hD.le, hB i j, hB j i]
  have hflow := shifted_flow hr C P x c W pt K B' F D D hD hD hw'
    (fun i hi j hj => fee_spec hr P W D i j (hw' i hi) (hw' j hj))
    (fun i hi => fee_row R C P W t D (x i) i (hx i) (hw i).2.2
      (le_trans (hdeg i hi) (by omega)) (by unfold D; omega))
    hbudget hpair hext
  simp only [pt, sum_sub_distrib, ← mul_sum] at hflow
  unfold shiftedExterior6
  unfold u F at hflow
  linarith only [hflow]

end FonDerFlaassV2
