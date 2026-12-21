/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedPair
public import LeanPool.FonDerFlaass.AllOrders.ShiftedDistance

/-!
# Exterior edge costs with a fractional charge

A coefficient q is an upper bound for the exterior degree. It can
exceed the threshold t when the excess of the core is small.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2
variable {V : Type}

open scoped Classical in
private theorem short_abs (x : ℤ) : |x| = max x (-x) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos (by omega : x ≤ 0)]; omega

open scoped Classical in
theorem short_same_lower {R : V → V → Prop} {A B : Finset V} (hd : Disjoint A B)
    (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (i j : V) (he : R i j) (hp : outerType R A B i ↔ outerType R A B j) :
    (if outerType R A B i then β else α) +
      |(if outerType R A B i then t + α else t + β) - outerSize R A B i - outerSize R A B j-
        (outerSmall R A B i + outerSmall R A B j)|
        ≤ outerPair R (A ∪ B) t (α + β) i j +
          (outerSmall R A B i + outerSmall R A B j) := by
  have hA := shifted_diff_side R A i j
  have hB := shifted_diff_side R B i j
  have hAi := outerMiss_nonneg R A i
  have hAj := outerMiss_nonneg R A j
  have hBi := outerMiss_nonneg R B i
  have hBj := outerMiss_nonneg R B j
  rw [outerPair, ite_eq_left he, outerDiff, sum_union hd]
  unfold outerDiff at hA hB
  simp only [outerType, outerSize, outerSmall, short_abs] at hp ⊢
  simp only [abs_le] at hA hB
  by_cases h : outerMiss R B i ≤ outerMiss R A i <;> simp only [h, ↓reduceIte] <;> omega


open scoped Classical in
private theorem cross_detail {R : V → V → Prop} {A B : Finset V} (hd : Disjoint A B)
    (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (i j : V) (he : R i j) (hi : outerType R A B i) (hj : ¬outerType R A B j) :
    let x := outerSize R A B i
    let y := outerSize R A B j
    let U := outerSmall R A B i + outerSmall R A B j
    let f := outerPair R (A ∪ B) t (α + β) i j
    U ≤ 2 * (t + α) ∧ U ≤ 2 * (t + β) ∧
    t + (α + β) - x - y - 2 * U + 2 * max 0 (U - (t + α - x)) + 2 * max 0 (U - (t + β - y))
      ≤ f := by
  dsimp only
  have hA := (shifted_diff_side R A i j).2
  have hB := (shifted_diff_side R B i j).2
  have ha1 := outerMiss_le R A i
  have ha2 := outerMiss_le R A j
  have hb1 := outerMiss_le R B i
  have hb2 := outerMiss_le R B j
  unfold outerDiff at hA hB
  rw [outerPair, ite_eq_left he, outerDiff, sum_union hd]
  unfold outerType at hi hj
  simp only [outerSize, outerSmall, short_abs]
  omega

open scoped Classical in
theorem short_cross_bound {R : V → V → Prop} {A B : Finset V} (hd : Disjoint A B)
    (t α β q : ℤ) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : 0 < q)
    (hshape : shiftedShape t α β q)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (i j : V) (he : R i j) (hp : ¬(outerType R A B i ↔ outerType R A B j)) :
    let D := 2 * t + (α + β)
    let x := outerSize R A B i
    let y := outerSize R A B j
    let U := outerSmall R A B i + outerSmall R A B j
    let f := outerPair R (A ∪ B) t (α + β) i j
    (-x - U) ≤ f ∧ -y - U ≤ f ∧
      (-(q * (min (2 * x) D * min (2 * y) D))) ≤ 2 * D * (q * f + 2 * t * U) := by
  intro D x y U f
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hU : 0 ≤ U := add_nonneg
    (le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _))
    (le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _))
  have hsum := (shifted_opposite_lower hd t α β ha hb i j hp).1
  by_cases h : outerType R A B i
  · have h' : ¬outerType R A B j := fun h' => hp (iff_of_true h h')
    obtain ⟨hu, hv, hf⟩ := cross_detail hd t α β ha hb i j he h h'
    refine ⟨?_, ?_, shifted_cross_tight t α β x y q U f ht hα hβ hq hU hshape
      hx hy hsum hu hv hf⟩ <;> dsimp only [x, y, U, f] <;> omega
  · have h' : outerType R A B j := by tauto
    have hA := (shifted_diff_side R A i j).2
    have hB := (shifted_diff_side R B i j).2
    have ha1 := outerMiss_le R A i
    have ha2 := outerMiss_le R A j
    have hb1 := outerMiss_le R B i
    have hb2 := outerMiss_le R B j
    have hh : U ≤ 2 * (t + α) ∧ U ≤ 2 * (t + β) ∧
        t + (α + β) - y - x - 2 * U + 2 * max 0 (U - (t + α - y)) + 2 * max 0 (U - (t + β - x))
          ≤ f := by
      unfold outerDiff at hA hB
      unfold f
      rw [outerPair, ite_eq_left he, outerDiff, sum_union hd]
      unfold outerType at h h'
      simp only [x, y, U, outerSize, outerSmall, short_abs]
      omega
    obtain ⟨hu, hv, hf⟩ := hh
    rw [mul_comm (min (2 * x) D)]
    refine ⟨by omega, by omega, shifted_cross_tight t α β y x q U f ht hα hβ hq hU hshape
      hy hx (by unfold x y; omega) hu hv hf⟩


open scoped Classical in
theorem short_same {R : V → V → Prop} {A B C : Finset V}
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
    W i * W j ≤ 2 * D * (F i j + (u i + u j)) + 2 * min (W i) (W j) * outerOpp C P i := by
  intro P x u c S W F D
  have hx (z : V) : 0 ≤ x z := abs_nonneg _
  have hw (z : V) : 0 ≤ W z := by
    by_cases h : S z
    · simpa only [W, outerLamb, ite_eq_left h] using
        outerWeight_nonneg t (α + β) (x z) ht.le (by omega) (hx z)
    · simp [W, outerLamb, h]
  have hu : 0 ≤ u i + u j := add_nonneg
    (le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _))
    (le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _))
  have ho : 0 ≤ outerOpp C P i := sum_nonneg fun _ _ => bit_nonneg _
  have hh := short_same_lower hd t α β ha hb i j he hp
  have hF : 0 ≤ F i j + (u i + u j) := by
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
    exact shifted_same_tight t α β (x i) (x j) (u i + u j) (F i j)
      (outerOpp C P i) ht.le hα hβ (hx i) (hx j) hu ho hi.le hj.le hh
  · have hj' : ¬outerType R A B j := fun a => h (hp.mpr a)
    simp only [ite_eq_right h, ite_eq_right hj'] at hi hj hh
    have h' := shifted_same_tight t β α (x i) (x j) (u i + u j) (F i j)
      (outerOpp C P i) ht.le hβ hα (hx i) (hx j) hu ho hi.le hj.le hh
    rw [add_comm β α] at h'
    exact h'


open scoped Classical in
private theorem short_quad_pos (t r x y f : ℤ) (ht : 0 < t) (hr : 1 ≤ r)
    (hx : x < t + r) (hy : y < t + r) (hs : x + y ≤ 2 * t + r) (hf : t + r - x - y ≤ f) :
    let D := 2 * t + r
    (-(min (2 * x) D * min (2 * y) D)) < 2 * D * f := by
  intro D
  have hD : 0 < D := by unfold D; omega
  by_cases h : 2 * x ≤ D
  · rw [min_eq_left h]
    by_cases h' : 2 * y ≤ D
    · rw [min_eq_left h']
      have hp := mul_pos hD (show 0 < r by omega)
      have h0 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
      have h1 := mul_le_mul_of_nonneg_left hf hD.le
      unfold D at *
      linarith only [hp, h0, h1]
    rw [min_eq_right (by omega : D ≤ 2 * y)]
    linarith only [mul_pos hD (show 0 < x + f by omega)]
  rw [min_eq_right (by omega : D ≤ 2 * x)]
  by_cases h' : 2 * y ≤ D
  · rw [min_eq_left h']
    linarith only [mul_pos hD (show 0 < y + f by omega)]
  unfold D at h h'
  omega

open scoped Classical in
private theorem short_free (t q x y f U : ℤ)
    (hq : 0 < q) (h2 : q ≤ 2 * t) (hy : 0 ≤ y) (hU : 0 ≤ U)
    (hf : -x - U ≤ f) :
    0 ≤ q * (f + x + y) + 2 * t * U ∧
    (q * (f + x + y) + 2 * t * U = 0 → (q < 2 * t → U = 0) ∧ (U = 0 → f + x ≤ 0)) := by
  have h1 := mul_nonneg hq.le (show 0 ≤ f + x + y + U by omega)
  have h3 := mul_nonneg (show 0 ≤ 2 * t - q by omega) hU
  refine ⟨by linarith only [h1, h3], fun h => ⟨fun h2' => ?_, fun h0 => ?_⟩⟩
  · by_contra! hh
    linarith only [h1, h, mul_pos (show 0 < 2 * t - q by omega) (show 0 < U by omega)]
  · rw [h0, mul_zero, add_zero] at h
    exact (show f + x ≤ f + x + y by omega).trans
      (le_of_mul_le_mul_left (by rw [h, mul_zero]) hq)

open scoped Classical in
theorem short_cross {R : V → V → Prop} {A B C : Finset V}
    (t α β q : ℤ) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : 0 < q)
    (hshape : shiftedShape t α β q) (hd : Disjoint A B)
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
    let lhs := -(q * (W i * W j))
    let rhs := 2 * D * (q * (F i j + p i j + p j i) + 2 * t * (u i + u j))
    lhs ≤ rhs ∧
      (lhs = rhs → 1 ≤ α + β → 1 ≤ c i → 1 ≤ c j → 0 < u i + u j ∧ (q < 2 * t → S j)) := by
  intro P x u c S W F D p lhs rhs
  have h2 : q ≤ 2 * t := by rcases hshape with h|h|h|h <;> omega
  have hx (v : V) : 0 ≤ x v := abs_nonneg _
  have hu (v : V) : 0 ≤ u v := le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _)
  have hU := add_nonneg (hu i) (hu j)
  have hD : 0 < 2 * D := by unfold D; omega
  have hX (v : V) (hv : 1 ≤ c v) : x v < t + (α + β) := by
    unfold c at hv
    rw [shifted_delta_formula R A B t α β ha hb] at hv
    unfold x
    split at hv <;> omega
  have hF (h : u i + u j = 0) : t + (α + β) - x i - x j ≤ F i j := by
    have hh := (shifted_opposite_lower hd t α β ha hb i j hp).2.2
    unfold F
    rw [outerPair, ite_eq_left he]
    change outerDiff R (A ∪ B) i j ≤ x i + x j + 2 * (u i + u j) at hh
    omega
  obtain ⟨h1, h3, h4⟩ := short_cross_bound hd t α β q ht hα hβ hq hshape ha hb i j he hp
  have hp' : ¬(P j ↔ P i) := fun h => hp h.symm
  change ¬(P i ↔ P j) at hp
  have hp0 (v w : V) : 0 ≤ p v w := by
    unfold p outerExtra
    split
    · exact le_rfl
    · exact mul_nonneg (bit_nonneg _) (hx v)
  unfold lhs rhs
  by_cases hj : S j
  · by_cases hi : S i
    · simp only [W, p, outerExtra, outerLamb, ite_eq_left hi, ite_eq_left hj, add_zero]
      refine ⟨h4, fun h hr hci hcj => ⟨?_, fun _ => hj⟩⟩
      by_contra! hN
      have h0 : u i + u j = 0 := by omega
      rw [h0, mul_zero, add_zero] at h
      have hh := short_quad_pos t (α + β) (x i) (x j) (F i j) ht hr (hX i hci) (hX j hcj)
        (shifted_opposite_lower hd t α β ha hb i j hp).1 (hF h0)
      dsimp only at hh
      unfold D outerWeight at h
      linarith only [h, mul_lt_mul_of_pos_left hh hq]
    rw [show W i = 0 by simp [W, outerLamb, hi], zero_mul, mul_zero, neg_zero,
      show p i j = x i by simp [p, outerExtra, hi, hp, Fdf.bit]]
    have hm := short_free t q (x i) (p j i) (F i j) (u i + u j) hq h2 (hp0 j i) hU h1
    refine ⟨mul_nonneg hD.le hm.1, fun h _ _ hcj => ⟨?_, fun _ => hj⟩⟩
    by_contra! hN
    have h0 : u i + u j = 0 := by omega
    have hf := (hm.2 ((mul_eq_zero.mp h.symm).resolve_left hD.ne')).2 h0
    have hh := hX j hcj
    have hh' := hF h0
    omega
  rw [show W j = 0 by simp [W, outerLamb, hj], mul_zero, mul_zero, neg_zero,
    show p j i = x j by simp [p, outerExtra, hj, hp', Fdf.bit],
    show F i j + p i j + x j = F i j + x j + p i j by ring]
  have hm := short_free t q (x j) (p i j) (F i j) (u i + u j) hq h2 (hp0 i j) hU h3
  refine ⟨mul_nonneg hD.le hm.1, fun h _ hci _ => ?_⟩
  have h' := hm.2 ((mul_eq_zero.mp h.symm).resolve_left hD.ne')
  have hpos : 0 < u i + u j := by
    by_contra! hN
    have h0 : u i + u j = 0 := by omega
    have hf := h'.2 h0
    have hh := hX i hci
    have hh' := hF h0
    omega
  exact ⟨hpos, fun hq' => False.elim (hpos.ne' (h'.1 hq'))⟩

end FonDerFlaassV2
