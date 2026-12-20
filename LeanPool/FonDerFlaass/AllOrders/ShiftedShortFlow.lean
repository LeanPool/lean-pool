/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedPay
public import LeanPool.FonDerFlaass.AllOrders.ShiftedShortPair

/-!
# Exterior flow for small cores and equality conditions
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
    (D t q : ℤ) (i j : V) : ℤ :=
  D * (2 * t * u i * bit (R i j) + q * outerExtra P S x i j)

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
private theorem scaled_fee_spec {R : V → V → Prop} (hr : symm0 R)
    (P : V → Prop) (W : V → ℤ) (D q : ℤ) (hq : 0 < q) (i j : V)
    (hi : 0 ≤ W i ∧ W i ≤ D) (hj : 0 ≤ W j ∧ W j ≤ D) :
    0 ≤ q * sameFee R P W i j ∧ q * sameFee R P W i j ≤ q * D ∧
    q * sameFee R P W i j = q * sameFee R P W j i ∧
    (q * sameFee R P W i j ≠ 0 → (P i ↔ P j) ∧ R i j) := by
  obtain ⟨h1, h2, h3, h4⟩ := fee_spec hr P W D i j hi hj
  exact ⟨mul_nonneg hq.le h1, mul_le_mul_of_nonneg_left h2 hq.le,
    congrArg (q*·) h3, fun h => h4 (fun e => h (by rw [e, mul_zero]))⟩

open scoped Classical in
private theorem fee_row {R : V → V → Prop} (hr : symm0 R) (C : Finset V)
    (P : V → Prop) (W : V → ℤ) (D q x : ℤ) (i : V) (hi : i ∈ C)
    (hd : 0 < D) (hq : 0 < q) (hx : 0 ≤ x) (hw : W i ≤ 2 * x)
    (hcap : W i ≠ 0 → 2 * ((C.card : ℤ) - 1 - outerOpp C P i) ≤ D) :
    ∑ j ∈ C, q * sameFee R P W i j ≤ q * D * x := by
  rw [←mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq.le
  by_cases h : W i = 0
  · apply le_trans _ (mul_nonneg hd.le hx)
    apply sum_nonpos
    intro j _
    unfold sameFee
    split <;> omega
  calc
    _ ≤ ∑ j ∈ C, 2 * x * ((1 : ℤ) - (if i = j then 1 else 0) - bit (¬(P i ↔ P j))) := by
      refine sum_le_sum fun j _ => ?_
      by_cases he : i = j
      · subst j
        simp [sameFee, Fdf.bit, hr.1]
      by_cases hp : P i ↔ P j
      · simp only [sameFee, Fdf.bit, hp, true_and, not_true_eq_false, he, ↓reduceIte, sub_zero,
        mul_one]
        split <;> omega
      · simp [sameFee, Fdf.bit, hp, he]
    _ = 2 * x * ((C.card : ℤ) - 1 - outerOpp C P i) := by
      rw [←mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
        sum_ite_eq, ite_eq_left hi]
      rfl
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (hcap h) hx]

open scoped Classical in
theorem short_degree {R : V → V → Prop} (hr : symm0 R) (C : Finset V)
    (i : V) (hi : i ∈ C) :
    deg R C i ≤ (C.card : ℤ) - 1 ∧
      (deg R C i = (C.card : ℤ) - 1 → ∀j ∈ C, i ≠ j → R i j) := by
  let f := fun j => (1 : ℤ) - (if i = j then 1 else 0) - bit (R i j)
  have hf (j : V) (_ : j ∈ C) : 0 ≤ f j := by
    by_cases h : i = j
    · subst j
      simp [f, Fdf.bit, hr.1]
    · have := bit_le_one (R i j)
      unfold f
      rw [ite_eq_right h]
      omega
  have hs : ∑j ∈ C, f j = (C.card : ℤ) - 1 - deg R C i := by
    simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq, ite_eq_left hi,
      deg]
  constructor
  · have h := sum_nonneg hf
    omega
  · intro h j hj hne
    by_contra hn
    have h1 := single_le_sum hf hj
    rw [hs, show f j = 1 by simp [f, hne, Fdf.bit, hn]] at h1
    omega

open scoped Classical in
private theorem budget_row (R : V → V → Prop) (C : Finset V) (P : V → Prop)
    (u x c : V → ℤ) (t r q : ℤ) (i : V)
    (hd : 0 < 2 * t + r) (ht : 0 < t) (hq : 0 < q)
    (hu : 0 ≤ u i) (hx : 0 ≤ x i) (hc : 0 ≤ c i)
    (hdeg : deg R C i ≤ q) :
    let D := 2 * t + r
    let S := outerChosen C P c
    let W := outerLamb t r S x
    let lhs := q * D * (W i * (2 * c i)) + 4 * (∑ j ∈ C, pairBudget R P S u x D t q i j)
    let rhs := 4 * (q * D) * (x i * c i + 2 * t * u i)
    lhs ≤ rhs ∧ (lhs = rhs → (0 < u i → deg R C i = q) ∧
      (outerOpp C P i < c i → x i = 0)) := by
  intro D S W lhs rhs
  have he : W i * c i + 2 * (∑ j ∈ C, outerExtra P S x i j) ≤ 2 * x i * c i := by
    by_cases h : S i
    · simp only [W, outerLamb, outerExtra, h, ↓reduceIte, sum_const_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (outerWeight_le_size _ _ _) hc
    · have hle : outerOpp C P i ≤ c i := le_of_not_gt h
      simp only [W, outerLamb, outerExtra, h, ↓reduceIte, zero_mul, zero_add, ← sum_mul]
      change 2 * (outerOpp C P i * x i) ≤ 2 * x i * c i
      linarith only [mul_le_mul_of_nonneg_right hle hx]
  have hbudget : (∑ j ∈ C, pairBudget R P S u x D t q i j) =
      D * (2 * t * u i * deg R C i + q*∑ j ∈ C, outerExtra P S x i j) := by
    simp only [pairBudget, sum_add_distrib, ←mul_sum, deg]
  have hn : 0 < D := hd
  have h1 := mul_le_mul_of_nonneg_left he (mul_pos hq hn).le
  have h2 := mul_le_mul_of_nonneg_left hdeg (mul_nonneg (mul_pos hn ht).le hu)
  unfold lhs rhs
  rw [hbudget]
  refine ⟨by linarith only [h1, h2], fun h => ⟨?_, ?_⟩⟩
  · intro hu'
    by_contra! hne
    linarith only [h1, h, mul_lt_mul_of_pos_left (lt_of_le_of_ne hdeg hne)
      (mul_pos (mul_pos hn ht) hu')]
  · intro hlt
    by_contra! hne
    have hl : ¬ S i := not_lt.mpr hlt.le
    have he' : W i * c i + 2 * (∑ j ∈ C, outerExtra P S x i j) < 2 * x i * c i := by
      simp only [W, outerLamb, outerExtra, hl, ↓reduceIte, zero_mul, zero_add, ← sum_mul]
      change 2 * (outerOpp C P i * x i) < 2 * x i * c i
      linarith only [mul_lt_mul_of_pos_right hlt (show 0 < x i by omega)]
    linarith only [h, h2, mul_lt_mul_of_pos_left he' (mul_pos hq hn)]

open scoped Classical in
/-- The equality condition for the shifted discharging bound on one exterior pair. -/
def ShortEdgeTight (R : V → V → Prop) (A B C : Finset V)
    (t α β q : ℤ) (i j : V) : Prop :=
  let P := outerType R A B
  let x := outerSize R A B
  let u := outerSmall R A B
  let c := outerDelta R A B t
  let S := outerChosen C P c
  let W := outerLamb t (α + β) S x
  let F := outerPair R (A ∪ B) t (α + β)
  ((P i ↔ P j) → (q < 2 * t → u i + u j = 0) ∧ (W i = 0 → F i j + (u i + u j) ≤ 0)) ∧
    (¬(P i ↔ P j) → 0 < u i + u j ∧ (q < 2 * t → S j))

open scoped Classical in
private theorem short_pair {R : V → V → Prop} (hr : symm0 R)
    (A B C : Finset V) (t α β q : ℤ)
    (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hq : 0 < q) (hshape : shiftedShape t α β q) (i j : V) :
    let D := 2 * t + (α + β)
    let P := outerType R A B
    let c := outerDelta R A B t
    let x := outerSize R A B
    let u := outerSmall R A B
    let S := outerChosen C P c
    let W := outerLamb t (α + β) S x
    let K := fun a b => q * sameFee R P W a b
    let F := outerPair R (A ∪ B) t (α + β)
    let B' := pairBudget R P S u x D t q
    let L := q * D
    let lhs := L * (W i * W j * outerBias R P i j)
    let rhs := 2 * D * (L * F i j + B' i j + B' j i + K i j * outerOpp C P i -
          L * (bit (outerCrossFree R P i j) * (x i + x j)))
    lhs ≤ rhs ∧ (lhs = rhs → R i j → 1 ≤ α + β → 1 ≤ c i → 1 ≤ c j →
      ShortEdgeTight R A B C t α β q i j) := by
  intro D P c x u S W K F B' L lhs rhs
  let p := outerExtra P S x
  have hD : 0 < D := by unfold D; omega
  have hx (a : V) : 0 ≤ x a := abs_nonneg _
  have hu (a : V) : 0 ≤ u a := le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _)
  have hU := add_nonneg (hu i) (hu j)
  have hq2 : q ≤ 2 * t := by rcases hshape with h|h|h|h <;> omega
  have hsym : R j i ↔ R i j := ⟨hr.2 _ _, hr.2 _ _⟩
  unfold lhs rhs L
  by_cases he : R i j
  · by_cases hp : P i ↔ P j
    · have hm : W i * W j ≤ 2 * D * (F i j + (u i + u j)) + 2 * min (W i) (W j) * outerOpp C P i :=
        short_same (C:=C) t α β ht hα hβ hd ha hb i j hp he
      have h1 : B' i j = D * (2 * t * u i) := by
        simp [B', pairBudget, outerExtra, Fdf.bit, hp, he]
      have h2 : B' j i = D * (2 * t * u j) := by
        simp [B', pairBudget, outerExtra, Fdf.bit, hp.symm, hsym.mpr he]
      rw [h1, h2]
      simp only [K, sameFee, hp, he, outerBias, outerCrossFree, Fdf.bit, ↓reduceIte,
        true_and, not_true_eq_false, false_and, mul_one, zero_mul, mul_zero, sub_zero]
      have h3 := mul_le_mul_of_nonneg_left hm (mul_pos hq hD).le
      have h4 := mul_le_mul_of_nonneg_right hq2
        (mul_nonneg (mul_pos hD hD).le hU)
      refine ⟨by linarith only [h3, h4], ?_⟩
      intro hh _ _ _ _
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h => False.elim (h hp)⟩
      · intro hq'
        change u i + u j = 0
        by_contra! hne
        linarith only [hh, h3, mul_lt_mul_of_pos_right hq' (mul_pos (mul_pos hD hD)
          (show 0 < u i + u j by omega))]
      · intro hi
        change W i = 0 at hi
        change F i j + (u i + u j) ≤ 0
        have hw : 0 ≤ W j := by
          by_cases h : S j
          · simpa only [W, outerLamb, ite_eq_left h] using
              outerWeight_nonneg t (α + β) (x j) ht.le (by omega) (hx j)
          · simp [W, outerLamb, h]
        rw [hi, min_eq_left hw] at hh
        by_contra! hpos
        linarith only [hh, h4, mul_pos (mul_pos hq (mul_pos hD hD)) hpos]
    · have hm : -(q * (W i * W j)) ≤ 2 * D * (q * (F i j + p i j + p j i) + 2 * t * (u i + u j)) ∧
          (-(q * (W i * W j)) = 2 * D * (q * (F i j + p i j + p j i) + 2 * t * (u i + u j)) →
          1 ≤ α + β → 1 ≤ c i → 1 ≤ c j → 0 < u i + u j ∧ (q < 2 * t → S j)) :=
        short_cross (C:=C) t α β q ht hα hβ hq hshape hd ha hb i j hp he
      have h1 : B' i j = D * (2 * t * u i + q * p i j) := by
        simp [B', pairBudget, p, Fdf.bit, he]
      have h2 : B' j i = D * (2 * t * u j + q * p j i) := by
        simp [B', pairBudget, p, Fdf.bit, hsym.mpr he]
      rw [h1, h2]
      simp only [K, sameFee, hp, he, outerBias, outerCrossFree, Fdf.bit, ↓reduceIte,
        and_false, not_true_eq_false, false_and, mul_one, zero_mul, mul_zero, sub_zero]
      refine ⟨by linarith only [mul_le_mul_of_nonneg_left hm.1 hD.le], ?_⟩
      intro h _ hR hi hj
      refine ⟨fun h => False.elim (hp h), fun _ => hm.2 ?_ hR hi hj⟩
      apply mul_left_cancel₀ hD.ne'
      linarith only [h]
  · refine ⟨?_, fun _ h => False.elim (he h)⟩
    have hB (a b : V) : 0 ≤ B' a b := by
      apply mul_nonneg hD.le
      apply add_nonneg (mul_nonneg (mul_nonneg (by omega) (hu a)) (bit_nonneg _))
      apply mul_nonneg hq.le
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
    linarith only [mul_le_mul_of_nonneg_left hF (mul_pos hq hD).le, hB i j, hB j i]

open scoped Classical in
theorem shifted_short_flow {R : V → V → Prop} (hr : symm0 R)
    (A B C : Finset V) (t α β q : ℤ)
    (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hq : 0 < q) (hqC : (C.card : ℤ) - 1 ≤ q) (hshape : shiftedShape t α β q)
    (h1 : α + β = 1 → ∀ i ∈ C, 1 ≤ outerDelta R A B t i)
    (hext : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ i ∈ U, 2 * outerDelta R A B t i)+
        ∑ i ∈ U, ∑ j ∈ U, outerBias R (outerType R A B) i j) :
    0 ≤ shiftedExterior6 R A B C t α β ∧
    (shiftedExterior6 R A B C t α β ≤ 0 →
      (∀ i ∈ C, (0 < outerSmall R A B i → deg R C i = q) ∧
        (outerOpp C (outerType R A B) i < outerDelta R A B t i → outerSize R A B i = 0)) ∧
      (∀ i ∈ C, ∀j ∈ C, R i j → 1 ≤ α + β → 1 ≤ outerDelta R A B t i → 1 ≤ outerDelta R A B t j →
        ShortEdgeTight R A B C t α β q i j)) := by
  let D := 2 * t + (α + β)
  let P := outerType R A B
  let c := outerDelta R A B t
  let x := outerSize R A B
  let u := outerSmall R A B
  let S := outerChosen C P c
  let W := outerLamb t (α + β) S x
  let K := fun a b => q * sameFee R P W a b
  let F := outerPair R (A ∪ B) t (α + β)
  let B' := pairBudget R P S u x D t q
  let pt := outerPoint R A B t α β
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
  have hcap (i : V) (hi : i ∈ C) (hw : W i ≠ 0) :
      2 * ((C.card : ℤ) - 1 - outerOpp C P i) ≤ D := by
    have hsel : S i := by
      by_contra hh
      exact hw (by simp [W, outerLamb, hh])
    change c i < outerOpp C P i at hsel
    have hh := hc i hi
    unfold D
    rcases hshape with h|⟨h, _, _⟩|h|h
    · omega
    · have hpos : 1 ≤ c i := h1 h i hi
      omega
    · omega
    · omega
  have hpoint (i : V) (hi : i ∈ C) :=
    budget_row R C P u x c t (α + β) q i hD ht hq (hu i) (hx i) (hc i hi)
      ((short_degree hr C i hi).1.trans hqC)
  have hpair (i j : V) := short_pair hr A B C t α β q ht hα hβ hd ha hb hq hshape i j
  have hbgt (i : V) (hi : i ∈ C) :
      q * D * (W i * (2 * c i)) + 4 * (∑ j ∈ C, B' i j) ≤ 4 * (q * D) * pt i := by
    unfold pt
    rw [shifted_point_formula R A B t α β ha hb]
    exact (hpoint i hi).1
  have hf := shifted_flow_tight hr C P x c W pt K B' F (q * D) D (mul_pos hq hD) hD hw'
    (fun i hi j hj => scaled_fee_spec hr P W D q hq i j (hw' i hi) (hw' j hj))
    (fun i hi => fee_row hr C P W D q (x i) i hi hD hq (hx i) (hw i).2.2 (hcap i hi))
    hbgt (fun i _ j _ => (hpair i j).1) hext
  refine ⟨hf.1, fun h => ?_⟩
  obtain ⟨hpt, hpr⟩ := hf.2 h
  refine ⟨fun i hi => (hpoint i hi).2 ?_, fun i hi j hj => (hpair i j).2 (hpr i hi j hj)⟩
  have h' := hpt i hi
  unfold pt at h'
  rw [shifted_point_formula R A B t α β ha hb] at h'
  exact h'

end FonDerFlaassV2
