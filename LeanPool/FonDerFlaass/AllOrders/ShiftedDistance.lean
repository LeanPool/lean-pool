/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedRepair
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterGuard

/-!
# Distance estimates for the two exterior signs
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2
variable {V : Type}

open scoped Classical in
private theorem shifted_abs (x : ℤ) : |x| = max x (-x) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos (by omega : x ≤ 0)]; omega

open scoped Classical in
theorem shifted_diff_side (R : V → V → Prop) (A : Finset V) (i j : V) :
    |outerMiss R A i - outerMiss R A j| ≤ outerDiff R A i j ∧
    outerDiff R A i j ≤ outerMiss R A i + outerMiss R A j ∧
    outerDiff R A i j ≤ 2 * (A.card : ℤ) - outerMiss R A i - outerMiss R A j := by
  let X := outerMissingSet R A i
  let Y := outerMissingSet R A j
  rw [outerDiff_eq, ←outerMissingSet_card R A i, ←outerMissingSet_card R A j]
  refine ⟨?_, outerDist_limited A X Y (outerMissingSet_sub _ _ _) (outerMissingSet_sub _ _ _)⟩
  have h1 : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
  have h2 : (X ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
  change |(X.card : ℤ) - Y.card| ≤ outerDist X Y
  rw [outerDist_eq, abs_le]
  omega

open scoped Classical in
theorem shifted_delta_formula (R : V → V → Prop) (A B : Finset V)
    (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) (i : V) :
    outerDelta R A B t i =
      (if outerType R A B i then t + α - β else t + β - α) - outerSize R A B i := by
  unfold outerDelta outerSize outerType outerMiss
  rw [shifted_abs]
  split <;> omega

open scoped Classical in
theorem shifted_point_formula (R : V → V → Prop) (A B : Finset V)
    (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) (i : V) :
    outerPoint R A B t α β i =
      outerSize R A B i * outerDelta R A B t i + 2 * t * outerSmall R A B i := by
  rw [shifted_delta_formula R A B t α β ha hb]
  unfold outerPoint outerSize outerSmall outerType
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), min_eq_left (le_of_not_ge h)]
    ring

open scoped Classical in
theorem shifted_same_lower {R : V → V → Prop} {A B : Finset V} (hd : Disjoint A B)
    (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (i j : V) (he : R i j) (hp : outerType R A B i ↔ outerType R A B j) :
    (if outerType R A B i then β else α) +
      |(if outerType R A B i then t + α else t + β) - outerSize R A B i - outerSize R A B j|
        ≤ outerPair R (A ∪ B) t (α + β) i j +
          2 * (outerSmall R A B i + outerSmall R A B j) := by
  have hA := shifted_diff_side R A i j
  have hB := shifted_diff_side R B i j
  have hAi := outerMiss_nonneg R A i
  have hAj := outerMiss_nonneg R A j
  have hBi := outerMiss_nonneg R B i
  have hBj := outerMiss_nonneg R B j
  rw [outerPair, ite_eq_left he, outerDiff, sum_union hd]
  unfold outerDiff at hA hB
  simp only [outerType, outerSize, outerSmall, shifted_abs] at hp ⊢
  simp only [abs_le] at hA hB
  by_cases h : outerMiss R B i ≤ outerMiss R A i <;> simp only [h, ↓reduceIte] <;> omega

open scoped Classical in
theorem shifted_opposite_lower {R : V → V → Prop} {A B : Finset V} (hd : Disjoint A B)
    (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (i j : V) (hp : ¬(outerType R A B i ↔ outerType R A B j)) :
    outerSize R A B i + outerSize R A B j ≤ 2 * t + (α + β) ∧
    outerSize R A B i + outerSize R A B j ≤ outerDiff R (A ∪ B) i j ∧
    outerDiff R (A ∪ B) i j ≤ outerSize R A B i + outerSize R A B j +
      2 * (outerSmall R A B i + outerSmall R A B j) := by
  have hA := shifted_diff_side R A i j
  have hB := shifted_diff_side R B i j
  have hAi := outerMiss_nonneg R A i
  have hAj := outerMiss_nonneg R A j
  have hBi := outerMiss_nonneg R B i
  have hBj := outerMiss_nonneg R B j
  have ha1 := outerMiss_le R A i
  have ha2 := outerMiss_le R A j
  have hb1 := outerMiss_le R B i
  have hb2 := outerMiss_le R B j
  unfold outerDiff at hA hB ⊢
  rw [sum_union hd]
  simp only [outerType, outerSize, outerSmall, shifted_abs] at hp ⊢
  simp only [abs_le] at hA hB
  omega

open scoped Classical in
theorem shifted_size_upper (R : V → V → Prop) (A B : Finset V)
    (t α β : ℤ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) (i : V) :
    outerSize R A B i ≤ t + (α + β) := by
  have h1 := outerMiss_nonneg R A i
  have h2 := outerMiss_nonneg R B i
  have h3 := outerMiss_le R A i
  have h4 := outerMiss_le R B i
  unfold outerSize
  rw [abs_le]
  omega

end FonDerFlaassV2
