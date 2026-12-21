/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedRepair
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreBestCaps
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordExpand
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreOuterBridge

/-! # Shifted Best -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
theorem shifted_pieces {G : V → V → Prop} (S : Finset V) (t s : ℤ)
    (hs : (S.card : ℤ) = 3 * t + 2 * s) (h : hasCore G S t) :
    ∃ (A B C : Finset V) (R α β : ℤ), S = A ∪ B ∪ C ∧ Disjoint A B ∧
      Disjoint (A ∪ B) C ∧ R = α + β ∧ 0 < α ∧ 0 < β ∧
      (A.card : ℤ) = t + α ∧ (B.card : ℤ) = t + β ∧ (C.card : ℤ) = t + 2 * s - R ∧
      0 < score G A B t ∧ bestCore G (A ∪ B ∪ C) A B t := by
  obtain ⟨A, B, ha, hb, hd, hna, hnb, hp, hbest⟩ := coord_opt G S t h
  let C := S \ (A ∪ B)
  let α := (A.card : ℤ) - t
  let β := (B.card : ℤ) - t
  have hc : Disjoint (A ∪ B) C := sdiff_disjoint.symm
  have hu : A ∪ B ∪ C = S := union_sdiff_of_subset (union_subset ha hb)
  have size := card_union_of_disjoint hc
  rw [hu, card_union_of_disjoint hd] at size
  exact ⟨A, B, C, α + β, α, β, hu.symm, hd, hc, rfl, by omega, by omega,
    by omega, by omega, by omega, hp, by rw [hu]; exact hbest⟩

open scoped Classical in
theorem shiftedBest_setup {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (t R α β : ℤ) (hR : R = α + β) (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hp : 0 < score G A B t) (hbest : bestCore G (A ∪ B ∪ C) A B t)
    (DA DB : ℤ) (hDA : DA = β + (α * β - err G A B) / (R - 1))
    (hDB : DB = α + (α * β - err G A B) / (R - 1)) :
    (0 < DA ∧ DA ≤ R ∧ err G A B ≤ DA * (R - DA)) ∧
      (0 < DB ∧ DB ≤ R ∧ err G A B ≤ DB * (R - DB)) ∧
      (∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ DA) ∧
      (∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ DB) ∧
      (∀ U : Finset V, U ⊆ C →
        0 ≤ (∑ z ∈ U, 2 * outerDelta (adj G) A B t z) +
          ∑ z ∈ U, ∑ w ∈ U, outerBias (adj G) (outerType (adj G) A B) z w) := by
  obtain ⟨hAb, hBb, hAd, hBd⟩ :=
    coreBestCaps ho hAB t R α β hR hα hβ ha hb hp hbest DA DB hDA hDB
  refine ⟨hAb, hBb, hAd, hBd, ?_⟩
  intro U hu
  simpa only [outerDelta, outerBias] using
    coord_extend G A B C t (outerType (adj G) A B) ho hAB hUC
      (by omega) (by omega) hp hbest U hu

open scoped Classical in
private theorem shifted_cap_one (α β e : ℤ) (hα : 0 < α) (hβ : 0 < β)
    (he : 0 < e) : β + (α * β - e) / (α + β - 1) ≤ α + β - 1 := by
  have hr : 0 < α + β - 1 := by omega
  have hd := Int.ediv_mul_le (α * β - e) (ne_of_gt hr)
  have hp : α * β - e < α * (α + β - 1) := by
    nlinarith only [he, mul_nonneg hα.le (show 0 ≤ α - 1 by omega)]
  have hlt : (α * β - e) / (α + β - 1) < α := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h hr.le
    omega
  omega

open scoped Classical in
private theorem shifted_cap_two (α β e k : ℤ) (hα : 0 < α) (_hβ : 0 < β)
    (hR : 3 ≤ α + β) (hep : e < α * β) (hk : 2 * k ≤ e) (hkv : α + β - 3 < k) :
    β + (α * β - e) / (α + β - 1) ≤ α + β - 3 := by
  have he : 2 * (α + β) - 4 ≤ e := by omega
  have hα3 : 3 ≤ α := by
    by_contra! h
    have hcases : α = 1 ∨ α = 2 := by omega
    rcases hcases with rfl | rfl <;> nlinarith
  have hr : 0 < α + β - 1 := by omega
  have hd := Int.ediv_mul_le (α * β - e) (ne_of_gt hr)
  have hp : α * β - e < (α - 2) * (α + β - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ α - 3 by omega) (show 0 ≤ α + 2 by omega)]
  have hlt : (α * β - e) / (α + β - 1) < α - 2 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h hr.le
    omega
  omega

open scoped Classical in
theorem shifted_cap_alternative (α β e k s : ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hs : s = 1 ∨ s = 2) (hR : 2 * s - 1 ≤ α + β) (hep : e < α * β) (hk : 2 * k ≤ e) :
    k ≤ α + β - 2 * s + 1 ∨
      (β + (α * β - e) / (α + β - 1) ≤ α + β - 2 * s + 1 ∧
       α + (α * β - e) / (α + β - 1) ≤ α + β - 2 * s + 1) := by
  by_cases hkv : k ≤ α + β - 2 * s + 1
  · exact Or.inl hkv
  right
  rcases hs with rfl | rfl
  · have he : 0 < e := by omega
    have hA := shifted_cap_one α β e hα hβ he
    have hB := shifted_cap_one β α e hβ hα he
    constructor
    · omega
    · simp only [mul_comm β α, add_comm β α] at hB
      omega
  · have hA := shifted_cap_two α β e k hα hβ (by omega) hep hk (by omega)
    have hB := shifted_cap_two β α e k hβ hα (by omega)
      (by nlinarith) hk (by omega)
    constructor
    · omega
    · simp only [mul_comm β α, add_comm β α] at hB
      omega

open scoped Classical in
theorem shiftedBest_cap {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hAB : Disjoint A B)
    (t s R α β k : ℤ) (hs : s = 1 ∨ s = 2) (hR : R = α + β) (hRmin : 2 * s - 1 ≤ R)
    (hα : 0 < α) (hβ : 0 < β) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hp : 0 < score G A B t) (hbest : bestCore G (A ∪ B ∪ C) A B t)
    (hk : k ≤ min (arcs G A) (arcs G B)) :
    k ≤ R - 2 * s + 1 ∨ ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ R - 2 * s + 1 := by
  have hep : err G A B < α * β := by
    unfold score at hp
    rw [ha, hb] at hp
    nlinarith only [hp]
  have hk2 : 2 * k ≤ err G A B := by
    have hka := hk.trans (min_le_left _ _)
    have hkb := hk.trans (min_le_right _ _)
    have hm := miss_nonneg G A B
    unfold err
    omega
  obtain h | ⟨hA, hB⟩ := shifted_cap_alternative α β (err G A B) k s hα hβ hs
    (by omega) hep hk2
  · exact Or.inl (by omega)
  right
  obtain ⟨_, _, hAd, hBd⟩ := coreBestCaps ho hAB t R α β hR hα hβ ha hb hp hbest
    (β + (α * β - err G A B) / (R - 1)) (α + (α * β - err G A B) / (R - 1)) rfl rfl
  intro u hu
  rcases mem_union.mp hu with hu | hu
  · exact (hAd u hu).trans (by simpa only [hR] using hA)
  · exact (hBd u hu).trans (by simpa only [hR] using hB)

end FonDerFlaassV2
