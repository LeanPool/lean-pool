/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Region
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.PairPrice

/-!
# A cover of the full strips at width sixteen

Each leaf fixes some contents T and confines all others to the interval [lo, hi].
It supplies a cost test and two independent estimates of the Schmidt gains.
-/
public section
namespace LiebAll.Rank
open Finset

/-- The condition that every extension of the common part has a region certificate for the
width-sixteen pair comparison. -/
@[expose] def Covers (lo hi : ℕ) (T : Finset ℕ) : Prop :=
  ∀ S : Finset ℕ, T ⊆ S → S \ T ⊆ Icc lo hi →
  ∃ (l h : ℕ) (U : Finset ℕ) (c a b d e : ℚ),
    let K := regionCap 16 10 3 a b U (Icc l h)
    let M := regionCap 16 10 5 d e U (Icc l h)
    U ⊆ S ∧ S \ U ⊆ Icc l h ∧
    pairFull l h U c = true ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧
      0 < K ∧ 0 < M ∧ 4/(27*c^2) ≤ (Nat.choose 16 3 : ℚ)/K/615 +
        (Nat.choose 16 5 : ℚ)/M/125000

theorem Covers.left {lo hi : ℕ} {T : Finset ℕ}
    (h₁ : Covers (lo + 1) hi T) (h₂ : Covers (lo + 1) hi (insert lo T)) : Covers lo hi T := by
  intro S ht hs
  by_cases he : lo ∈ S \ T
  · apply h₂ S (insert_subset (mem_sdiff.mp he).1 ht)
    intro x hx
    simp only [mem_sdiff, mem_insert, not_or] at hx
    have := mem_Icc.mp (hs (mem_sdiff.mpr ⟨hx.1,hx.2.2⟩))
    exact mem_Icc.mpr (by omega)
  apply h₁ S ht
  intro x hx
  have := mem_Icc.mp (hs hx)
  have : x ≠ lo := fun e => he (e ▸ hx)
  exact mem_Icc.mpr (by omega)

theorem Covers.right {lo hi : ℕ} {T : Finset ℕ}
    (h₁ : Covers lo (hi - 1) T) (h₂ : Covers lo (hi - 1) (insert hi T)) : Covers lo hi T := by
  intro S ht hs
  by_cases he : hi ∈ S \ T
  · apply h₂ S (insert_subset (mem_sdiff.mp he).1 ht)
    intro x hx
    simp only [mem_sdiff, mem_insert, not_or] at hx
    have := mem_Icc.mp (hs (mem_sdiff.mpr ⟨hx.1,hx.2.2⟩))
    exact mem_Icc.mpr (by omega)
  apply h₁ S ht
  intro x hx
  have := mem_Icc.mp (hs hx)
  have : x ≠ hi := fun e => he (e ▸ hx)
  exact mem_Icc.mpr (by omega)

theorem Covers.leaf {lo hi : ℕ} {T : Finset ℕ} (c a b d e : ℚ)
    (hf : pairFull lo hi T c = true)
    (hc : let K := regionCap 16 10 3 a b T (Icc lo hi)
          let M := regionCap 16 10 5 d e T (Icc lo hi)
          0 < c ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧ 0 < K ∧ 0 < M ∧
            4 / (27 * c ^ 2) ≤ (Nat.choose 16 3 : ℚ) / K / 615 +
              (Nat.choose 16 5 : ℚ) / M / 125000) :
    Covers lo hi T :=
  fun _ ht hi' => ⟨lo, hi, T, c, a, b, d, e, ht, hi', hf, hc⟩

private theorem class_12_29 : Covers 12 29 ∅ :=
  Covers.leaf (940/1000) (25025/100000) (154829/100000) (23105/100000) (174899/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_12_28_30 : Covers 12 28 {30} :=
  Covers.leaf (942/1000) (25025/100000) (154829/100000) (23105/100000) (174899/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_13_28_30_29 : Covers 13 28 {29, 30} :=
  Covers.leaf (951/1000) (25959/100000) (138630/100000) (24074/100000) (168916/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_13_27_30_29_12 : Covers 13 27 {12, 29, 30} :=
  Covers.leaf (943/1000) (25025/100000) (154829/100000) (23105/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_14_27_30_29_12_28 : Covers 14 27 {28, 12, 29, 30} :=
  Covers.leaf (951/1000) (25025/100000) (138630/100000) (24074/100000) (168916/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_15_26_30_29_12_28_13 : Covers 15 26 {13, 28, 12, 29, 30} :=
  Covers.leaf (950/1000) (46210/100000) (138630/100000) (23105/100000) (168916/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_15_25_30_29_12_28_13_14 : Covers 15 25 {14, 13, 28, 12, 29, 30} :=
  Covers.leaf (944/1000) (23105/100000) (154829/100000) (22118/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_15_25_30_29_12_28_13_14_26 : Covers 15 25 {26, 14, 13, 28, 12, 29, 30} :=
  Covers.leaf (945/1000) (56305/100000) (168916/100000) (23105/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_15_26_30_29_12_28_13_14 : Covers 15 26 {14, 13, 28, 12, 29, 30} :=
  Covers.right class_15_25_30_29_12_28_13_14 class_15_25_30_29_12_28_13_14_26

private theorem class_14_26_30_29_12_28_13 : Covers 14 26 {13, 28, 12, 29, 30} :=
  Covers.left class_15_26_30_29_12_28_13 class_15_26_30_29_12_28_13_14

private theorem class_14_26_30_29_12_28_13_27 : Covers 14 26 {27, 13, 28, 12, 29, 30} :=
  Covers.leaf (946/1000) (42229/100000) (168916/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_14_27_30_29_12_28_13 : Covers 14 27 {13, 28, 12, 29, 30} :=
  Covers.right class_14_26_30_29_12_28_13 class_14_26_30_29_12_28_13_27

private theorem class_13_27_30_29_12_28 : Covers 13 27 {28, 12, 29, 30} :=
  Covers.left class_14_27_30_29_12_28 class_14_27_30_29_12_28_13

private theorem class_13_28_30_29_12 : Covers 13 28 {12, 29, 30} :=
  Covers.right class_13_27_30_29_12 class_13_27_30_29_12_28

private theorem class_12_28_30_29 : Covers 12 28 {29, 30} :=
  Covers.left class_13_28_30_29 class_13_28_30_29_12

private theorem class_12_29_30 : Covers 12 29 {30} :=
  Covers.right class_12_28_30 class_12_28_30_29

private theorem class_12_30 : Covers 12 30 ∅ :=
  Covers.right class_12_29 class_12_29_30

private theorem class_12_29_11 : Covers 12 29 {11} :=
  Covers.leaf (930/1000) (25025/100000) (168916/100000) (23105/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_12_28_11_30 : Covers 12 28 {30, 11} :=
  Covers.leaf (932/1000) (25025/100000) (168916/100000) (23105/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_13_28_11_30_29 : Covers 13 28 {29, 30, 11} :=
  Covers.leaf (942/1000) (25959/100000) (154829/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_13_27_11_30_29_12 : Covers 13 27 {12, 29, 30, 11} :=
  Covers.leaf (934/1000) (25025/100000) (168916/100000) (23105/100000) (185714/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_14_27_11_30_29_12_28 : Covers 14 27 {28, 12, 29, 30, 11} :=
  Covers.leaf (943/1000) (25025/100000) (154829/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_14_26_11_30_29_12_28_13 : Covers 14 26 {13, 28, 12, 29, 30, 11} :=
  Covers.leaf (936/1000) (24074/100000) (168916/100000) (23105/100000) (190563/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_14_26_11_30_29_12_28_13_27 : Covers 14 26 {27, 13, 28, 12, 29, 30, 11} :=
  Covers.leaf (938/1000) (60281/100000) (180842/100000) (24074/100000) (190563/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_14_27_11_30_29_12_28_13 : Covers 14 27 {13, 28, 12, 29, 30, 11} :=
  Covers.right class_14_26_11_30_29_12_28_13 class_14_26_11_30_29_12_28_13_27

private theorem class_13_27_11_30_29_12_28 : Covers 13 27 {28, 12, 29, 30, 11} :=
  Covers.left class_14_27_11_30_29_12_28 class_14_27_11_30_29_12_28_13

private theorem class_13_28_11_30_29_12 : Covers 13 28 {12, 29, 30, 11} :=
  Covers.right class_13_27_11_30_29_12 class_13_27_11_30_29_12_28

private theorem class_12_28_11_30_29 : Covers 12 28 {29, 30, 11} :=
  Covers.left class_13_28_11_30_29 class_13_28_11_30_29_12

private theorem class_12_29_11_30 : Covers 12 29 {30, 11} :=
  Covers.right class_12_28_11_30 class_12_28_11_30_29

private theorem class_12_30_11 : Covers 12 30 {11} :=
  Covers.right class_12_29_11 class_12_29_11_30

private theorem class_11_30 : Covers 11 30 ∅ :=
  Covers.left class_12_30 class_12_30_11

private theorem class_11_30_10 : Covers 11 30 {10} :=
  Covers.leaf (917/1000) (25959/100000) (168916/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_10_30 : Covers 10 30 ∅ :=
  Covers.left class_11_30 class_11_30_10

private theorem class_10_30_9 : Covers 10 30 {9} :=
  Covers.leaf (902/1000) (25959/100000) (168916/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_9_30 : Covers 9 30 ∅ :=
  Covers.left class_10_30 class_10_30_9

private theorem class_9_30_8 : Covers 9 30 {8} :=
  Covers.leaf (884/1000) (25959/100000) (168916/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_8_30 : Covers 8 30 ∅ :=
  Covers.left class_9_30 class_9_30_8

private theorem class_8_30_7 : Covers 8 30 {7} :=
  Covers.leaf (863/1000) (25959/100000) (168916/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

private theorem class_7_30 : Covers 7 30 ∅ :=
  Covers.left class_8_30 class_8_30_7

private theorem class_7_30_6 : Covers 7 30 {6} :=
  Covers.leaf (838/1000) (25959/100000) (168916/100000) (24074/100000) (180842/100000)
    (by decide +kernel) (by decide +kernel)

theorem all_classes : Covers 6 30 ∅ :=
  Covers.left class_7_30 class_7_30_6

end LiebAll.Rank
