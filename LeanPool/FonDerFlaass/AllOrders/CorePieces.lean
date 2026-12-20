/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedZero

/-! # Core Pieces -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
theorem positive_core_ordered {G : V → V → Prop} (S : Finset V) (t : ℤ)
    (h : hasCore G S t) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      t < (A.card : ℤ) ∧ (A.card : ℤ) ≤ B.card ∧ 0 < score G A B t ∧ bestCore G S A B t := by
  obtain ⟨A, B, ha, hb, hd, hta, htb, hp, hbest⟩ := coord_opt G S t h
  rcases le_total (A.card : ℤ) B.card with hle | hle
  · exact ⟨A, B, ha, hb, hd, hta, hle, hp, hbest⟩
  · refine ⟨B, A, hb, ha, hd.symm, htb, hle, ?_, ?_⟩
    · rw [score_swap]
      exact hp
    · intro X Y hx hy hxy htx hty
      rw [pot_swap G B A]
      exact hbest X Y hx hy hxy htx hty

open scoped Classical in
theorem shifted_pieces_ordered {G : V → V → Prop} (S : Finset V) (t s : ℤ)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (h : hasCore G S t) :
    ∃ (A B C : Finset V) (α β : ℤ), S = A ∪ B ∪ C ∧ Disjoint A B ∧ Disjoint (A ∪ B) C ∧
      0 < α ∧ α ≤ β ∧ (A.card : ℤ) = t + α ∧ (B.card : ℤ) = t + β ∧
      (C.card : ℤ) = t + 2 * s - (α + β) ∧ 0 < score G A B t ∧ bestCore G (A ∪ B ∪ C) A B t := by
  obtain ⟨A, B, ha, hb, hd, hta, hle, hp, hbest⟩ := positive_core_ordered S t h
  let C := S\(A ∪ B)
  let α := (A.card : ℤ) - t
  let β := (B.card : ℤ) - t
  have hc : Disjoint (A ∪ B) C := sdiff_disjoint.symm
  have hu : A ∪ B ∪ C = S := union_sdiff_of_subset (union_subset ha hb)
  have size := card_union_of_disjoint hc
  rw [hu, card_union_of_disjoint hd] at size
  exact ⟨A, B, C, α, β, hu.symm, hd, hc, by omega, by omega, by omega, by omega,
    by omega, hp, by rw [hu]; exact hbest⟩

open scoped Classical in
theorem zeroCore_max_ordered {G : V → V → Prop} {S : Finset V} (t : ℤ)
    (h : WeakCore G S t) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      t ≤ (A.card : ℤ) ∧ (A.card : ℤ) ≤ B.card ∧ 1 ≤ (A.card : ℤ) + B.card - 2 * t ∧
      score G A B t = 0 ∧
      ∀ X Y : Finset V, X ⊆ S → Y ⊆ S → Disjoint X Y →
        t ≤ (X.card : ℤ) → t ≤ (Y.card : ℤ) → score G X Y t = 0 →
        (X.card : ℤ) + Y.card ≤ (A.card : ℤ) + B.card := by
  obtain ⟨A, B, ha, hb, hd, hta, htb, hR, hz, hmax⟩ := zeroCore_max t h
  rcases le_total (A.card : ℤ) B.card with hle | hle
  · exact ⟨A, B, ha, hb, hd, hta, hle, hR, hz, hmax⟩
  · refine ⟨B, A, hb, ha, hd.symm, htb, hle, by omega, ?_, ?_⟩
    · rw [score_swap]
      exact hz
    · intro X Y hx hy hxy htx hty hzero
      have hh := hmax X Y hx hy hxy htx hty hzero
      omega

open scoped Classical in
theorem zeroCore_pieces {G : V → V → Prop} {S : Finset V} (t s : ℤ)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (h : WeakCore G S t) :
    ∃ (A B C : Finset V) (α β : ℤ), S = A ∪ B ∪ C ∧ Disjoint A B ∧ Disjoint (A ∪ B) C ∧
      0 ≤ α ∧ α ≤ β ∧ 1 ≤ α + β ∧ (A.card : ℤ) = t + α ∧ (B.card : ℤ) = t + β ∧
      (C.card : ℤ) = t + 2 * s - (α + β) ∧ score G A B t = 0 ∧
      ∀ X Y : Finset V, X ⊆ A ∪ B ∪ C → Y ⊆ A ∪ B ∪ C → Disjoint X Y →
        t ≤ (X.card : ℤ) → t ≤ (Y.card : ℤ) → score G X Y t = 0 →
        (X.card : ℤ) + Y.card ≤ (A.card : ℤ) + B.card := by
  obtain ⟨A, B, ha, hb, hd, hta, hle, hR, hz, hmax⟩ := zeroCore_max_ordered t h
  let C := S\(A ∪ B)
  let α := (A.card : ℤ) - t
  let β := (B.card : ℤ) - t
  have hc : Disjoint (A ∪ B) C := sdiff_disjoint.symm
  have hu : A ∪ B ∪ C = S := union_sdiff_of_subset (union_subset ha hb)
  have size := card_union_of_disjoint hc
  rw [hu, card_union_of_disjoint hd] at size
  exact ⟨A, B, C, α, β, hu.symm, hd, hc, by omega, by omega, by omega, by omega, by omega,
    by omega, hz, by rw [hu]; exact hmax⟩

end FonDerFlaassV2
