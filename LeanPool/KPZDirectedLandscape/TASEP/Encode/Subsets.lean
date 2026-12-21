/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Points2
public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers
import Mathlib.Probability.ConditionalProbability

/-! The column blocks determine the sizes of the selected rows. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The particle and rectangle-point indices of an encoded minor. -/
abbrev RectangleMinorIndex {N : ℕ} {L U : ℤ} (S : Finset (RectanglePoint N L U)) :=
  Fin N ⊕ ↥S

open Classical in
/-- The selected principal submatrix, with the forced sites retained. -/
noncomputable def rectangleMinorMatrix {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (S : Finset (RectanglePoint N L U)) : Matrix (RectangleMinorIndex S) (RectangleMinorIndex S) ℝ
      :=
  (rectangleL g).submatrix (Sum.map id Subtype.val) (Sum.map id Subtype.val)

open Classical in
theorem rectangleMinorMatrix_det {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (S : Finset (RectanglePoint N L U)) :
    (rectangleMinorMatrix g S).det = forcedMinor (rectangleL g) S := by
  congr 1

open Classical in
/-- Each row connects only to a single column block. -/
def rectangleRowBlock {N : ℕ} {L U : ℤ} {S : Finset (RectanglePoint N L U)} :
    RectangleMinorIndex S → Fin (N + 1)
  | .inl n => n.castSucc
  | .inr p => p.val.1.succ

open Classical in
/-- The forced columns form the terminal block, after all optional columns. -/
def rectangleColBlock {N : ℕ} {L U : ℤ} {S : Finset (RectanglePoint N L U)} :
    RectangleMinorIndex S → Fin (N + 1)
  | .inl _ => Fin.last N
  | .inr p => p.val.1.castSucc

open Classical in
theorem rectangleMinorMatrix_zero_of_block_ne {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    {S : Finset (RectanglePoint N L U)} (i j : RectangleMinorIndex S)
    (h : rectangleRowBlock i ≠ rectangleColBlock j) : rectangleMinorMatrix g S i j = 0 := by
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · have h' : i ≠ j.val.1 := fun e => h (congrArg Fin.castSucc e)
    simp [rectangleMinorMatrix, rectangleL, rectangleB, h']
  · have h' : i.val.1.val + 1 ≠ N := fun e => h (Fin.ext e)
    simp [rectangleMinorMatrix, rectangleL, rectangleC, h']
  · have h' : i.val.1.val + 1 ≠ j.val.1.val := fun e => h (Fin.ext e)
    simp [rectangleMinorMatrix, rectangleL, rectangleW, h']

open Classical in
/-- Forget the fixed level of a selected site. -/
def rectangleRowFiberEquiv {N : ℕ} {L U : ℤ} (S : Finset (RectanglePoint N L U))
    (n : Fin N) : {p : S // p.val.1 = n} ≃ ↥(rectangleRowSites S n) where
  toFun p := ⟨p.val.val.2, mem_rectangleRowSites.mpr (by
    rcases p with ⟨⟨⟨k, z⟩, h⟩, rfl⟩
    exact h)⟩
  invFun z := ⟨⟨(n, z.val), mem_rectangleRowSites.mp z.property⟩, rfl⟩
  left_inv := by rintro ⟨⟨⟨k, z⟩, h⟩, rfl⟩; rfl
  right_inv := fun _ => rfl

open Classical in
private theorem rectangle_col_fiber_card {N : ℕ} {L U : ℤ}
    (S : Finset (RectanglePoint N L U)) (n : Fin N) :
    Fintype.card {i : RectangleMinorIndex S // rectangleColBlock i = n.castSucc} =
      (rectangleRowSites S n).card := by
  classical
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  have : IsEmpty {i : Fin N // rectangleColBlock (Sum.inl i : RectangleMinorIndex S) =
      n.castSucc} := ⟨fun i => by
        have h := congrArg Fin.val i.property
        change N = n.val at h
        omega⟩
  rw [Fintype.card_eq_zero, zero_add]
  let e := (Equiv.subtypeEquivRight (fun p : S =>
    show p.val.1.castSucc = n.castSucc ↔ p.val.1 = n from Fin.castSucc_inj)).trans
      (rectangleRowFiberEquiv S n)
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

open Classical in
private theorem rectangle_row_fiber_card_zero {N : ℕ} {L U : ℤ}
    (S : Finset (RectanglePoint N L U)) (n : Fin N) (hn : n.val = 0) :
    Fintype.card {i : RectangleMinorIndex S // rectangleRowBlock i = n.castSucc} = 1 := by
  classical
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  have : IsEmpty {p : S // rectangleRowBlock (Sum.inr p : RectangleMinorIndex S) =
      n.castSucc} := ⟨fun p => by
        have h := congrArg Fin.val p.property
        change p.val.val.1.val + 1 = n.val at h
        omega⟩
  have hz : Fintype.card {p : S // rectangleRowBlock (Sum.inr p : RectangleMinorIndex S) =
      n.castSucc} = 0 := Fintype.card_eq_zero
  rw [hz, add_zero]
  let e := Equiv.subtypeEquivRight (fun i : Fin N =>
    show i.castSucc = n.castSucc ↔ i = n from Fin.castSucc_inj)
  exact (Fintype.card_congr e).trans (Fintype.card_subtype_eq n)

open Classical in
private theorem rectangle_row_fiber_card_succ {N : ℕ} {L U : ℤ}
    (S : Finset (RectanglePoint N L U)) (n k : Fin N) (hk : k.val + 1 = n.val) :
    Fintype.card {i : RectangleMinorIndex S // rectangleRowBlock i = n.castSucc} =
      1 + (rectangleRowSites S k).card := by
  classical
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  congr 1
  · let e := Equiv.subtypeEquivRight (fun i : Fin N =>
      show i.castSucc = n.castSucc ↔ i = n from Fin.castSucc_inj)
    exact (Fintype.card_congr e).trans (Fintype.card_subtype_eq n)
  · let e := (Equiv.subtypeEquivRight (fun p : S =>
        show p.val.1.succ = n.castSucc ↔ p.val.1 = k from
          ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_succ,
            Fin.val_castSucc] at this; omega),
           fun h => Fin.ext (by rw [h]; exact hk)⟩)).trans (rectangleRowFiberEquiv S k)
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)

open Classical in
/-- A permutation respecting the support blocks forces the triangular layer counts. -/
theorem rectangle_balanced_of_block_matching {N : ℕ} {L U : ℤ}
    {S : Finset (RectanglePoint N L U)} (σ : Equiv.Perm (RectangleMinorIndex S))
    (hσ : ∀ j, rectangleRowBlock (σ j) = rectangleColBlock j) : rectangleBalanced S := by
  classical
  have hc (n : Fin N) :
      Fintype.card {i : RectangleMinorIndex S // rectangleRowBlock i = n.castSucc} =
        (rectangleRowSites S n).card := by
    let e : {j // rectangleColBlock j = n.castSucc} ≃
        {i // rectangleRowBlock i = n.castSucc} :=
      σ.subtypeEquiv (fun j => by rw [hσ])
    rw [← Fintype.card_congr e, rectangle_col_fiber_card]
  have hb (m : ℕ) : ∀ hm : m < N, (rectangleRowSites S ⟨m, hm⟩).card = m + 1 := by
    induction m with
    | zero =>
      intro hm
      rw [← hc, rectangle_row_fiber_card_zero _ _ rfl]
    | succ k ih =>
      intro hm
      rw [← hc, rectangle_row_fiber_card_succ S ⟨k + 1, hm⟩ ⟨k, by omega⟩ rfl, ih]
      omega
  exact fun n => hb n.val n.isLt

open Classical in
/-- Every unbalanced optional subset has zero forced minor. -/
theorem rectangle_forcedMinor_zero_of_unbalanced {N : ℕ} {L U : ℤ}
    (g : ℤ → Fin N → ℝ) (S : Finset (RectanglePoint N L U)) (h : ¬rectangleBalanced S) :
    forcedMinor (rectangleL g) S = 0 := by
  classical
  rw [← rectangleMinorMatrix_det, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hn : ¬∀ j, rectangleRowBlock (σ j) = rectangleColBlock j :=
    fun hσ => h (rectangle_balanced_of_block_matching σ hσ)
  obtain ⟨j, hj⟩ := not_forall.mp hn
  have hz : (∏ i, rectangleMinorMatrix g S (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (rectangleMinorMatrix_zero_of_block_ne g (σ j) j hj)
  rw [hz, smul_zero]

end KPZDirectedLandscape.TASEP
