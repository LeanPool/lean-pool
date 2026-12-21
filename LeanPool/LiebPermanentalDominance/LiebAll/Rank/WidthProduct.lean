/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shift
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ColumnSort
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Product bound from the largest possible distinct column contents -/

public section

namespace LiebAll.Rank

open Finset Lieb Lieb.Durfee Lieb.Tableau.Columns

variable {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}

theorem widthProduct_nonneg (hrq : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) : 0 ≤ ∏ x ∈ S, ((q:ℚ)-1+boxContent x) := by
  refine prod_nonneg fun x hx => ?_
  rw [← shift_cast hrq hc hw hs x hx]
  exact Nat.cast_nonneg _

private theorem product_choose (m i : ℕ) (h : i ≤ m) :
    (∏ j ∈ range i, (↑(m-i+1+j:ℕ) : ℚ)) = i.factorial * (m.choose i : ℚ) := by
  rw [← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel h, Nat.cast_mul]

private theorem product_cross (hrq : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) (t : ℕ) (hi : S.card ≤ 2 * q - 2) :
    (∏ x ∈ S, ((q:ℚ)-1+boxContent x)) * ((2*q+t-1).choose S.card : ℚ) ≤
      (∏ x ∈ S, ((q:ℚ)+t+boxContent x)) * ((2*q-2).choose S.card : ℚ) := by
  obtain ⟨e,he,hinc⟩ := Lieb.Tableau.Columns.sorted hs
  have hp (F : ℕ × ℕ → ℚ) : ∏ x ∈ S, F x = ∏ j ∈ range S.card, F (e j) :=
    (prod_nbij e (fun _ ha => he.mapsTo ha) he.injOn he.surjOn (fun _ _ => rfl)).symm
  have hi' := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  have hj (i) (h : i < S.card) : (e i).2 < q :=
    (Lieb.Tableau.Columns.last hs (he.mapsTo (mem_range.mpr h))).2.trans_le hw
  have hs' : S.card ≤ 2*q+t-1 := by omega
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos S.card) : 0 <
    (S.card.factorial : ℚ))
  rw [hp, hp (fun x => (q:ℚ)+t+boxContent x), mul_left_comm, ← product_choose _ _ hs',
    mul_left_comm (S.card.factorial : ℚ) _ ((2*q-2).choose S.card : ℚ), ← product_choose _ _ hi,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro j hj'
    rw [← shift_cast hrq hc hw hs _ (he.mapsTo hj')]
    positivity
  intro j hj'
  have h := (bounds hinc hj (mem_range.mp hj')).2
  let v := (q:ℚ)-1+boxContent (e j)
  let a : ℚ := ↑(2*q-2-S.card+1+j:ℕ)
  have hv : v ≤ a := by
    unfold v a boxContent
    exact_mod_cast (by omega : (q:ℤ)-1+((e j).2-(e j).1:ℤ) ≤ ↑(2*q-2-S.card+1+j:ℕ))
  have h₁ : ((q:ℚ)+t+boxContent (e j)) = v + (t+1:ℚ) := by unfold v; ring
  have h₂ : (↑(2*q+t-1-S.card+1+j:ℕ):ℚ) = a + (t+1:ℚ) := by
    unfold a
    exact_mod_cast (by omega : 2*q+t-1-S.card+1+j = (2*q-2-S.card+1+j)+(t+1))
  rw [h₁,h₂]
  change v*(a+(t+1:ℚ)) ≤ (v+(t+1:ℚ))*a
  linarith only [mul_le_mul_of_nonneg_right hv (show (0:ℚ) ≤ t+1 by positivity)]

theorem widthProduct_le (hrq : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q)
    (hs : IsLegalRemoval γ S) :
    let i := S.card
    let t := q-i
    (∏ x ∈ S, ((q:ℚ)-1+boxContent x)) * ((2*q-1 : ℕ) : ℚ) / ((2*q-1-i : ℕ) : ℚ) *
      ((2*q+t-1).choose i : ℚ) / ((2*q-1).choose i : ℚ) ≤
        ∏ x ∈ S, ((q:ℚ)+t+boxContent x) := by
  intro i t
  have hi : i ≤ q := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  have hq : 2 ≤ q ∨ i = 0 := by
    by_cases h : 2 ≤ q
    · exact Or.inl h
    have he : γ.rowLen 0 = 0 := (YoungAux.rowLen_eq_zero_iff γ 0).mpr (by omega)
    exact Or.inr (Nat.eq_zero_of_le_zero ((card_le_rowLen_of_isLegalRemoval hs).trans_eq he))
  have h₁ : i < 2*q-1 := by omega
  have h₂ := Nat.choose_mul_succ_eq (2*q-2) i
  rw [show 2*q-2+1 = 2*q-1 by omega] at h₂
  have he : ((2*q-2).choose i : ℚ) * ↑(2*q-1:ℕ) =
      ((2*q-1).choose i : ℚ) * ↑(2*q-1-i:ℕ) := by exact_mod_cast h₂
  have h := product_cross hrq hc hw hs t (show i ≤ 2*q-2 by omega)
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos h₁.le))).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h₁)),
    mul_right_comm _ (↑(2*q-1:ℕ):ℚ), mul_assoc _ ((2*q-1).choose i : ℚ),
    ← he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end LiebAll.Rank
