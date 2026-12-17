/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ColumnBounds
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ColumnSort

/-! # Constraints on the effective heights of a horizontal removal -/

public section

namespace Lieb.Tableau

open Columns Durfee Finset

variable {β γ : YoungDiagram} {r q : ℕ} {S : Finset (ℕ × ℕ)}

theorem columns (hβ : β.colLen 0 = r) (htail : r + 1 ≤ β.rowLen (r - 1)) (hle : γ ≤ β)
    (hrow : β.rowLen 0 ≤ q) (hr : 1 ≤ r) (hrq : r < q) (hS : IsLegalRemoval γ S) :
    ∃ e d, ColumnData β γ S r q e d := by
  obtain ⟨e,hbij,hinc⟩ := Columns.sorted hS
  have hi := card_le_rowLen_of_isLegalRemoval hS
  have hw := (row_mono hle 0).trans hrow
  have hc := (col_mono hle 0).trans_eq hβ
  let J (s : ℕ) := (e s).2
  let d (s : ℕ) := q-S.card+s+γ.colLen (J s)-J s
  have hbot (s) (hs : s < S.card) : (e s).1+1 = γ.colLen (J s) ∧ J s < γ.rowLen 0 :=
    last hS (hbij.mapsTo (mem_range.mpr hs))
  have hb (s) (hs : s < S.card) : s ≤ J s ∧ J s ≤ q-S.card+s :=
    bounds hinc (fun i h => ((hbot i h).2).trans_le hw) hs
  have hupper (s) (hs : s < S.card) : d s ≤ q-S.card+γ.colLen s := by
    have h₁ := (hb s hs).1
    have h₂ := γ.colLen_anti _ _ h₁
    unfold d
    omega
  have hsum : ∑ s ∈ range S.card, d s ≤ S.card*(q-S.card)+γ.card := by
    have h := sum_le_sum (s := range S.card) fun s hs => hupper s (mem_range.mp hs)
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h
    exact h.trans (Nat.add_le_add_left (prefix_le hi) _)
  obtain ⟨hrect,hcount,hsum'⟩ := excess hr htail hle hi
  have hrem := (isHorizStripOver_removeDiag hS).1
  refine ⟨e,d,hbij,hinc,hi.trans hw,?_,?_,?_,?_,hsum,?_,hrect,hcount,?_,
    (col_mono hrem 0).trans_lt (hc.trans_lt hrq),(row_mono hrem 0).trans hw⟩
  · intro i hi j hj hij
    have ha : J i + j ≤ J j + i := gap hinc hj hij
    have hanti := γ.colLen_anti _ _ (show J i ≤ J j from hinc.monotoneOn hi hj hij)
    unfold d
    omega
  · intro i hi
    have h₁ := (hbot i hi).1
    have h₂ := (hb i hi).2
    have he : (d i : ℤ) = (↑(q-S.card+i+1 : ℕ) : ℤ) - boxContent (e i) := by
      unfold d boxContent
      change _ = _ - ((J i : ℤ) - ((e i).1 : ℤ))
      omega
    exact_mod_cast he
  · intro i hi
    have h₁ := (hbot i hi).1
    have h₂ := (hb i hi).2
    unfold d
    omega
  · intro i hi
    exact (hupper i hi).trans (Nat.add_le_add_left ((γ.colLen_anti _ i (Nat.zero_le _)).trans hc) _)
  · rw [Nat.mul_add, Nat.mul_one]
    have := removeDiag_card hS
    omega
  · intro p hp
    have h := sum_le_sum (s := Ico p S.card) fun s hs => hupper s (mem_Ico.mp hs).2
    rw [sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul] at h
    have hsub : Ico p S.card ⊆ Ico (r+1) S.card :=
      fun s hs => mem_Ico.mpr ⟨hp.trans (mem_Ico.mp hs).1,(mem_Ico.mp hs).2⟩
    exact h.trans (Nat.add_le_add_left ((sum_le_sum_of_subset hsub).trans hsum') _)

end Lieb.Tableau
