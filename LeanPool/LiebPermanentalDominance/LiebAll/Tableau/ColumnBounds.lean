/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ColumnData

/-! # Column sums after splitting off the full rectangle -/

public section

namespace Lieb.Tableau
namespace Columns

open Finset Durfee

variable {β γ : YoungDiagram} {r q i : ℕ}

theorem row_mono (h : γ ≤ β) (j : ℕ) : γ.rowLen j ≤ β.rowLen j := by
  by_contra! hk
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp
    (h (YoungDiagram.mem_iff_lt_rowLen.mpr hk)))

theorem col_mono (h : γ ≤ β) (j : ℕ) : γ.colLen j ≤ β.colLen j := by
  by_contra! hk
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp
    (h (YoungDiagram.mem_iff_lt_colLen.mpr hk)))

theorem area (γ : YoungDiagram) : ∑ j ∈ range (γ.rowLen 0), γ.colLen j = γ.card := by
  have he := YoungAux.card_eq_sum_rowLen γ.transpose
    (show γ.transpose.colLen 0 ≤ γ.rowLen 0 by rw [YoungDiagram.colLen_transpose])
  simpa only [YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose] using he.symm

theorem prefix_le (h : i ≤ γ.rowLen 0) : ∑ s ∈ range i, γ.colLen s ≤ γ.card :=
  (sum_le_sum_of_subset (range_mono h)).trans_eq (area γ)

theorem rectangle (hr : 1 ≤ r) (htail : r + 1 ≤ β.rowLen (r - 1)) :
    r*(r+1) ≤ ∑ j ∈ range (r+1), β.colLen j := by
  have he : r*(r+1) = ∑ _j ∈ range (r+1), r := by simp [Nat.mul_comm]
  rw [he]
  refine sum_le_sum fun j hj => ?_
  have h : r-1 < β.colLen j := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr ((mem_range.mp hj).trans_le htail))
  omega

theorem excess (hr : 1 ≤ r) (htail : r + 1 ≤ β.rowLen (r - 1)) (hle : γ ≤ β)
    (hi : i ≤ γ.rowLen 0) :
    r*(r+1) ≤ β.card ∧ i ≤ r+1+(β.card-r*(r+1)) ∧
      ∑ s ∈ Ico (r+1) i, γ.colLen s ≤ β.card-r*(r+1) := by
  have ht := rectangle hr htail
  have hu := ht.trans (prefix_le (htail.trans (β.rowLen_anti _ _ (Nat.zero_le _))))
  refine ⟨hu, ?_⟩
  have hs : ∑ s ∈ Ico (r+1) i, γ.colLen s ≤ β.card-r*(r+1) := by
    rcases le_total (r+1) i with h | h
    · have hp := prefix_le (hi.trans (row_mono hle 0))
      rw [← sum_range_add_sum_Ico _ h] at hp
      have hb : ∑ s ∈ Ico (r+1) i, γ.colLen s ≤ ∑ s ∈ Ico (r+1) i, β.colLen s :=
        sum_le_sum fun s _ => col_mono hle s
      omega
    · simp [Ico_eq_empty_of_le h]
  refine ⟨?_,hs⟩
  have hsum : ∑ _s ∈ Ico (r+1) i, 1 ≤ ∑ s ∈ Ico (r+1) i, γ.colLen s := by
    refine sum_le_sum fun s hs => ?_
    exact YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr ((mem_Ico.mp hs).2.trans_le hi))
  simp only [sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum
  omega

end Columns

end Lieb.Tableau
