/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Columns
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LevelsBound

/-! # Effective heights satisfy the hypotheses of the two-group comparison -/

public section

namespace Lieb.Tableau
open Finset LiebAll.Cycles.Width

variable {β γ : YoungDiagram} {S : Finset (ℕ × ℕ)} {r : ℕ}
    {e : ℕ → ℕ × ℕ} {d : ℕ → ℕ} {v : Prices}

theorem ColumnData.heights (h : ColumnData β γ S r v.q e d) (hle : γ ≤ β)
    (hrR : r ≤ v.R) (ha : β.card ≤ v.area) (he : β.card - r * (r + 1) ≤ v.E) :
    Heights v S.card (fun s => (d s : ℚ)) := by
  have ht (s : ℕ) (hs : s < S.card) : d s ≤ v.q-S.card+v.R :=
    (h.upper s hs).trans (Nat.add_le_add_left hrR _)
  refine ⟨fun _ hi _ hj hij => Nat.cast_le.mpr (h.anti hi hj hij),
    fun s hs => by exact_mod_cast h.lower s hs, fun s hs => Nat.cast_le.mpr (ht s hs),
    h.count, ?_, ?_, ?_⟩
  · have := h.count_extra
    omega
  · have hγ : γ.card ≤ β.card := card_le_card (YoungDiagram.cells_subset_iff.mp hle)
    have hR : r*(r+1) ≤ (v.R+1)*v.R := by rw [mul_comm r]; gcongr
    have hint := h.sum
    have htop := sum_le_sum (s := range S.card) fun s hs => ht s (mem_range.mp hs)
    rw [sum_const, card_range, smul_eq_mul, Nat.mul_add] at htop
    rw [← Nat.cast_sum, Nat.cast_le, Prices.maxSum]
    omega
  · have := h.sum_extra (v.R+1) (Nat.succ_le_succ hrR)
    rw [← Nat.cast_sum, Nat.cast_le, Prices.offSquare]
    omega

end Lieb.Tableau
