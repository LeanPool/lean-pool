/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Leading
import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Shape

/-!
# The law of a scaled star

The spectral weights are tableau counts of the immediate predecessors divided
by the tableau count of the shape. On a shape containing its height square,
every possible final content is nonnegative.
-/

public section

namespace Lieb.Tableau

open Equiv Finset Polynomial YoungDiagram

variable {n : ℕ}

/-- Weight of an immediate predecessor under uniform tableau deletion. -/
@[expose] noncomputable def parentWeight (p : Nat.Partition (n + 1)) (q : Nat.Partition n) : ℝ :=
  (sytCount (ofPartition q) : ℝ) / sytCount (ofPartition p)

theorem parentWeight_pos (p : Nat.Partition (n + 1)) (q : Nat.Partition n) :
    0 < parentWeight p q := div_pos (Nat.cast_pos.2 (sytCount_pos _)) (Nat.cast_pos.2
      (sytCount_pos _))

theorem sum_parentWeight (p : Nat.Partition (n + 1)) :
    ∑ q ∈ parents p, parentWeight p q = 1 := by
  have h := spechtChar_embedPerm_eq_sum_cover p 1
  simp only [embedPerm_one, spechtChar_one_eq_sytCount] at h
  have hv : ∑ q ∈ parents p, (sytCount (ofPartition q) : ℝ) = sytCount (ofPartition p) := by
    exact_mod_cast h.symm
  rw [show (∑ q ∈ parents p, parentWeight p q) = _ by unfold parentWeight; rw [← sum_div], hv,
    div_self (Nat.cast_ne_zero.2 (sytCount_pos _).ne')]

/-- The content of the last box multiplied by `z`. -/
@[expose] noncomputable def lastContent (p : Nat.Partition (n + 1)) (z : ℝ)
    (q : Nat.Partition n) : ℝ := z * ((contentSum p : ℝ) - contentSum q)

theorem lastContent_box (p : Nat.Partition (n + 1)) (z : ℝ) {q : Nat.Partition n}
    (hq : q ∈ parents p) :
    ∃ r, IsRemovableRow (ofPartition p) r ∧
      lastContent p z q = z * ((((ofPartition p).rowLen r - 1 : ℕ) : ℝ) - r) := by
  classical
  obtain ⟨r, hr, he⟩ := exists_removeCorner_eq (mem_filter.mp hq).2
  let x := (r, (ofPartition p).rowLen r - 1)
  have hx : x ∈ (ofPartition p).cells := by
    apply (mem_cells _).mpr
    apply mem_iff_lt_rowLen.mpr
    have : (ofPartition p).rowLen (r+1) < (ofPartition p).rowLen r := hr
    omega
  have hcell : (ofPartition q).cells = (ofPartition p).cells.erase x := by
    rw [← he, cells_removeCorner hr]
  have hct := contentSum_sub_contentSum_of_cells_eq_insert q p
    (show x ∉ (ofPartition q).cells by rw [hcell]; exact notMem_erase _ _)
    (by rw [hcell, insert_erase hx])
  refine ⟨r, hr, ?_⟩
  rw [lastContent, ← Int.cast_sub, hct]
  push_cast
  rfl

theorem lastContent_bounds (p : Nat.Partition (n + 1)) {z : ℝ} (hz : 0 ≤ z)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i)
    {q : Nat.Partition n} (hq : q ∈ parents p) :
    0 ≤ lastContent p z q ∧
      lastContent p z q ≤ z * (((ofPartition p).rowLen 0 - 1 : ℕ) : ℝ) := by
  obtain ⟨r, hr, he⟩ := lastContent_box p z hq
  rw [he]
  constructor
  · refine mul_nonneg hz ?_
    exact_mod_cast AllOrders.corner_content_nonneg _ hrow hr
  · apply mul_le_mul_of_nonneg_left _ hz
    exact (sub_le_self _ (Nat.cast_nonneg r)).trans
      (Nat.cast_le.2 (Nat.sub_le_sub_right ((ofPartition p).rowLen_anti _ _ (Nat.zero_le r)) _))

/-- Expectation of a function of the scaled final content. -/
@[expose] noncomputable def starMean (p : Nat.Partition (n + 1)) (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ q ∈ parents p, parentWeight p q * f (lastContent p z q)

theorem markedTrace_eq_starMean (p : Nat.Partition (n + 1)) (z : ℝ) (i : Fin (n + 1))
    (Q : ℂ[X]) (f : ℝ → ℝ) (hf : ∀ t : ℝ, Q.eval (t : ℂ) = (f t : ℂ)) :
    markedTrace p z i Q 1 = (starMean p z f : ℂ) := by
  have h := markedTrace_last p z Q 1
  rw [embedPerm_one] at h
  rw [markedTrace_fixed p z Q 1 (j := Fin.last n) rfl rfl, h, starMean, Complex.ofReal_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_mul, ← hf, parentWeight, lastContent, spechtChar_one_eq_sytCount,
    spechtChar_one_eq_sytCount]
  push_cast
  ring

theorem starMean_id (p : Nat.Partition (n + 1)) (z : ℝ) :
    (n + 1 : ℝ) * starMean p z id = z * (2 * contentSum p) := by
  have h := markedTrace_X p z (Fin.last n)
  rw [markedTrace_eq_starMean p z _ X id (by simp)] at h
  exact_mod_cast h

theorem starMean_sq (p : Nat.Partition (n + 1)) (z : ℝ) :
    (n + 1 : ℝ) * starMean p z (fun x => x ^ 2) = z ^ 2 * starSqValue p := by
  have h := markedTrace_X_sq p z (Fin.last n)
  rw [markedTrace_eq_starMean p z _ (X ^ 2) (fun x => x ^ 2) (by simp)] at h
  exact_mod_cast h

end Lieb.Tableau
