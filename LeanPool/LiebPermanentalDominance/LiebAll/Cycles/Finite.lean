/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.BandProof
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellSelection
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cells171
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cells203
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cells219
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Check171
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Check203
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Check219

/-! # The order 144–219 numerical comparison for height at least twelve -/

public section

namespace LiebAll.Cycles.Bands

open Lieb

private theorem choose_cell {P : Cell → Prop} {q : Prop} [Decidable q] {c d : Cell}
    (hc : P c) (hd : P d) : P (if q then c else d) := by
  split <;> assumption

private def Good (c : Cell) := c.check (targets c.hi) = true

theorem cellFor_check (n h : ℕ) : (cellFor n h).check (targets (cellFor n h).hi) = true := by
  change Good (cellFor n h)
  unfold cellFor
  repeat' apply choose_cell
  · exact cell144h12_check
  · exact cell145h12_check
  · exact cell146h12_check
  · exact cell147h12_check
  · exact cell151h12_check
  · exact cell155h12_check
  · exact cell163h12_check
  · exact cell171h12_check
  · exact cell171h13_check
  · exact cell179h12_check
  · exact cell179h13_check
  · exact cell187h12_check
  · exact cell187h13_check
  · exact cell195h12_check
  · exact cell195h13_check
  · exact cell203h12_check
  · exact cell203h13_check
  · exact cell203h14_check
  · exact cell211h12_check
  · exact cell211h13_check
  · exact cell211h14_check
  · exact cell219h12_check
  · exact cell219h13_check
  · exact cell219h14_check

theorem accepts_selected (n j : ℕ) (hj : j < (select n).top / 2) :
    accepts (select n) (targets n) j = true := by
  unfold select targets at *
  split_ifs at hj ⊢
  · exact accepts171 j hj
  · exact accepts203 j hj
  · exact accepts219 j hj

/-- The checked cycle comparison for the remaining small orders. The
hypotheses give the shape bounds in the selected cell, the short masses
and the first ten coefficients. No additional numerical premise is
needed for the supports above twenty. -/
theorem immanant_le {n h : ℕ} (hn : n ≤ 219) (hh : 12 ≤ h) (hsq : h * h ≤ n)
    (p : Nat.Partition n) {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hsigned : SignedHypothesis A H x (15 / 4) (matchCap n))
    (hA : ∀ y ∈ (YoungDiagram.ofPartition p).cells,
      ((y.2 : ℝ) - y.1) ^ 2 ≤ (cellFor n h).A / (Cell.scale : ℝ) * n)
    (hU : Tableau.contentSq p ≤ (cellFor n h).U / (Cell.scale : ℝ) * (n : ℝ) ^ 2)
    (hG : (cellFor n h).G / (Cell.scale : ℝ) * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (hZ : (n.factorial : ℝ) / (sytCount (YoungDiagram.ofPartition p) : ℝ) ^ 2 ≤
      Real.exp ((cellFor n h).Z / (Cell.scale : ℝ) * n))
    (hE : ∀ j ≤ 20, Tableau.mass p j ≤ Tableau.ratio ((cellFor n h).initial j))
    (hs : ∀ k, 1 ≤ k → k ≤ 10 → units * shortCoeff p (matchCap n k) k ≤
      (targets n).head k) :
    (normImmanant p A).re ≤ Real.exp (H + envelope (select n).top x) := by
  obtain ⟨hlo,hhi,_,ht⟩ := cellFor_mem hn hh hsq
  have hchk := cellFor_check n h
  rw [← ht] at hchk
  have h2 : 2 ≤ n := (by decide : 2 ≤ 12*12).trans ((Nat.mul_le_mul hh hh).trans hsq)
  exact immanant_le_band (select_check n) hchk (accepts_selected n) p h2 hlo hhi
    (le_top hn) hdiag hH hx hsigned hA hU hG hZ hE hs

end LiebAll.Cycles.Bands
