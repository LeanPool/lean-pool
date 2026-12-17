/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.MediumProof
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.MidSelection
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify271
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify323
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify400
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify440
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify528

/-! # The numerical comparison from 220 through 528 -/

public section

namespace LiebAll.Cycles.Bands

open Lieb

/-- The verified coefficient, support and front comparisons for a selected medium cell. -/
@[expose] def Mid.Checked (z : Mid) : Prop :=
  mediumCheck z.band z.target = true ∧ z.cell.check z.target = true ∧
    ∀ j < 70, frontCheck z.band z.target j = true

private theorem choose_mid {q : Prop} [Decidable q] {c d : Mid}
    (hc : c.Checked) (hd : d.Checked) : (if q then c else d).Checked := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact hc
  · rw [ite_eq_right hq]; exact hd

theorem midFor_checked (n h : ℕ) : (midFor n h).Checked := by
  unfold midFor
  apply choose_mid
  · exact ⟨check271, cell229b7_check, front271⟩
  apply choose_mid
  · exact ⟨check271, cell242b7_check, front271⟩
  apply choose_mid
  · exact ⟨check271, cell255b6_check, front271⟩
  apply choose_mid
  · exact ⟨check271, cell271b7_check, front271⟩
  apply choose_mid
  · apply choose_mid
    · exact ⟨check323, cell288b4_check, front323⟩
    · exact ⟨check323, cell288b6_check, front323⟩
  apply choose_mid
  · apply choose_mid
    · exact ⟨check323, cell323b4_check, front323⟩
    · exact ⟨check323, cell323b7_check, front323⟩
  apply choose_mid
  · exact ⟨check400, cell360b7_check, front400⟩
  apply choose_mid
  · exact ⟨check400, cell400b7_check, front400⟩
  apply choose_mid
  · apply choose_mid
    · exact ⟨check440, cell440b4_check, front440⟩
    · exact ⟨check440, cell440b7_check, front440⟩
  apply choose_mid
  · apply choose_mid
    · exact ⟨check528, cell484b5_check, front528⟩
    · exact ⟨check528, cell484b7_check, front528⟩
  apply choose_mid
  · exact ⟨check528, cell528b5_check, front528⟩
  · exact ⟨check528, cell528b7_check, front528⟩

theorem immanant_le_mid {n h : ℕ} (hn : 220 ≤ n) (hu : n ≤ 528) (hsq : h * h ≤ n)
    (p : Nat.Partition n) {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hsigned : SignedHypothesis A H x (15 / 4) (matchCap n))
    (hA : ∀ y ∈ (YoungDiagram.ofPartition p).cells,
      ((y.2 : ℝ) - y.1) ^ 2 ≤ (midFor n h).cell.A / (Cell.scale : ℝ) * n)
    (hU : Tableau.contentSq p ≤ (midFor n h).cell.U / (Cell.scale : ℝ) * (n : ℝ) ^ 2)
    (hG : (midFor n h).cell.G / (Cell.scale : ℝ) * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (hZ : (n.factorial : ℝ) / (sytCount (YoungDiagram.ofPartition p) : ℝ) ^ 2 ≤
      Real.exp ((midFor n h).cell.Z / (Cell.scale : ℝ) * n))
    (hE : ∀ j ≤ 20, Tableau.mass p j ≤ Tableau.ratio ((midFor n h).cell.initial j))
    (hs : ∀ k, 1 ≤ k → k ≤ 10 → units * shortCoeff p (matchCap n k) k ≤
      (midFor n h).target.head k) :
    (normImmanant p A).re ≤ Real.exp (H + envelope (midFor n h).band.top x) := by
  obtain ⟨hlo,hhi,ht⟩ := midFor_mem hn hu hsq
  obtain ⟨hd,hc,hf⟩ := midFor_checked n h
  exact immanant_le_medium hd hc hf p hn hlo hhi ht hdiag hH hx hsigned hA hU hG hZ hE hs

end LiebAll.Cycles.Bands
