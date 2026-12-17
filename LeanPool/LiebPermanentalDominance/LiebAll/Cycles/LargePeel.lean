/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeBounds
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeChecks
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify575
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify675
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify728
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960

/-! # Comparison for a peeled shape in orders 529–960 -/

public section

namespace LiebAll.Cycles.Shape

open Lieb Tableau Bands Real YoungDiagram

private theorem choose_band {q : Prop} [Decidable q] {c d : Mid}
    (hc : c.Checked) (hd : d.Checked) : (if q then c else d).Checked := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact hc
  · rw [ite_eq_right hq]; exact hd

theorem largeFor_checked (n : ℕ) : (largeFor n).Checked := by
  unfold largeFor
  apply choose_band
  · exact ⟨check575, cell575_check, front575⟩
  apply choose_band
  · exact ⟨check675, cell675_check, front675⟩
  apply choose_band
  · exact ⟨check728, cell728_check, front728⟩
  apply choose_band
  · exact ⟨check850, cell850_check, front850⟩
  · exact ⟨check960, cell960_check, front960⟩

theorem immanant_le_large {n h : ℕ} (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hl : 529 ≤ n) (hu : n ≤ 960) (hh : 12 ≤ h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ Rank.upperWidth n h)
    (hshort : (largeDatum n).Spec p → Short p (largeFor n).cell (largeFor n).target)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hsigned : SignedHypothesis A H x (15 / 4) (matchCap n)) :
    ∃ m : ℕ, n ≤ m ∧ (normImmanant p A).re ≤ exp (H + envelope m x) := by
  have hs := (area_bounds p he hrow hwide).1
  exact immanant_le_large_of_checks p he hl hu hh hrow hwide hshort hdiag hH hx hsigned
    (largeTest_eq_true hl hu hh hs) (largeFor_checked n)

end LiebAll.Cycles.Shape
