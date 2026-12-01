/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerBoundary
public import Mathlib.Order.Interval.Finset.Nat

/-! # Room for two periods after cropping a marked interval -/

@[expose] public section

namespace ART

/-- Reflection may remove two copies of the original power and place the
selected phase up to two periods after its origin. The same small marker
count still leaves two full original periods on each side of the cut. -/
theorem periodic_marker_cut_has_two_periods_of_room_after_two_crops
    (N M originalStart phaseStart period marker low cut : ℕ)
    (hN : 15 ≤ N) (hM : N - 2 ≤ M)
    (hStart : originalStart ≤ phaseStart) (hPhase : phaseStart ≤ originalStart + 2 * period)
    (hMarker : 0 < marker) (hMarkerLength : marker ≤ period)
    (hLow : low < originalStart + 2 * period)
    (hFew : ((Finset.range M).filter (fun k =>
      low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)).card ≤ 4)
    (hMany : 3 ≤ ((Finset.range M).filter (fun k =>
      low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)).card) :
    originalStart + 2 * period < cut ∧ cut < originalStart + (N - 2) * period := by
  classical
  constructor
  · by_contra hNot
    have hSubset : ((Finset.range M).filter (fun k =>
        low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)) ⊆
        Finset.range 2 := by
      intro k hk
      have hEnd := (Finset.mem_filter.mp hk).2.2
      apply Finset.mem_range.mpr
      by_contra hLarge
      have hMul := Nat.mul_le_mul_right period (show 2 ≤ k by omega)
      omega
    have hCard := Finset.card_le_card hSubset
    rw [Finset.card_range] at hCard
    omega
  · by_contra hNot
    have hTailMul : (N - 2) * period = (N - 5) * period + 3 * period := by
      rw [← Nat.add_mul, show N - 5 + 3 = N - 2 by omega]
    have hSubset : Finset.Ico 3 (N - 4) ⊆ ((Finset.range M).filter (fun k =>
        low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)) := by
      intro k hk
      have hkRange := Finset.mem_Ico.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · have hMul := Nat.mul_le_mul_right period (show 2 ≤ k by omega)
        omega
      · have hMul := Nat.mul_le_mul_right period (show k ≤ N - 5 by omega)
        omega
    have hCard := Finset.card_le_card hSubset
    rw [Nat.card_Ico] at hCard
    omega

end ART
