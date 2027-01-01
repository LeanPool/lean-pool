/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.Selection

/-! # The fixed-scale test for the published periodic sequence -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining LeanDirac Filter Set
open scoped Topology
noncomputable section

/-- The prepared occupied orbit has no second matter component to serve as
the independent wave ruler used by the existing operational readout. -/
theorem occupied_reference_slot_zero {Site : Type} (n : ℕ) (i : Site) :
    (history seed n).psi i 1 = 0 := by
  simp [history, layer, stateOfLayer, polarizedLayer]

/-- The same native carrier supplies a nonzero reference rate at every size.
Its value is determined by the occupied preparation, not by the box length. -/
theorem occupied_clock_rate_positive : 0 < restRate seed :=
  background_rate_pos seed_background

/-- At fixed native preparation, the wave frequency approaches zero even
when expressed relative to the same occupied carrier's positive rate. -/
theorem frequency_per_occupied_clock_tends_zero {lo hi s : ℝ}
    (hs : IsolatedSlope lo hi s) (hl : 0 < lo) :
    Tendsto (fun n => measuredFrequency (periodicSymbol n)
      (periodicRoot lo hi s n) / restRate seed) atTop (𝓝 0) := by
  simpa using (frequency_tendsto_zero hs hl).div_const (restRate seed)

/-- The fundamental periodic wave spans an increasing number of native
cells. A fixed-size ruler in those cells therefore does not produce a
fixed-distance refinement. -/
theorem periodic_cycle_cells (n : ℕ) :
    2 * Real.pi / pitch n = (n : ℝ) + 3 := by
  unfold pitch axisAngle
  have hn : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem periodic_cycle_cells_diverge :
    Tendsto (fun n => 2 * Real.pi / pitch n) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_atTop.1
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)) (B - 3))
  apply Filter.eventually_atTop.2
  refine ⟨N, ?_⟩
  intro n hn
  rw [periodic_cycle_cells]
  linarith [hN n hn]

end
end C19Goldstone
