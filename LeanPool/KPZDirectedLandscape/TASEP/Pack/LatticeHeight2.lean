/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.LatticeHeight
import Mathlib.Probability.Notation

/-!
# Slopes of the packed envelope

The differences of the envelope lie between the smallest and largest
differences of its cones. Outside the peaks all cones have the same slope.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem packed_envelope_sub_mem_Icc {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (x y a b : ℤ)
    (hcone : ∀ i, latticePeakHeight h ε i - |y - latticePeak h ε i| -
        (latticePeakHeight h ε i - |x - latticePeak h ε i|) ∈ Set.Icc a b) :
    packedInitialHeight h ε y - packedInitialHeight h ε x ∈ Set.Icc a b := by
  obtain ⟨i, hi⟩ := packedInitialHeight_exists_cone h ε x
  obtain ⟨j, hj⟩ := packedInitialHeight_exists_cone h ε y
  have hiy := packed_cone_le_initialHeight h ε y i
  have hjx := packed_cone_le_initialHeight h ε x j
  have hlo := (hcone i).1
  have hhi := (hcone j).2
  exact ⟨by omega, by omega⟩

open Classical in
theorem packedInitialHeight_step {k : ℕ} (h : PackedWedge k) (ε : Positive) (z : ℤ) :
    packedInitialHeight h ε (z + 1) - packedInitialHeight h ε z = 1 ∨
    packedInitialHeight h ε (z + 1) - packedInitialHeight h ε z = -1 := by
  have hbounds := packed_envelope_sub_mem_Icc h ε z (z + 1) (-1) 1 (by
    intro i
    let c := latticePeak h ε i
    change latticePeakHeight h ε i - |z + 1 - c| -
      (latticePeakHeight h ε i - |z - c|) ∈ Set.Icc (-1 : ℤ) 1
    by_cases hz : z < c
    · rw [abs_of_nonpos (show z + 1 - c ≤ 0 by omega),
        abs_of_nonpos (show z - c ≤ 0 by omega)]
      exact ⟨by omega, by omega⟩
    · rw [abs_of_nonneg (show 0 ≤ z + 1 - c by omega),
        abs_of_nonneg (show 0 ≤ z - c by omega)]
      exact ⟨by omega, by omega⟩)
  have hlo := hbounds.1
  have hhi := hbounds.2
  have hp := packedInitialHeight_mod_two h ε z
  have hps := packedInitialHeight_mod_two h ε (z + 1)
  omega

open Classical in
theorem packedInitialHeight_step_of_lt_last {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℤ) (hz : z < latticePeak h ε (Fin.last k)) :
    packedInitialHeight h ε (z + 1) - packedInitialHeight h ε z = 1 := by
  have hbounds := packed_envelope_sub_mem_Icc h ε z (z + 1) 1 1 (by
    intro i
    have hi := latticePeak_last_le h ε i
    rw [abs_of_nonpos (show z + 1 - latticePeak h ε i ≤ 0 by omega),
      abs_of_nonpos (show z - latticePeak h ε i ≤ 0 by omega)]
    exact ⟨by omega, by omega⟩)
  exact le_antisymm hbounds.2 hbounds.1

open Classical in
theorem packedInitialHeight_step_of_nonneg {k : ℕ} (h : PackedWedge k) (ε : Positive)
    (z : ℤ) (hz : 0 ≤ z) :
    packedInitialHeight h ε (z + 1) - packedInitialHeight h ε z = -1 := by
  have hbounds := packed_envelope_sub_mem_Icc h ε z (z + 1) (-1) (-1) (by
    intro i
    have hi := latticePeak_nonpos h ε i
    rw [abs_of_nonneg (show 0 ≤ z + 1 - latticePeak h ε i by omega),
      abs_of_nonneg (show 0 ≤ z - latticePeak h ε i by omega)]
    exact ⟨by omega, by omega⟩)
  exact le_antisymm hbounds.2 hbounds.1

end KPZDirectedLandscape.TASEP
