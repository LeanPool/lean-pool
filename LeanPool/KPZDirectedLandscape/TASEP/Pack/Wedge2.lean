/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Notation

/-!
# Rounding bounds in the peak frame

Spatial rounding loses less than one lattice unit. Parity-constrained height
rounding loses less than two. The padding ceiling has error less than one.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem latticePeak_bounds {k : ℕ} (h : PackedWedge k) (ε : Positive) (i : Fin (k + 1)) :
    (latticePeak h ε i : ℝ) ≤ 2 * (h.time 0 - h.time i) / ε.val ∧
    2 * (h.time 0 - h.time i) / ε.val < (latticePeak h ε i : ℝ) + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

open Classical in
theorem latticePeakHeight_bounds {k : ℕ} (h : PackedWedge k) (ε : Positive) (i : Fin (k + 1)) :
    (latticePeakHeight h ε i : ℝ) ≤ h.height i / Real.sqrt ε.val ∧
    h.height i / Real.sqrt ε.val < (latticePeakHeight h ε i : ℝ) + 2 := by
  let c : ℤ := latticePeak h ε i
  let y : ℝ := h.height i / Real.sqrt ε.val
  change ((2 * ⌊(y - c) / 2⌋ + c : ℤ) : ℝ) ≤ y ∧
    y < ((2 * ⌊(y - c) / 2⌋ + c : ℤ) : ℝ) + 2
  push_cast
  constructor
  · linarith only [Int.floor_le ((y - c) / 2)]
  · linarith only [Int.lt_floor_add_one ((y - c) / 2)]

open Classical in
theorem packed_padding_ceiling_bounds (ε : Positive) :
    (⌈ε.val⁻¹ ^ 2⌉ : ℝ) - 1 < ε.val⁻¹ ^ 2 ∧
    ε.val⁻¹ ^ 2 ≤ (⌈ε.val⁻¹ ^ 2⌉ : ℝ) := by
  have hceil := (Int.ceil_eq_iff (a := ε.val⁻¹ ^ 2) (z := ⌈ε.val⁻¹ ^ 2⌉)).mp rfl
  exact hceil

end KPZDirectedLandscape.TASEP
