/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor

/-! The intermediate particle coordinate and its full-line cell measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The middle lattice coordinate in the centered discrete heat factorization. -/
noncomputable def heatMiddleCell {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (n : ℕ) (z : ℝ) : ℤ :=
  packedAnchor h ε + ⌊r.val / (ε.val * Real.sqrt ε.val)⌋ -
    ⌊z / Real.sqrt ε.val⌋ - 2 * (n : ℤ)

theorem measurable_heatMiddleCell {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (n : ℕ) : Measurable (heatMiddleCell h ε r n) :=
  (measurable_const.sub (Int.measurable_floor.comp (measurable_id.div_const _))).sub_const _

/-- Each lattice coordinate has an entire cell of width one square-root mesh. -/
theorem map_heatMiddleCell {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (n : ℕ) :
    volume.map (heatMiddleCell h ε r n) =
      ENNReal.ofReal (Real.sqrt ε.val) • Measure.count := by
  let d := Real.sqrt ε.val
  let c : ℤ := packedAnchor h ε + ⌊r.val / (ε.val * d)⌋
  have hd : 0 < d := Real.sqrt_pos_of_pos ε.property
  apply Measure.ext_of_singleton
  intro w
  let j : ℤ := c - 2 * (n : ℤ) - w
  rw [Measure.map_apply (measurable_heatMiddleCell h ε r n) (measurableSet_singleton _)]
  have hfiber : heatMiddleCell h ε r n ⁻¹' {w} = Ico ((j : ℝ) * d) (((j : ℝ) + 1) * d) := by
    ext z
    change c - ⌊z / d⌋ - 2 * (n : ℤ) = w ↔ _
    rw [show c - ⌊z / d⌋ - 2 * (n : ℤ) = w ↔ ⌊z / d⌋ = j by dsimp [j]; omega]
    rw [Int.floor_eq_iff, mem_Ico, le_div_iff₀ hd, div_lt_iff₀ hd]
  rw [hfiber, Real.volume_Ico, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  congr 1
  ring

end KPZDirectedLandscape.KPZFixedPoint
