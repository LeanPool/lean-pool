/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.ScaledVariables
public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The observation site, height threshold, and centered start are rounded on their
respective meshes. Removing a walk prefix changes only the spatial phase
coordinate when the start is shifted by twice the prefix length.
-/

public section

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem airy_scaled_floor_error (δ u : ℝ) (hδ : 0 < δ) :
    0 ≤ u - δ * (⌊u / δ⌋ : ℝ) ∧ u - δ * (⌊u / δ⌋ : ℝ) < δ := by
  have h₁ := Int.floor_le (u / δ)
  have h₂ := Int.lt_floor_add_one (u / δ)
  have h₁' := (le_div_iff₀ hδ).mp h₁
  have h₂' := (div_lt_iff₀ hδ).mp h₂
  constructor <;> linarith only [h₁', h₂']

/-- The ceiling for the label and the three integer offsets together give
a height phase within two height mesh widths of the centered difference. -/
theorem airyHeightCoord_packed_rounding {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (x b z v : ℝ) (n : ℕ+)
    (hn : (n.val : ℤ) = TASEP.observationLabel h ε r x b) :
    |airyHeightCoord ε r n
      (TASEP.packedInitialHeight h ε 0 - ⌊z / Real.sqrt ε.val⌋)
      (TASEP.latticeObservation h ε x - 1 - ⌊(v - b) / Real.sqrt ε.val⌋) -
        (z - v)| ≤ 2 * Real.sqrt ε.val := by
  let δ := Real.sqrt ε.val
  let a : ℝ := TASEP.packedInitialHeight h ε 0
  let q : ℝ := TASEP.latticeObservation h ε x
  let t := r.val / (ε.val * δ)
  let L := (a - q + t - b / δ) / 2
  have hδ : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hn' : (n.val : ℝ) = (⌈L⌉ : ℝ) := by
    exact_mod_cast (show (n.val : ℤ) = ⌈L⌉ by
      rw [hn, TASEP.observationLabel, TASEP.packed_right_intercept_eq])
  have hceil := mul_le_mul_of_nonneg_left (Int.le_ceil L) hδ.le
  have hceil' := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one L) hδ
  have hstart := airy_scaled_floor_error δ z hδ
  have hend := airy_scaled_floor_error δ (v - b) hδ
  have hb : δ * (b / δ) = b := by field_simp
  rw [airyHeightCoord]
  push_cast
  change |δ * (2 * (n.val : ℝ) + (q - 1 - (⌊(v - b) / δ⌋ : ℝ) -
    (a - (⌊z / δ⌋ : ℝ))) - t) - (z - v)| ≤ 2 * δ
  rw [hn', show δ * (2 * (⌈L⌉ : ℝ) + (q - 1 - (⌊(v - b) / δ⌋ : ℝ) -
      (a - (⌊z / δ⌋ : ℝ))) - t) - (z - v) =
      2 * (δ * (⌈L⌉ : ℝ) - δ * L) - δ +
        (v - b - δ * (⌊(v - b) / δ⌋ : ℝ)) - (z - δ * (⌊z / δ⌋ : ℝ)) by
    dsimp only [L]
    linear_combination -hb]
  exact abs_le.mpr ⟨by linarith only [hceil, hend.1, hstart.2],
    by linarith only [hceil', hstart.1, hend.2]⟩

/-- The packed spatial coordinate is the recentered observation with a
height-dependent correction and an error bounded by three spatial mesh widths. -/
theorem airySpatialCoord_packed_rounding {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (x b z v : ℝ) :
    |airySpatialCoord ε
      (TASEP.packedInitialHeight h ε 0 - ⌊z / Real.sqrt ε.val⌋)
      (TASEP.latticeObservation h ε x - 1 - ⌊(v - b) / Real.sqrt ε.val⌋) -
        (x + h.time 0 + Real.sqrt ε.val / 2 *
          (z - (v - b) - Real.sqrt ε.val * (TASEP.packedInitialHeight h ε 0 : ℝ)))| ≤
      3 * ε.val / 2 := by
  set δ := Real.sqrt ε.val
  have hδ : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hδ2 : δ ^ 2 = ε.val := Real.sq_sqrt ε.property.le
  have hobs := TASEP.latticeObservation_scaled_bounds h ε x
  have hstart := airy_scaled_floor_error δ z hδ
  have hend := airy_scaled_floor_error δ (v - b) hδ
  have hl := mul_le_mul_of_nonneg_left hend.1 hδ.le
  have hu := mul_le_mul_of_nonneg_left hend.2.le hδ.le
  have hl' := mul_le_mul_of_nonneg_left hstart.1 hδ.le
  have hu' := mul_le_mul_of_nonneg_left hstart.2.le hδ.le
  rw [airySpatialCoord, ← hδ2]
  rw [← hδ2] at hobs
  push_cast
  change |δ ^ 2 * ((TASEP.latticeObservation h ε x : ℝ) - 1 -
    (⌊(v - b) / δ⌋ : ℝ) - ((TASEP.packedInitialHeight h ε 0 : ℝ) - (⌊z / δ⌋ : ℝ))) / 2 -
      (x + h.time 0 + δ / 2 * (z - (v - b) - δ * (TASEP.packedInitialHeight h ε 0 : ℝ)))| ≤ 3 * δ ^
        2 / 2
  exact abs_le.mpr ⟨by nlinarith only [hobs.1, hl, hu'], by nlinarith only [hobs.2, hu, hl']⟩

/-- A hit after `d` steps uses label `n - d` and an integer start shifted by
`-2d`. The two changes cancel in height and add `εd` in space. -/
theorem airyCoords_remaining_label (ε r : TASEP.Positive) (n n' : ℕ+) (y p : ℤ) (d : ℕ)
    (hn : n'.val + d = n.val) :
    airySpatialCoord ε (y - 2 * (d : ℤ)) p = airySpatialCoord ε y p + ε.val * d ∧
    airyHeightCoord ε r n' (y - 2 * (d : ℤ)) p = airyHeightCoord ε r n y p := by
  have hn' : (n'.val : ℝ) + d = (n.val : ℝ) := by exact_mod_cast hn
  constructor
  · rw [airySpatialCoord, airySpatialCoord]
    push_cast
    ring
  · rw [airyHeightCoord, airyHeightCoord, ← hn']
    push_cast
    ring

end KPZDirectedLandscape.KPZFixedPoint
