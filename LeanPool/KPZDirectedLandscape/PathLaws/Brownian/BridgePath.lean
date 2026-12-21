/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgePath

/-! # Bridge path -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- The affine bridge representation in `lem:BBest` starts at `y` when the input
path starts at zero. -/
theorem brownianBridgePath_start :
    ∀ {s t : ℝ} (h : s < t) (y x : ℝ) (w : C(ℝ≥0, ℝ)),
      w 0 = 0 → brownianBridgePath h y x w ⟨s, le_rfl, h.le⟩ = y := by
  intro s t h y x w hw
  -- At the start, elapsed time is zero.
  change w ⟨s - s, sub_nonneg.mpr le_rfl⟩ -
    (s - s) / (t - s) * w ⟨t - s, sub_nonneg.mpr h.le⟩ +
    y + (s - s) / (t - s) * (x - y) = y
  have hz : (⟨s - s, sub_nonneg.mpr le_rfl⟩ : ℝ≥0) = 0 := by
    apply Subtype.ext
    exact sub_self s
  rw [hz]
  change w (0 : ℝ≥0) -
    (s - s) / (t - s) * w (⟨t - s, sub_nonneg.mpr h.le⟩ : ℝ≥0) +
    y + (s - s) / (t - s) * (x - y) = y
  rw [hw]
  simp only [sub_self, zero_div, zero_mul, zero_add, add_zero]

/-- The affine bridge representation in `lem:BBest` ends at `x` for every input
path. -/
theorem brownianBridgePath_end :
    ∀ {s t : ℝ} (h : s < t) (y x : ℝ) (w : C(ℝ≥0, ℝ)),
      brownianBridgePath h y x w ⟨t, h.le, le_rfl⟩ = x := by
  intro s t h y x w
  -- At the end, the Brownian terms cancel and the affine drift reaches x.
  change w ⟨t - s, sub_nonneg.mpr h.le⟩ -
    (t - s) / (t - s) * w ⟨t - s, sub_nonneg.mpr h.le⟩ +
    y + (t - s) / (t - s) * (x - y) = x
  rw [div_self (ne_of_gt (sub_pos.mpr h))]
  ring

end PathLaws
