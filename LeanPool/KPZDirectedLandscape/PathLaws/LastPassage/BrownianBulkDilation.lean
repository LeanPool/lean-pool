/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitGeometry

/-! Deterministic bulk scaling for Brownian tail route Step 5. -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

/-- The zero-start bulk scales pointwise under parabolic dilation
(`eq:BDPstatcoupling`, Brownian tail route Step 5). -/
theorem shortExitBulkValue_dilate (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (T : ℝ≥0) (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    shortExitBulkValue n 0 T zero_le (fun i => rectanglePathDilation a ha (g i)) =
      shortExitBulkValue n 0 ((NNReal.mk a ha.le) ^ 2 * T) zero_le g / a := by
  let c : ℝ≥0 := (NNReal.mk a ha.le) ^ 2
  have hc : 0 < c := pow_pos ha 2
  -- The bulk rows are the same original rows, evaluated at scaled time.
  have hprofiles : ∀ i t, 0 ≤ t →
      shortExitBulkProfiles n (fun i => rectanglePathDilation a ha (g i)) i t =
        shortExitBulkProfiles n g i ((c : ℝ) * t) / a := by
    intro i t ht
    have hnn : Real.toNNReal ((c : ℝ) * t) = c * Real.toNNReal t := by
      simpa only [Real.toNNReal_coe] using
        (Real.toNNReal_mul (NNReal.coe_nonneg c) (q := t))
    have hf := shortExitBulkProfiles_apply n
      (fun i => rectanglePathDilation a ha (g i)) i (Real.toNNReal t)
    have hg := shortExitBulkProfiles_apply n g i (Real.toNNReal ((c : ℝ) * t))
    simp only [Real.coe_toNNReal t ht] at hf
    rw [Real.coe_toNNReal ((c : ℝ) * t) (mul_nonneg c.val_nonneg ht)] at hg
    rw [hf, hg, rectanglePathDilation_apply, hnn]
  -- Apply the existing last-passage dilation to those profiles.
  rw [shortExitBulkValue_zero, shortExitBulkValue_zero]
  exact lastPassage_dilate_of_profiles c T hc a ha
    (shortExitBulkProfiles n (fun i => rectanglePathDilation a ha (g i)))
    (shortExitBulkProfiles n g) hprofiles

end PathLaws.DL

end
