/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Tactic.Linarith

/-! A bounded mark is in the physical square tested by LayerEndsAt. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Conversion from the scaled mark bounds to the absolute coordinate bound used for
layer-end connections. -/
theorem hit_mark_in_layer_end_square (μ : PtNorm 1) (t r n D K : ℝ) (O v : Vertex 1)
    (ht : |t| ≤ 1) (hr : 0 < r) (hW : 0 < scaleW μ r t) (hn : 2 ≤ n) (hrn : r ≤ n)
    (hK : 0 ≤ K) (hD : 0 ≤ D + 2) (hwidth : scaleW μ r t ≤ K * r)
    (hsize : 4 + (D + 2) * K ≤ n)
    (hoCol : |(O.1 : ℝ)| ≤ 2 * n ^ 2) (hoHeight : |(O.2 0 : ℝ)| ≤ n ^ 3 / 2)
    (hU : |scaledU O r v| ≤ 2) (hY : |scaledY μ t O r v| ≤ D + 2) :
    |(v.1 : ℝ)| ≤ n ^ 4 ∧ |(v.2 0 : ℝ)| ≤ n ^ 4 := by
  have hU' : |(v.1 : ℝ) - O.1| ≤ 2 * r := by
    simpa only [scaledU, Int.cast_sub, abs_div, abs_of_pos hr, div_le_iff₀ hr] using hU
  have hY' : |(v.2 0 : ℝ) - O.2 0 - t * ((v.1 : ℝ) - O.1)| ≤ (D + 2) * scaleW μ r t := by
    simpa only [scaledY, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
      sub_zero, abs_div, abs_of_pos hW, div_le_iff₀ hW] using hY
  have hpart : |t * ((v.1 : ℝ) - O.1)| ≤ 2 * r := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ht hU' (abs_nonneg _) zero_le_one
  have hWn := hwidth.trans (mul_le_mul_of_nonneg_left hrn hK)
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hnn : 2 * n ≤ n ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hn hn0]
  have hn4 : 4 * n ^ 2 ≤ n ^ 4 := by
    have hh : 4 ≤ n ^ 2 := by linarith only [hnn, hn]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg n)]
  have hn3 : 2 * n ^ 3 ≤ n ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hn0 3)]
  constructor
  · have hh := abs_sub_le (v.1 : ℝ) (O.1 : ℝ) 0
    simp only [sub_zero] at hh
    linarith only [hh, hU', hoCol, hrn, hnn, hn4, sq_nonneg n]
  · have hΔ := abs_sub_le ((v.2 0 : ℝ) - O.2 0) (t * ((v.1 : ℝ) - O.1)) 0
    have hv := abs_sub_le (v.2 0 : ℝ) (O.2 0 : ℝ) 0
    simp only [sub_zero] at hΔ hv
    have hheight : (D + 2) * scaleW μ r t + 2 * r ≤ n ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hWn hD
      nlinarith only [hh, hrn, mul_le_mul_of_nonneg_right hsize hn0, hn0]
    linarith only [hΔ, hv, hY', hpart, hheight, hoHeight, hn3, hn4, pow_nonneg hn0 3]

end FPPCurvature
