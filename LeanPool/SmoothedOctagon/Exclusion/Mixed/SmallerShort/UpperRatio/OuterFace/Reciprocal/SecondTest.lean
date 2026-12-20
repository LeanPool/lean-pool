/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.Bounds
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.Polynomials

/-! # The second reciprocal-shape test -/

@[expose] public section

namespace SmoothedOctagon

open Real Set

/-! ### The second test -/

/-- `ξ = -d/e`. -/
noncomputable def urXi (x c : ℝ) : ℝ := -(1 + c) / (x - c)

/-- The residue `R = W(ξ)/7 - 17/4` at the pole `ξ = -d/e` of `1/Z`. -/
noncomputable def urRr (x c u : ℝ) : ℝ := urWr x c u (urXi x c) / 7 - 17 / 4

/-- `L = e⁴R`. -/
noncomputable def urLr (x c u : ℝ) : ℝ := (x - c) ^ 4 * urRr x c u

/-- `(H₁)_rrr = A(r) - 6e³R/Z⁴ + 2e³/Z³`. -/
theorem ur_H1d3_eq {x c u r : ℝ} (he : x - c ≠ 0) (hZ : urZr x c r ≠ 0) :
    urH1d3 x c u r = 3 * urW3 x c u / 98 + 6 * urW4 x c u * r / 49 +
      6 * urW4 x c u / (7 * (x - c)) - 6 * (x - c) ^ 3 * urRr x c u / urZr x c r ^ 4 +
      2 * (x - c) ^ 3 / urZr x c r ^ 3 := by
  unfold urH1d3 urRr urWd1 urWd2 urWd3 urXi
  rw [urWr_eq, urWr_eq]
  unfold urZr at *
  generalize urW0 x c u = W0
  generalize urW1 x c u = W1
  generalize urW2 x c u = W2
  generalize urW3 x c u = W3
  generalize urW4 x c u = W4
  field_simp
  ring

/-- `(H₁)_rr` in divided form. -/
theorem ur_H1d2_eq {x c u r : ℝ} (he : x - c ≠ 0) (hZ : urZr x c r ≠ 0) :
    urH1d2 x c u r = -urELd2 x c u + urWd2 x c u r / 196 + 6 * urW4 x c u * r / (7 * (x - c)) +
      2 * urW3 x c u / (7 * (x - c)) - 2 * (1 + c) * urW4 x c u / (7 * (x - c) ^ 2) +
      2 * (x - c) ^ 2 * urRr x c u / urZr x c r ^ 3 - (x - c) ^ 2 / urZr x c r ^ 2 := by
  unfold urH1d2 urRr urWd1 urWd2 urXi
  rw [urWr_eq, urWr_eq]
  unfold urZr at *
  generalize urW0 x c u = W0
  generalize urW1 x c u = W1
  generalize urW2 x c u = W2
  generalize urW3 x c u = W3
  generalize urW4 x c u = W4
  field_simp
  ring

/-- `L > 0` (identities B). -/
theorem ur_L_pos {x c u : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) : 0 < urLr x c u := by
  have he : x - c ≠ 0 := by linarith
  have hS : 0 < 1 + x := by linarith
  have key : 28 * (1 + x) * urLr x c u = (16 - 20 * u) * urPB0 (x - 2) (c - 5 / 8) / 4096 +
      (20 * u - 15) * urPB1 (x - 2) (c - 5 / 8) / 20480 := by
    unfold urLr urRr urXi urWr urDr urd1 urd2 ssE0 urPB0 urPB1
    field_simp
    ring
  have hB0 := ur_PB0_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hB1 := ur_PB1_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have : 0 < 28 * (1 + x) * urLr x c u := by
    rw [key]; exact ur_affine_pos hu hu2 hB0 hB1 (by norm_num) (by norm_num)
  exact pos_of_mul_pos_right this (by positivity)

end SmoothedOctagon
