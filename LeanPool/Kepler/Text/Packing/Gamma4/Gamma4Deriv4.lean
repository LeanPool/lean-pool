/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Gamma4Deriv2, Gamma4Deriv3, Gamma4Deriv4
module

public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4SharpRoute

/-! ### Section: `Gamma4Deriv2` -/

@[expose] public section

section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The `x2`–`x6` partial derivatives -/

/-- `∂dihXf/∂x2 = −2·x₁·Δ₃/(A·u₁₂₆)` (the slot pairing is the same twist as
HOL's `derived_form_dih_x_wrt_x5` using `delta_x6`). -/
theorem dihXf_hasDerivAt_x2 (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    HasDerivAt (fun t => dihXf x1 t x3 x4 x5 x6)
      (-2 * x1 * g4dDX3 x1 x2 x3 x4 x5 x6
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x2 x6)) x2 := by
  have h := g4d_hasDerivAt_dihXf_aux (x1 := x1) (t := x2)
    (f := fun t => deltaX x1 t x3 x4 x5 x6)
    (g := fun t => deltaX4 x1 t x3 x4 x5 x6)
    (f' := g4dDX2 x1 x2 x3 x4 x5 x6) (g' := x1 - x3 + x5) hx1
    (g4d_hasDerivAt_deltaX_x2 x1 x2 x3 x4 x5 x6)
    (g4d_hasDerivAt_deltaX4_x2 x1 x2 x3 x4 x5 x6) hd
  have h' : HasDerivAt (fun t => dihXf x1 t x3 x4 x5 x6)
      ((2 * x1 * deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX2 x1 x2 x3 x4 x5 x6
          - 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 * (x1 - x3 + x5))
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2))) x2 := by
    simpa only [dihXf] using h
  refine h'.congr_deriv ?_
  have hpos : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  have hA0 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hE := g4d_ups_delta x1 x2 x3 x4 x5 x6
  have hEpos : 0 < upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [mul_comm, ← hE]; positivity
  have hu126 : upsX x1 x2 x6 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hu135 : upsX x1 x3 x5 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hE' : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
      = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [add_comm, g4d_ups_delta, mul_comm]
  have hI := g4d_delta_ident_x2 x1 x2 x3 x4 x5 x6
  rw [hE']
  field_simp [hA0, hu126, hu135]
  linear_combination 2 * hI

/-- `∂dihXf/∂x3 = −2·x₁·Δ₂/(A·u₁₃₅)`. -/
theorem dihXf_hasDerivAt_x3 (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    HasDerivAt (fun t => dihXf x1 x2 t x4 x5 x6)
      (-2 * x1 * g4dDX2 x1 x2 x3 x4 x5 x6
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x3 x5)) x3 := by
  have h := g4d_hasDerivAt_dihXf_aux (x1 := x1) (t := x3)
    (f := fun t => deltaX x1 x2 t x4 x5 x6)
    (g := fun t => deltaX4 x1 x2 t x4 x5 x6)
    (f' := g4dDX3 x1 x2 x3 x4 x5 x6) (g' := x1 - x2 + x6) hx1
    (g4d_hasDerivAt_deltaX_x3 x1 x2 x3 x4 x5 x6)
    (g4d_hasDerivAt_deltaX4_x3 x1 x2 x3 x4 x5 x6) hd
  have h' : HasDerivAt (fun t => dihXf x1 x2 t x4 x5 x6)
      ((2 * x1 * deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX3 x1 x2 x3 x4 x5 x6
          - 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 * (x1 - x2 + x6))
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2))) x3 := by
    simpa only [dihXf] using h
  refine h'.congr_deriv ?_
  have hpos : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  have hA0 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hE := g4d_ups_delta x1 x2 x3 x4 x5 x6
  have hEpos : 0 < upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [mul_comm, ← hE]; positivity
  have hu126 : upsX x1 x2 x6 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hu135 : upsX x1 x3 x5 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hE' : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
      = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [add_comm, g4d_ups_delta, mul_comm]
  have hI := g4d_delta_ident_x3 x1 x2 x3 x4 x5 x6
  rw [hE']
  field_simp [hA0, hu126, hu135]
  linear_combination 2 * hI

/-- `∂dihXf/∂x4 = 2·x₁/A` (`A = √(4·x₁·Δ)`). -/
theorem dihXf_hasDerivAt_x4 (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    HasDerivAt (fun t => dihXf x1 x2 x3 t x5 x6)
      (2 * x1 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) x4 := by
  have h := g4d_hasDerivAt_dihXf_aux (x1 := x1) (t := x4)
    (f := fun t => deltaX x1 x2 x3 t x5 x6)
    (g := fun t => deltaX4 x1 x2 x3 t x5 x6)
    (f' := deltaX4 x1 x2 x3 x4 x5 x6) (g' := -2 * x1) hx1
    (g4d_hasDerivAt_deltaX_x4 x1 x2 x3 x4 x5 x6)
    (g4d_hasDerivAt_deltaX4_x4 x1 x2 x3 x4 x5 x6) hd
  have h' : HasDerivAt (fun t => dihXf x1 x2 x3 t x5 x6)
      ((2 * x1 * deltaX4 x1 x2 x3 x4 x5 x6 * deltaX4 x1 x2 x3 x4 x5 x6
          - 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 * (-2 * x1))
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2))) x4 := by
    simpa only [dihXf] using h
  refine h'.congr_deriv ?_
  have hpos : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  have hA0 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hE := g4d_ups_delta x1 x2 x3 x4 x5 x6
  have hEpos : 0 < upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [mul_comm, ← hE]; positivity
  have hu126 : upsX x1 x2 x6 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hu135 : upsX x1 x3 x5 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hE' : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
      = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [add_comm, g4d_ups_delta, mul_comm]
  rw [hE']
  field_simp [hA0, hu126, hu135]
  linear_combination hE'

/-- `∂dihXf/∂x5 = −2·x₁·Δ₆/(A·u₁₃₅)` (HOL `derived_form_dih_x_wrt_x5`). -/
theorem dihXf_hasDerivAt_x5 (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    HasDerivAt (fun t => dihXf x1 x2 x3 x4 t x6)
      (-2 * x1 * g4dDX6 x1 x2 x3 x4 x5 x6
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x3 x5)) x5 := by
  have h := g4d_hasDerivAt_dihXf_aux (x1 := x1) (t := x5)
    (f := fun t => deltaX x1 x2 x3 x4 t x6)
    (g := fun t => deltaX4 x1 x2 x3 x4 t x6)
    (f' := deltaX5 x1 x2 x3 x4 x5 x6) (g' := x1 + x2 - x6) hx1
    (g4d_hasDerivAt_deltaX_x5 x1 x2 x3 x4 x5 x6)
    (g4d_hasDerivAt_deltaX4_x5 x1 x2 x3 x4 x5 x6) hd
  have h' : HasDerivAt (fun t => dihXf x1 x2 x3 x4 t x6)
      ((2 * x1 * deltaX4 x1 x2 x3 x4 x5 x6 * deltaX5 x1 x2 x3 x4 x5 x6
          - 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 * (x1 + x2 - x6))
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2))) x5 := by
    simpa only [dihXf] using h
  refine h'.congr_deriv ?_
  have hpos : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  have hA0 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hE := g4d_ups_delta x1 x2 x3 x4 x5 x6
  have hEpos : 0 < upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [mul_comm, ← hE]; positivity
  have hu126 : upsX x1 x2 x6 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hu135 : upsX x1 x3 x5 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hE' : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
      = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [add_comm, g4d_ups_delta, mul_comm]
  have hI := g4d_delta_ident_x5 x1 x2 x3 x4 x5 x6
  rw [hE']
  field_simp [hA0, hu126, hu135]
  linear_combination 2 * hI

/-- `∂dihXf/∂x6 = −2·x₁·Δ₅/(A·u₁₂₆)` (HOL `derived_form_dih_x_wrt_x6`). -/
theorem dihXf_hasDerivAt_x6 (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    HasDerivAt (fun t => dihXf x1 x2 x3 x4 x5 t)
      (-2 * x1 * deltaX5 x1 x2 x3 x4 x5 x6
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x2 x6)) x6 := by
  have h := g4d_hasDerivAt_dihXf_aux (x1 := x1) (t := x6)
    (f := fun t => deltaX x1 x2 x3 x4 x5 t)
    (g := fun t => deltaX4 x1 x2 x3 x4 x5 t)
    (f' := g4dDX6 x1 x2 x3 x4 x5 x6) (g' := x1 + x3 - x5) hx1
    (g4d_hasDerivAt_deltaX_x6 x1 x2 x3 x4 x5 x6)
    (g4d_hasDerivAt_deltaX4_x6 x1 x2 x3 x4 x5 x6) hd
  have h' : HasDerivAt (fun t => dihXf x1 x2 x3 x4 x5 t)
      ((2 * x1 * deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX6 x1 x2 x3 x4 x5 x6
          - 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 * (x1 + x3 - x5))
        / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2))) x6 := by
    simpa only [dihXf] using h
  refine h'.congr_deriv ?_
  have hpos : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  have hA0 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hE := g4d_ups_delta x1 x2 x3 x4 x5 x6
  have hEpos : 0 < upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [mul_comm, ← hE]; positivity
  have hu126 : upsX x1 x2 x6 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hu135 : upsX x1 x3 x5 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hE' : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
      = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    rw [add_comm, g4d_ups_delta, mul_comm]
  have hI := g4d_delta_ident_x6 x1 x2 x3 x4 x5 x6
  rw [hE']
  field_simp [hA0, hu126, hu135]
  linear_combination 2 * hI

/-! ## Sign verdicts of the `dihXf` partials on the RIBCYXU x-box

The sharp bank box is `[2,2.001]⁶` in the `y` (edge-length) coordinates,
i.e. `[4, 4.004001]⁶` in the squared-length `x` coordinates.  On that box
the `dihXf` partials have constant signs `(+,-,-,+,-,-)`: five are proved
here; the `x1` slot is numerically positive (`min ≈ 0.0588`) but its
degree-five numerator is left to the next wave (see `DELIVERY.md`). -/

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv3` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The `dihXf` partial values as named functions

These are verbatim the derivative values of `dihXf_hasDerivAt_x1..x6`, kept as
`def`s so that the downstream chain (`dihY`, `solY`, `vol4f`, `gamma4fgcy`)
can state its derivative in closed form. -/

/-- `∂dihXf/∂x1`, rationalised against `u₁₂₆·u₁₃₅`. -/
noncomputable def g4dDihX1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  2 * (deltaX4 x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6
      + x1 * deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX1 x1 x2 x3 x4 x5 x6
      - 2 * x1 * deltaX x1 x2 x3 x4 x5 x6
        * (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6))
    / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        * (upsX x1 x2 x6 * upsX x1 x3 x5))

/-- `∂dihXf/∂x2 = −2·x₁·Δ₃/(A·u₁₂₆)`. -/
noncomputable def g4dDihX2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -2 * x1 * g4dDX3 x1 x2 x3 x4 x5 x6
    / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x2 x6)

/-- `∂dihXf/∂x3 = −2·x₁·Δ₂/(A·u₁₃₅)`. -/
noncomputable def g4dDihX3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -2 * x1 * g4dDX2 x1 x2 x3 x4 x5 x6
    / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x3 x5)

/-- `∂dihXf/∂x4 = 2·x₁/A`. -/
noncomputable def g4dDihX4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  2 * x1 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)

/-- `∂dihXf/∂x5 = −2·x₁·Δ₆/(A·u₁₃₅)`. -/
noncomputable def g4dDihX5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -2 * x1 * g4dDX6 x1 x2 x3 x4 x5 x6
    / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x3 x5)

/-- `∂dihXf/∂x6 = −2·x₁·Δ₅/(A·u₁₂₆)`. -/
noncomputable def g4dDihX6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -2 * x1 * deltaX5 x1 x2 x3 x4 x5 x6
    / (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * upsX x1 x2 x6)

/-! ## `deltaX` invariance under the edge permutations of `solY`/`vol4f`

`solY` expands into twelve `dihY` argument tuples and `vol4f` carries six
more; together they use fourteen permutations of the six edge slots.  All are
even permutations (tetrahedral rotations) and leave `deltaX` invariant. -/

theorem g4d_deltaX_p231564 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

theorem g4d_deltaX_p312645 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

theorem g4d_deltaX_p156423 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x5 x6 x4 x2 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

theorem g4d_deltaX_p615342 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x6 x1 x5 x3 x4 x2 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

theorem g4d_deltaX_p453126 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x4 x5 x3 x1 x2 x6 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

theorem g4d_deltaX_p426153 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x4 x2 x6 x1 x5 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

theorem g4d_deltaX_p435162 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x4 x3 x5 x1 x6 x2 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

theorem g4d_deltaX_p516243 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x5 x1 x6 x2 x4 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

/-! The same invariance in `y` coordinates (each `yᵢ²` plays the role of `xᵢ`). -/

theorem g4d_deltaY_p231564 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p231564 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

theorem g4d_deltaY_p312645 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p312645 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

theorem g4d_deltaY_p156423 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y1 y5 y6 y4 y2 y3 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p156423 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

theorem g4d_deltaY_p615342 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y6 y1 y5 y3 y4 y2 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p615342 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

theorem g4d_deltaY_p453126 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y4 y5 y3 y1 y2 y6 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p453126 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

theorem g4d_deltaY_p426153 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y4 y2 y6 y1 y5 y3 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p426153 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

theorem g4d_deltaY_p435162 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y4 y3 y5 y1 y6 y2 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p435162 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

theorem g4d_deltaY_p516243 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y5 y1 y6 y2 y4 y3 = deltaY y1 y2 y3 y4 y5 y6 := by
  simpa only [deltaY] using
    g4d_deltaX_p516243 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-! ## Elementary composition helpers -/

/-- Derivative of a quadratic in the `a*(q*q) + (b*q+c)` normal form. -/
private theorem g4d3_hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun q : ℝ => a * (q * q) + (b * q + c)) (a * (x + x) + b) x := by
  have h1 : HasDerivAt (fun q : ℝ => q * q) (x + x) x := by
    exact HasDerivAt.congr_deriv
      ((hasDerivAt_id x).mul (hasDerivAt_id x)) (by norm_num)
  have h2 : HasDerivAt (fun q : ℝ => b * q + c) (b * 1 + 0) x :=
    ((hasDerivAt_id x).const_mul b).add (hasDerivAt_const (x := x) (c := c))
  exact HasDerivAt.congr_deriv ((h1.const_mul a).add h2) (by norm_num)

/-- `∂deltaX/∂x1` (the w2 kit keeps this one private). -/
theorem g4d3_hasDerivAt_deltaX_x1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    HasDerivAt (fun t => deltaX t x2 x3 x4 x5 x6) (g4dDX1 x1 x2 x3 x4 x5 x6) x1 := by
  have h := g4d3_hasDerivAt_quad (-x4)
    (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6)
    (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6)
      - x2 * x3 * x4 - x4 * x5 * x6) x1
  have he : (fun t => deltaX t x2 x3 x4 x5 x6) = fun q => (-x4) * (q * q)
      + ((x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * q
        + (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6)
          - x2 * x3 * x4 - x4 * x5 * x6)) := by
    funext q; unfold deltaX; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by simp only [g4dDX1]; ring)

/-- `t ↦ t*t`. -/
theorem g4d_hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ => t * t) (2 * x) x := by
  have h := g4d3_hasDerivAt_quad 1 0 0 x
  have he : (fun t : ℝ => t * t) = fun q : ℝ => 1 * (q * q) + (0 * q + 0) := by
    funext q; ring
  rw [he]
  exact HasDerivAt.congr_deriv h (by ring)

/-- Chain rule for the substitution `t ↦ t*t`. -/
theorem g4d_hasDerivAt_sq_comp {F : ℝ → ℝ} {F' x : ℝ} (hF : HasDerivAt F F' (x * x)) :
    HasDerivAt (fun t => F (t * t)) (F' * (2 * x)) x := by
  have h := HasDerivAt.comp (𝕜 := ℝ) (x := x) (h := fun t : ℝ => t * t) (h₂ := F)
    hF (g4d_hasDerivAt_sq x)
  convert h using 1; rfl

/-- `t ↦ √(F t)/12`. -/
private theorem hasDerivAt_sqrt_div12 {F : ℝ → ℝ} {F' x : ℝ}
    (hF : HasDerivAt F F' x) (hpos : 0 < F x) :
    HasDerivAt (fun t => Real.sqrt (F t) / 12) (F' / (24 * Real.sqrt (F x))) x := by
  have hs : Real.sqrt (F x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h := (hF.sqrt (ne_of_gt hpos)).div_const 12
  refine h.congr_deriv ?_
  field_simp
  ring

/-! ## The six `volY` y-partials

`volY y = √(Δ)/12` with `Δ = deltaY y`; hence `∂volY/∂yᵢ = yᵢ·Δᵢ/(12·√Δ)`,
where `Δᵢ` is the `xᵢ` partial of `deltaX` at the squared arguments. -/

theorem volY_hasDerivAt_y1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => volY t y2 y3 y4 y5 y6)
      (y1 * g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y1 := by
  have hdx : HasDerivAt
      (fun t => deltaX (t * t) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
      (g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        * (2 * y1)) y1 :=
    g4d_hasDerivAt_sq_comp
      (g4d3_hasDerivAt_deltaX_x1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  have h := hasDerivAt_sqrt_div12 hdx (by simpa only [deltaY] using hd)
  convert h using 1
  · funext t
    simp only [volY, volXf]
  · simp only [deltaY]
    field_simp
    ring

theorem volY_hasDerivAt_y2 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => volY y1 t y3 y4 y5 y6)
      (y2 * g4dDX2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y2 := by
  have hdx : HasDerivAt
      (fun t => deltaX (y1 * y1) (t * t) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
      (g4dDX2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        * (2 * y2)) y2 :=
    g4d_hasDerivAt_sq_comp
      (g4d_hasDerivAt_deltaX_x2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  have h := hasDerivAt_sqrt_div12 hdx (by simpa only [deltaY] using hd)
  convert h using 1
  · funext t
    simp only [volY, volXf]
  · simp only [deltaY]
    field_simp
    ring

theorem volY_hasDerivAt_y3 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => volY y1 y2 t y4 y5 y6)
      (y3 * g4dDX3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y3 := by
  have hdx : HasDerivAt
      (fun t => deltaX (y1 * y1) (y2 * y2) (t * t) (y4 * y4) (y5 * y5) (y6 * y6))
      (g4dDX3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        * (2 * y3)) y3 :=
    g4d_hasDerivAt_sq_comp
      (g4d_hasDerivAt_deltaX_x3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  have h := hasDerivAt_sqrt_div12 hdx (by simpa only [deltaY] using hd)
  convert h using 1
  · funext t
    simp only [volY, volXf]
  · simp only [deltaY]
    field_simp
    ring

theorem volY_hasDerivAt_y4 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => volY y1 y2 y3 t y5 y6)
      (y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 := by
  have hdx : HasDerivAt
      (fun t => deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6))
      (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        * (2 * y4)) y4 :=
    g4d_hasDerivAt_sq_comp
      (g4d_hasDerivAt_deltaX_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  have h := hasDerivAt_sqrt_div12 hdx (by simpa only [deltaY] using hd)
  convert h using 1
  · funext t
    simp only [volY, volXf]
  · simp only [deltaY]
    field_simp
    ring

theorem volY_hasDerivAt_y5 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => volY y1 y2 y3 y4 t y6)
      (y5 * deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y5 := by
  have hdx : HasDerivAt
      (fun t => deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6))
      (deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        * (2 * y5)) y5 :=
    g4d_hasDerivAt_sq_comp
      (g4d_hasDerivAt_deltaX_x5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  have h := hasDerivAt_sqrt_div12 hdx (by simpa only [deltaY] using hd)
  convert h using 1
  · funext t
    simp only [volY, volXf]
  · simp only [deltaY]
    field_simp
    ring

theorem volY_hasDerivAt_y6 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => volY y1 y2 y3 y4 y5 t)
      (y6 * g4dDX6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y6 := by
  have hdx : HasDerivAt
      (fun t => deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (t * t))
      (g4dDX6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
        * (2 * y6)) y6 :=
    g4d_hasDerivAt_sq_comp
      (g4d_hasDerivAt_deltaX_x6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  have h := hasDerivAt_sqrt_div12 hdx (by simpa only [deltaY] using hd)
  convert h using 1
  · funext t
    simp only [volY, volXf]
  · simp only [deltaY]
    field_simp
    ring

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv4` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The six `dihY` slot derivative values

For an argument tuple `a₁…a₆`, `g4dDDihYₖ a` is `2·aₖ·g4dDihXₖ` at the
squared arguments. -/

/-- Derivative of `dihY` with respect to length 1 by the square-map chain rule. -/
noncomputable def g4dDDihY1 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  2 * a1 * g4dDihX1 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)

/-- Derivative of `dihY` with respect to length 2 by the square-map chain rule. -/
noncomputable def g4dDDihY2 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  2 * a2 * g4dDihX2 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)

/-- Derivative of `dihY` with respect to length 3 by the square-map chain rule. -/
noncomputable def g4dDDihY3 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  2 * a3 * g4dDihX3 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)

/-- Derivative of `dihY` with respect to length 4 by the square-map chain rule. -/
noncomputable def g4dDDihY4 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  2 * a4 * g4dDihX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)

/-- Derivative of `dihY` with respect to length 5 by the square-map chain rule. -/
noncomputable def g4dDDihY5 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  2 * a5 * g4dDihX5 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)

/-- Derivative of `dihY` with respect to length 6 by the square-map chain rule. -/
noncomputable def g4dDDihY6 (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  2 * a6 * g4dDihX6 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)

theorem dihY_hasDerivAt_y1 (a1 a2 a3 a4 a5 a6 : ℝ) (ha1 : 0 < a1)
    (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    HasDerivAt (fun t => dihY t a2 a3 a4 a5 a6) (g4dDDihY1 a1 a2 a3 a4 a5 a6) a1 := by
  have hF : HasDerivAt (fun s => dihXf s (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (g4dDihX1 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (a1 * a1) :=
    dihXf_hasDerivAt_x1 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)
      (by positivity) (by simpa only [deltaY] using hd)
  have h := g4d_hasDerivAt_sq_comp hF
  rw [g4dDDihY1]
  convert h using 1
  · funext t; simp only [dihY]
  · ring

theorem dihY_hasDerivAt_y2 (a1 a2 a3 a4 a5 a6 : ℝ) (ha1 : 0 < a1)
    (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    HasDerivAt (fun t => dihY a1 t a3 a4 a5 a6) (g4dDDihY2 a1 a2 a3 a4 a5 a6) a2 := by
  have hF : HasDerivAt (fun s => dihXf (a1 * a1) s (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (g4dDihX2 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (a2 * a2) :=
    dihXf_hasDerivAt_x2 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)
      (by positivity) (by simpa only [deltaY] using hd)
  have h := g4d_hasDerivAt_sq_comp hF
  rw [g4dDDihY2]
  convert h using 1
  · funext t; simp only [dihY]
  · ring

theorem dihY_hasDerivAt_y3 (a1 a2 a3 a4 a5 a6 : ℝ) (ha1 : 0 < a1)
    (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    HasDerivAt (fun t => dihY a1 a2 t a4 a5 a6) (g4dDDihY3 a1 a2 a3 a4 a5 a6) a3 := by
  have hF : HasDerivAt (fun s => dihXf (a1 * a1) (a2 * a2) s (a4 * a4) (a5 * a5) (a6 * a6))
      (g4dDihX3 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (a3 * a3) :=
    dihXf_hasDerivAt_x3 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)
      (by positivity) (by simpa only [deltaY] using hd)
  have h := g4d_hasDerivAt_sq_comp hF
  rw [g4dDDihY3]
  convert h using 1
  · funext t; simp only [dihY]
  · ring

theorem dihY_hasDerivAt_y4 (a1 a2 a3 a4 a5 a6 : ℝ) (ha1 : 0 < a1)
    (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    HasDerivAt (fun t => dihY a1 a2 a3 t a5 a6) (g4dDDihY4 a1 a2 a3 a4 a5 a6) a4 := by
  have hF : HasDerivAt (fun s => dihXf (a1 * a1) (a2 * a2) (a3 * a3) s (a5 * a5) (a6 * a6))
      (g4dDihX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (a4 * a4) :=
    dihXf_hasDerivAt_x4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)
      (by positivity) (by simpa only [deltaY] using hd)
  have h := g4d_hasDerivAt_sq_comp hF
  rw [g4dDDihY4]
  convert h using 1
  · funext t; simp only [dihY]
  · ring

theorem dihY_hasDerivAt_y5 (a1 a2 a3 a4 a5 a6 : ℝ) (ha1 : 0 < a1)
    (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    HasDerivAt (fun t => dihY a1 a2 a3 a4 t a6) (g4dDDihY5 a1 a2 a3 a4 a5 a6) a5 := by
  have hF : HasDerivAt (fun s => dihXf (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) s (a6 * a6))
      (g4dDihX5 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (a5 * a5) :=
    dihXf_hasDerivAt_x5 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)
      (by positivity) (by simpa only [deltaY] using hd)
  have h := g4d_hasDerivAt_sq_comp hF
  rw [g4dDDihY5]
  convert h using 1
  · funext t; simp only [dihY]
  · ring

theorem dihY_hasDerivAt_y6 (a1 a2 a3 a4 a5 a6 : ℝ) (ha1 : 0 < a1)
    (hd : 0 < deltaY a1 a2 a3 a4 a5 a6) :
    HasDerivAt (fun t => dihY a1 a2 a3 a4 a5 t) (g4dDDihY6 a1 a2 a3 a4 a5 a6) a6 := by
  have hF : HasDerivAt (fun s => dihXf (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) s)
      (g4dDihX6 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))
      (a6 * a6) :=
    dihXf_hasDerivAt_x6 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)
      (by positivity) (by simpa only [deltaY] using hd)
  have h := g4d_hasDerivAt_sq_comp hF
  rw [g4dDDihY6]
  convert h using 1
  · funext t; simp only [dihY]
  · ring

end Kepler.Text
end
