/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Data
public import Mathlib.Tactic.IntervalCases

/-! # The rims and areas of the two regular polygons -/
@[expose] public section

namespace FourTranslations.Cert.Example
open Conjugates
open scoped Real
noncomputable section

/-- The center of the square in the exact construction coordinates. -/
def center : ℂ :=
  (⟨⟨42, 117,-234,-39⟩, ⟨-351, 156, 117, 14⟩⟩ : Point).loc

/-- The complex radius from the square's center to its first vertex. -/
def radius : ℂ := ⟨(3 - S * W) / 4, (3 + S * W) / 4⟩

theorem nonzero : radius ≠ 0 := by
  intro h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [radius, Complex.zero_re, Complex.zero_im] at a b
  linarith

theorem step_six : step 6 = ⟨1 / 2, S / 2⟩ := by
  rw [step, show 2 / (↑(6 : ℕ) : ℝ) * π = π / 3 by norm_num; ring]
  apply Complex.ext <;> simp [Real.cos_pi_div_three, Real.sin_pi_div_three, S]

theorem square_area : area 4 radius = 3 * S / 2 := by
  norm_num [area, radial, step_four, radius, cross_def, Complex.mul_re, Complex.mul_im]
  ring_nf
  rw [S_sq, W_sq]
  ring

theorem hexagon_area : area 6 1 = 3 * S / 2 := by
  norm_num [area, radial, step_six, cross_def]; ring

theorem area_pos : 0 < 3 * S / 2 := by linarith [S_bounds.1]

private def sq : ℕ → Point
  | 1 => ⟨⟨-156, 117,-234,-105⟩, ⟨-153, 156, 117,-52⟩⟩
  | 2 => ⟨⟨-156, 117,-234, 27⟩, ⟨-549, 156, 117,-52⟩⟩
  | 3 => ⟨⟨240, 117,-234, 27⟩, ⟨-549, 156, 117, 80⟩⟩
  | _ => ⟨⟨240, 117,-234,-105⟩, ⟨-153, 156, 117, 80⟩⟩

private def hex : ℕ → Point
  | 1 => ⟨⟨132, 0, 0, 0⟩, ⟨0, 132, 0, 0⟩⟩
  | 2 => ⟨⟨-132, 0, 0, 0⟩, ⟨0, 132, 0, 0⟩⟩
  | 3 => ⟨⟨-264, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 4 => ⟨⟨-132, 0, 0, 0⟩, ⟨0,-132, 0, 0⟩⟩
  | 5 => ⟨⟨132, 0, 0, 0⟩, ⟨0,-132, 0, 0⟩⟩
  | _ => ⟨⟨264, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

theorem square_rim : square.IsRim 4 center radius := by
  intro i hi
  have ix : square.point (square.atRim i) = sq i := by interval_cases i <;> decide +kernel
  rw [Mesh.loc, ix]
  interval_cases i <;> apply Complex.ext <;>
    norm_num [sq, Point.loc, Scalar.val, vertex, radial, step_four, center, radius,
      pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

private theorem hex_vertex (i : ℕ) (h : i ≤ 6) :
    (hex i).loc = vertex 6 0 1 i := by
  have e : step 6 ^ 2 = (⟨-1 / 2, S / 2⟩ : ℂ) := by
    rw [step_six, pow_two]
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
    · linear_combination - S_sq / 4
    ring
  have t : step 6 ^ 3 = -1 := step_half (h := 3) (by decide)
  have a : step 6 ^ 4 = -step 6 := by rw [pow_succ, t, neg_one_mul]
  have b : step 6 ^ 5 = -(step 6 ^ 2) := by
    rw [show 5 = 3 + 2 by decide, pow_add, t, neg_one_mul]
  have c : step 6 ^ 6 = 1 := (step_primitive (by decide : 0 < 6)).pow_eq_one
  interval_cases i <;>
    simp only [vertex, radial, c, b, a, t, e, pow_one, pow_zero] <;>
    apply Complex.ext <;> norm_num [step_six, hex, Point.loc, Scalar.val] <;> ring

theorem hexagon_rim : hexagon.IsRim 6 0 1 := by
  intro i hi
  have ix : hexagon.point (hexagon.atRim i) = hex i := by
    interval_cases i <;> decide +kernel
  rw [Mesh.loc, ix, hex_vertex i hi]

end
end FourTranslations.Cert.Example
