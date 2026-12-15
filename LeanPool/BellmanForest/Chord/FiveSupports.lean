/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.EscapeReal

/-!
# Five supports for the three rotations of the chord

In the chord's frame (chord along 0°, path below it), the three rotations
that lay the chord along an edge of the forest are the headings `e^{i80°}`,
`-1` and `e^{-i80°}`, named 20°, 120° and 220° after Gibbs' rotations. Each
turns the three edge normals onto three of the five directions 90°, 190°,
250°, 290°, 350°. Weighting the rotations by `√3 cos 10°`, `2 sin 10°`,
`√3 cos 10°` collects the nine terms onto the chord certificate's weights.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-! ## Identities of 10° -/

/-- `2 cos 20° = √3 cos 10° + sin 10°`, i.e. `cos (30° − 10°)`. -/
theorem double_cos20 : 4 * cos10 ^ 2 - 2 - √3 * cos10 - sin10 = 0 := by
  linear_combination (2 * cos10) * triple_cos + (2 * sin10) * triple_sin +
    (-8 * cos10 ^ 2 + 8 * sin10 ^ 2 + 2) * pythagoras

theorem identity190 : 4 * √3 * cos10 * sin10 + 3 * sin10 - √3 * cos10 = 0 := by
  linear_combination (1 - 4 * sin10) * double_cos20 + (16 * sin10 - 4) * pythagoras +
    4 * triple_sin

theorem identity90 :
    2 * √3 * cos10 + 3 * sin10 ^ 2 - 3 * cos10 ^ 2 - 2 * √3 * cos10 * sin10 = 0 := by
  linear_combination (-2 * (1 - sin10)) * double_cos20 + (5 - 8 * sin10) * pythagoras -
    2 * triple_sin

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem tan10_mul : tan10 * cos10 = sin10 := by
  unfold tan10
  field_simp [cos10_pos.ne']

theorem halfShift_mul : halfShift * (2 * cos10 ^ 2 - 1) = √3 * sin10 * cos10 := by
  unfold halfShift tan20
  field_simp [double_cos_pos.ne']

/-! ## Directions and rotations -/

/-- The unit vector pointing up in the chord frame. -/
def up : ℂ := ⟨0, 1⟩

/-- The contact direction at 190 degrees in the chord frame. -/
def dir190 : ℂ := ⟨-cos10, -sin10⟩

/-- The contact direction at 250 degrees in the chord frame. -/
def dir250 : ℂ := ⟨-(2 * sin10 * cos10), -(2 * cos10 ^ 2 - 1)⟩

/-- The contact direction at 290 degrees in the chord frame. -/
def dir290 : ℂ := ⟨2 * sin10 * cos10, -(2 * cos10 ^ 2 - 1)⟩

/-- The contact direction at 350 degrees in the chord frame. -/
def dir350 : ℂ := ⟨cos10, -sin10⟩

/-- `e^{i80°}`: the left side carries the chord. -/
def turn20 : ℂ := ⟨sin10, cos10⟩

/-- `-1`: the base carries the chord. -/
def turn120 : ℂ := ⟨-1, 0⟩

/-- `e^{-i80°}`: the right side carries the chord. -/
def turn220 : ℂ := ⟨sin10, -cos10⟩

theorem norm_turn20 : ‖turn20‖ = 1 := by
  have squared : ‖turn20‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [turn20]
    nlinarith [pythagoras]
  nlinarith [norm_nonneg turn20]

theorem norm_turn120 : ‖turn120‖ = 1 := by
  simp [turn120, Complex.norm_def, Complex.normSq_apply]

theorem norm_turn220 : ‖turn220‖ = 1 := by
  have squared : ‖turn220‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [turn220]
    nlinarith [pythagoras]
  nlinarith [norm_nonneg turn220]

/-- Scaled by `sin 10°`, the edge terms of rotation 20° are supports at 190°
(base, twice), 290° (right side) and 90° (left side). -/
theorem rotation20 (base right left : ℂ) :
    sin10 * (pair (edgeNormal 0) (turn20 * base) + pair (edgeNormal 1) (turn20 * right) +
        pair (edgeNormal 2) (turn20 * left)) =
      2 * sin10 * pair dir190 base + pair dir290 right + pair up left := by
  simp only [pair, edgeNormal, turn20, dir190, dir290, up, Complex.mul_re, Complex.mul_im]
  linear_combination (sin10 * right.re - cos10 * right.im) * two_height_mul -
    (sin10 * left.re - cos10 * left.im) * two_height_mul + right.im * pythagoras +
    left.im * pythagoras

theorem rotation120 (base right left : ℂ) :
    sin10 * (pair (edgeNormal 0) (turn120 * base) + pair (edgeNormal 1) (turn120 * right) +
        pair (edgeNormal 2) (turn120 * left)) =
      2 * sin10 * pair up base + pair dir190 right + pair dir350 left := by
  simp only [pair, edgeNormal, turn120, dir190, dir350, up, Complex.mul_re, Complex.mul_im]
  linear_combination (-right.re) * two_height_mul + left.re * two_height_mul

theorem rotation220 (base right left : ℂ) :
    sin10 * (pair (edgeNormal 0) (turn220 * base) + pair (edgeNormal 1) (turn220 * right) +
        pair (edgeNormal 2) (turn220 * left)) =
      2 * sin10 * pair dir350 base + pair up right + pair dir250 left := by
  simp only [pair, edgeNormal, turn220, dir250, dir350, up, Complex.mul_re, Complex.mul_im]
  linear_combination (sin10 * right.re + cos10 * right.im) * two_height_mul -
    (sin10 * left.re + cos10 * left.im) * two_height_mul + right.im * pythagoras +
    left.im * pythagoras

/-! ## Collecting onto the certificate's weights -/

/-- `cos 10° · (√3 cos 10° + sin 10°)`: the certificate's weights, rescaled. -/
def scale : ℝ := cos10 * (√3 * cos10 + sin10)

theorem scale_pos : 0 < scale :=
  mul_pos cos10_pos (by nlinarith [cos10_pos, sin10_pos, Real.sqrt_nonneg 3, sqrt3_gt])

theorem collect_chord (point : ℂ) :
    scale * pair chordWeight point = (√3 * cos10 + 2 * sin10 ^ 2) * pair up point := by
  simp only [scale, pair, chordWeight, up]
  linear_combination point.im *
    (cos10 ^ 2 / 2 * sqrt3_sq - 1 / 2 * identity90 +
      (√3 * cos10 + sin10) / 2 * tan10_mul)

theorem collect190 (point : ℂ) :
    scale * pair weight190 point = 2 * sin10 * (√3 * cos10 + 1) * pair dir190 point := by
  simp only [scale, pair, weight190, dir190]
  linear_combination (cos10 * point.re / 2 + sin10 * point.im / 2) * identity190 -
    ((√3 * cos10 + sin10) * point.im / 2) * tan10_mul

theorem collect350 (point : ℂ) :
    scale * pair weight350 point = 2 * sin10 * (√3 * cos10 + 1) * pair dir350 point := by
  simp only [scale, pair, weight350, dir350]
  linear_combination (-cos10 * point.re / 2 + sin10 * point.im / 2) * identity190 -
    ((√3 * cos10 + sin10) * point.im / 2) * tan10_mul

theorem collect250 (point : ℂ) :
    scale * pair weight250 point = √3 * cos10 * pair dir250 point := by
  simp only [scale, pair, weight250, dir250]
  linear_combination point.re * (-2 * cos10 * halfShift_mul + cos10 * halfShift * double_cos20) +
    point.im * (√3 * cos10 / 2) * double_cos20

theorem collect290 (point : ℂ) :
    scale * pair weight290 point = √3 * cos10 * pair dir290 point := by
  simp only [scale, pair, weight290, dir290]
  linear_combination point.re * (2 * cos10 * halfShift_mul - cos10 * halfShift * double_cos20) +
    point.im * (√3 * cos10 / 2) * double_cos20

/-- The chord certificate in terms of the five support directions. -/
theorem collect (points : Fin 6 → ℂ) :
    scale * ∑ index, pair (weights index) (points index) =
      (√3 * cos10 + 2 * sin10 ^ 2) * (pair up (points 0) + pair up (points 4)) +
        2 * sin10 * (√3 * cos10 + 1) * (pair dir190 (points 1) + pair dir350 (points 5)) +
        √3 * cos10 * (pair dir250 (points 2) + pair dir290 (points 3)) := by
  rw [Fin.sum_univ_six]
  have entries : weights 0 = chordWeight ∧ weights 1 = weight190 ∧ weights 2 = weight250 ∧
      weights 3 = weight290 ∧ weights 4 = chordWeight ∧ weights 5 = weight350 := by
    simp [weights]
  obtain ⟨entry0, entry1, entry2, entry3, entry4, entry5⟩ := entries
  rw [entry0, entry1, entry2, entry3, entry4, entry5]
  linear_combination collect_chord (points 0) + collect190 (points 1) + collect250 (points 2) +
    collect290 (points 3) + collect_chord (points 4) + collect350 (points 5)

end BellmanForest.Chord
