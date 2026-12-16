/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Standard.Angle

/-!
# Support points turn with their directions

A point of a list maximizing the linear functional of a direction supports
it. Three directions met counterclockwise, supported at three points of a
convex polygon, are supported counterclockwise; a direction between two
directions supported at one point, less than a half turn apart, is supported
there too.
-/

@[expose] public section


namespace BellmanForest

open Real

/-- The linear functional of `direction`, evaluated at `point`. -/
def support (direction point : ℂ) : ℝ := direction.re * point.re + direction.im * point.im

theorem pairing_eq_support (vector : ℤ × ℤ) (point : ℂ) :
    pairing vector point = support (direction vector) point := rfl

theorem support_sub (direction first second : ℂ) :
    support direction (first - second) = support direction first - support direction second := by
  simp only [support, Complex.sub_re, Complex.sub_im]; ring

theorem orient_zero_mul_support (first middle last point : ℂ) :
    orient 0 first last * support middle point =
      orient 0 middle last * support first point + orient 0 first middle * support last point := by
  simp only [orient, support, sub_zero]; ring

theorem norm_sq_mul_support (first second point : ℂ) :
    ‖first‖ ^ 2 * support second point = support first second * support first point +
      orient 0 first second * support ⟨-first.im, first.re⟩ point := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [orient, support, sub_zero]; ring

theorem ccwTurn_sub_ccwTurn (base first second : ℝ) :
    ∃ winding : ℤ, ccwTurn base second - ccwTurn base first =
      second - first + (winding : ℝ) * (2 * π) := by
  obtain ⟨winding, eq⟩ := ccwTurn_sub base first
  obtain ⟨winding', eq'⟩ := ccwTurn_sub base second
  refine ⟨winding' - winding, ?_⟩
  rw [eq, eq', zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

theorem orient_zero_eq_sin {first second : ℂ} (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (base : ℝ) : orient 0 first second = ‖first‖ * ‖second‖ *
      sin (ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first)) := by
  have := orient_eq_sin (lowest := 0) (by simpa using first_ne) (by simpa using second_ne)
  simp only [sub_zero] at this
  obtain ⟨winding, eq⟩ := ccwTurn_sub_ccwTurn base (Complex.arg first) (Complex.arg second)
  rw [this, eq, sin_add_int_mul_two_pi]

theorem support_eq_cos {first second : ℂ} (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    (base : ℝ) : support first second = ‖first‖ * ‖second‖ *
      cos (ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first)) := by
  obtain ⟨winding, eq⟩ := ccwTurn_sub_ccwTurn base (Complex.arg first) (Complex.arg second)
  rw [eq, cos_add_int_mul_two_pi, cos_sub, Complex.cos_arg first_ne, Complex.cos_arg second_ne,
    Complex.sin_arg, Complex.sin_arg]
  have first_pos := norm_pos_iff.mpr first_ne
  have second_pos := norm_pos_iff.mpr second_ne
  field_simp
  simp only [support]; ring

/-- Two directions at the same angle have proportional functionals. -/
theorem support_of_same_turn {first second : ℂ} (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    {base : ℝ} (same : ccwTurn base (Complex.arg first) = ccwTurn base (Complex.arg second))
    (point : ℂ) : ‖first‖ * support second point = ‖second‖ * support first point := by
  have identity := norm_sq_mul_support first second point
  rw [support_eq_cos first_ne second_ne base, orient_zero_eq_sin first_ne second_ne base, same,
    sub_self, cos_zero, sin_zero] at identity
  have first_pos := norm_pos_iff.mpr first_ne
  have : ‖first‖ * (‖first‖ * support second point - ‖second‖ * support first point) = 0 := by
    linear_combination identity
  rcases mul_eq_zero.mp this with zero | zero
  · exact absurd zero first_pos.ne'
  · linarith

theorem orient_zero_pos {first second : ℂ} (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    {base : ℝ} (positive : 0 < ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first))
    (small : ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first) < π) :
    0 < orient 0 first second := by
  rw [orient_zero_eq_sin first_ne second_ne base]
  have := norm_pos_iff.mpr first_ne
  have := norm_pos_iff.mpr second_ne
  have := sin_pos_of_pos_of_lt_pi positive small
  positivity

theorem orient_zero_pos_of_wrap {first second : ℂ} (first_ne : first ≠ 0) (second_ne : second ≠ 0)
    {base : ℝ}
    (positive : 0 < ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first) + 2 * π)
    (small : ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first) + 2 * π < π) :
    0 < orient 0 first second := by
  rw [orient_zero_eq_sin first_ne second_ne base, ← sin_add_two_pi]
  have := norm_pos_iff.mpr first_ne
  have := norm_pos_iff.mpr second_ne
  have := sin_pos_of_pos_of_lt_pi positive small
  positivity

/-- A direction strictly between two directions less than a half turn apart
is supported where both are, strictly if one of them is. -/
theorem support_pos_between {first middle last point : ℂ} (first_ne : first ≠ 0)
    (middle_ne : middle ≠ 0) (last_ne : last ≠ 0) {base : ℝ}
    (first_middle : ccwTurn base (Complex.arg first) < ccwTurn base (Complex.arg middle))
    (middle_last : ccwTurn base (Complex.arg middle) < ccwTurn base (Complex.arg last))
    (span : ccwTurn base (Complex.arg last) - ccwTurn base (Complex.arg first) ≤ π)
    (first_nonneg : 0 ≤ support first point) (last_nonneg : 0 ≤ support last point)
    (some_pos : 0 < support first point ∨ 0 < support last point) :
    0 < support middle point := by
  have outer : 0 ≤ orient 0 first last := by
    rw [orient_zero_eq_sin first_ne last_ne base]
    have := sin_nonneg_of_nonneg_of_le_pi (by linarith) span
    positivity
  have left := orient_zero_pos first_ne middle_ne (base := base) (by linarith) (by linarith)
  have right := orient_zero_pos middle_ne last_ne (base := base) (by linarith) (by linarith)
  have identity := orient_zero_mul_support first middle last point
  have sum_pos : 0 < orient 0 middle last * support first point +
      orient 0 first middle * support last point := by
    rcases some_pos with first_pos | last_pos
    · nlinarith [mul_nonneg left.le last_nonneg]
    · nlinarith [mul_nonneg right.le first_nonneg]
  by_contra nonpos
  have := mul_nonpos_of_nonneg_of_nonpos outer (not_lt.mp nonpos)
  linarith

/-- Two consecutive counterclockwise turns of directions cannot be supported
by a clockwise triangle. -/
theorem not_clockwise_of_supports {first second third A B C : ℂ}
    (first_second : 0 < orient 0 first second) (second_third : 0 < orient 0 second third)
    (first_B : support first B ≤ support first A) (first_C : support first C ≤ support first A)
    (second_A : support second A ≤ support second B)
    (second_C : support second C ≤ support second B)
    (third_A : support third A ≤ support third C) (third_B : support third B ≤ support third C)
    (clockwise : orient A B C < 0) : False := by
  have product (left right : ℂ) : orient A B C * orient 0 left right =
      support left (B - A) * support right (C - A) -
        support left (C - A) * support right (B - A) := by
    simp only [orient, support, sub_zero, Complex.sub_re, Complex.sub_im]; ring
  have first_second' := product first second
  have second_third' := product second third
  simp only [support_sub] at first_second' second_third'
  have negative := mul_neg_of_neg_of_pos clockwise first_second
  have negative' := mul_neg_of_neg_of_pos clockwise second_third
  rcases le_or_gt (support second C - support second A) 0 with nonpos | positive
  · nlinarith [mul_nonneg (sub_nonneg.mpr first_B) (neg_nonneg.mpr nonpos),
      mul_nonneg (sub_nonneg.mpr first_C) (sub_nonneg.mpr second_A)]
  · nlinarith [mul_le_mul_of_nonneg_right (show support second C - support second A ≤
        support second B - support second A by linarith) (sub_nonneg.mpr third_A),
      mul_le_mul_of_nonneg_left (show support third B - support third A ≤
        support third C - support third A by linarith) positive.le]

/-- Three directions met counterclockwise, each supported at its own point
among three, are supported counterclockwise. -/
theorem orient_pos_of_supports {first second third A B C : ℂ} (first_ne : first ≠ 0)
    (second_ne : second ≠ 0) (third_ne : third ≠ 0) {base : ℝ}
    (first_second : ccwTurn base (Complex.arg first) < ccwTurn base (Complex.arg second))
    (second_third : ccwTurn base (Complex.arg second) < ccwTurn base (Complex.arg third))
    (first_B : support first B ≤ support first A) (first_C : support first C ≤ support first A)
    (second_A : support second A ≤ support second B)
    (second_C : support second C ≤ support second B)
    (third_A : support third A ≤ support third C) (third_B : support third B ≤ support third C)
    (turning : orient A B C ≠ 0) : 0 < orient A B C := by
  have first_second' :
      0 < ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first) := by linarith
  rcases lt_or_gt_of_ne turning with clockwise | counterclockwise
  · exfalso
    have := ccwTurn_nonneg base (Complex.arg first)
    have := ccwTurn_lt base (Complex.arg third)
    by_cases first_gap : ccwTurn base (Complex.arg second) - ccwTurn base (Complex.arg first) < π
    · by_cases second_gap :
          ccwTurn base (Complex.arg third) - ccwTurn base (Complex.arg second) < π
      · exact not_clockwise_of_supports (orient_zero_pos first_ne second_ne first_second' first_gap)
          (orient_zero_pos second_ne third_ne (by linarith) second_gap)
          first_B first_C second_A second_C third_A third_B clockwise
      · refine not_clockwise_of_supports (A := C) (B := A) (C := B)
          (orient_zero_pos_of_wrap third_ne first_ne (base := base) (by linarith) (by linarith))
          (orient_zero_pos first_ne second_ne first_second' first_gap)
          third_A third_B first_C first_B second_C second_A ?_
        rwa [← orient_cyclic C A B]
    · refine not_clockwise_of_supports (A := B) (B := C) (C := A)
        (orient_zero_pos second_ne third_ne (by linarith) (by linarith))
        (orient_zero_pos_of_wrap third_ne first_ne (base := base) (by linarith) (by linarith))
        second_C second_A third_B third_A first_B first_C ?_
      rwa [orient_cyclic A B C]
  · exact counterclockwise

/-- `first`, `second`, `third` are in counterclockwise cyclic order. -/
def Cyclic (first second third : ℕ) : Prop :=
  (first < second ∧ second < third) ∨ (second < third ∧ third < first) ∨
    (third < first ∧ first < second)

theorem ConvexCCW.orient_pos_of_cyclic {points : List ℂ} (convex : ConvexCCW points)
    {first second third : ℕ} (first_lt : first < points.length) (second_lt : second < points.length)
    (third_lt : third < points.length) (cyclic : Cyclic first second third) :
    0 < orient points[first] points[second] points[third] := by
  rcases cyclic with ⟨first_second, second_third⟩ | ⟨second_third, third_first⟩ |
    ⟨third_first, first_second⟩
  · exact convex first_second second_third third_lt
  · rw [← orient_cyclic]; exact convex second_third third_first first_lt
  · rw [orient_cyclic points[third]]; exact convex third_first first_second second_lt

/-- Three counterclockwise directions supported at three corners of a convex
polygon are supported in counterclockwise order of the corners. -/
theorem ConvexCCW.cyclic_of_supports {points : List ℂ} (convex : ConvexCCW points)
    {first second third : ℕ} (first_lt : first < points.length) (second_lt : second < points.length)
    (third_lt : third < points.length) (first_second : first ≠ second)
    (second_third : second ≠ third) (first_third : first ≠ third)
    {direction₁ direction₂ direction₃ : ℂ} (ne₁ : direction₁ ≠ 0) (ne₂ : direction₂ ≠ 0)
    (ne₃ : direction₃ ≠ 0) {base : ℝ}
    (lt₁₂ : ccwTurn base (Complex.arg direction₁) < ccwTurn base (Complex.arg direction₂))
    (lt₂₃ : ccwTurn base (Complex.arg direction₂) < ccwTurn base (Complex.arg direction₃))
    (supports₁ : ∀ point ∈ points, support direction₁ point ≤ support direction₁ points[first])
    (supports₂ : ∀ point ∈ points, support direction₂ point ≤ support direction₂ points[second])
    (supports₃ : ∀ point ∈ points, support direction₃ point ≤ support direction₃ points[third]) :
    Cyclic first second third := by
  by_contra not_cyclic
  have reversed : Cyclic first third second := by
    simp only [Cyclic] at not_cyclic ⊢; omega
  have backwards := convex.orient_pos_of_cyclic first_lt third_lt second_lt reversed
  rw [orient_swap] at backwards
  have forwards := orient_pos_of_supports ne₁ ne₂ ne₃ lt₁₂ lt₂₃
    (supports₁ _ (List.getElem_mem _)) (supports₁ _ (List.getElem_mem _))
    (supports₂ _ (List.getElem_mem _)) (supports₂ _ (List.getElem_mem _))
    (supports₃ _ (List.getElem_mem _)) (supports₃ _ (List.getElem_mem _)) (by linarith)
  linarith

end BellmanForest
