/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.RotationTree
public import LeanPool.BellmanForest.Standard.Convex

/-!
# Angles of integer directions

The exact comparisons `angleLt` and `turnsBefore` on nonzero integer vectors
compare real angles: `angleLt` the arguments taken in `[0, 2π)`, and
`turnsBefore base` the counterclockwise turns from `base`.
-/

@[expose] public section


namespace BellmanForest

open Real

/-- The counterclockwise ccwTurn from angle `base` to angle `target`, in `[0, 2π)`. -/
noncomputable def ccwTurn (base target : ℝ) : ℝ := toIcoMod two_pi_pos 0 (target - base)

theorem ccwTurn_nonneg (base target : ℝ) : 0 ≤ ccwTurn base target :=
  (toIcoMod_mem_Ico' two_pi_pos _).1

theorem ccwTurn_lt (base target : ℝ) : ccwTurn base target < 2 * π :=
  (toIcoMod_mem_Ico' two_pi_pos _).2

theorem ccwTurn_eq_turn {base target base' target' : ℝ} :
    ccwTurn base target = ccwTurn base' target' ↔
      ∃ winding : ℤ, (target' - base') - (target - base) = winding • (2 * π) :=
  toIcoMod_eq_toIcoMod two_pi_pos

theorem ccwTurn_eq_self {base target : ℝ} (nonneg : 0 ≤ target - base)
    (small : target - base < 2 * π) : ccwTurn base target = target - base :=
  (toIcoMod_eq_self two_pi_pos).mpr ⟨nonneg, by simpa using small⟩

theorem ccwTurn_eq_add {base target : ℝ} (large : -(2 * π) ≤ target - base)
    (negative : target - base < 0) : ccwTurn base target = target - base + 2 * π :=
  (toIcoMod_eq_iff two_pi_pos).mpr ⟨Set.mem_Ico.mpr ⟨by linarith, by linarith⟩, -1, by
    rw [neg_one_zsmul]; ring⟩

theorem ccwTurn_self (angle : ℝ) : ccwTurn angle angle = 0 := by
  have nonnegative : 0 ≤ angle - angle := sub_nonneg.mpr le_rfl
  have within : angle - angle < 2 * π := by simpa only [sub_self] using two_pi_pos
  rw [ccwTurn_eq_self nonnegative within, sub_self]

theorem ccwTurn_sub (base target : ℝ) :
    ∃ winding : ℤ, ccwTurn base target = target - base + winding • (2 * π) := by
  refine ⟨-toIcoDiv two_pi_pos 0 (target - base), ?_⟩
  have := toIcoMod_sub_self two_pi_pos 0 (target - base)
  simp only [ccwTurn] at this ⊢
  rw [neg_zsmul] at this ⊢
  linarith

/-- Turns from `second` are turns from `first`, shifted. -/
theorem ccwTurn_shift (first second target : ℝ) :
    ccwTurn (ccwTurn first second) (ccwTurn first target) = ccwTurn second target := by
  obtain ⟨winding, eq⟩ := ccwTurn_sub first target
  obtain ⟨winding', eq'⟩ := ccwTurn_sub first second
  refine ccwTurn_eq_turn.mpr ⟨winding' - winding, ?_⟩
  rw [eq, eq', sub_zsmul]
  ring

/-- Turning from `second` rather than from `first`, in terms of turns from `first`. -/
theorem ccwTurn_from {first second target : ℝ} :
    ccwTurn second target = if ccwTurn first second ≤ ccwTurn first target
      then ccwTurn first target - ccwTurn first second
      else ccwTurn first target - ccwTurn first second + 2 * π := by
  rw [← ccwTurn_shift first second target]
  have := ccwTurn_lt first second
  have := ccwTurn_lt first target
  have := ccwTurn_nonneg first second
  have := ccwTurn_nonneg first target
  split_ifs with ordered
  · exact ccwTurn_eq_self (by linarith) (by linarith)
  · exact ccwTurn_eq_add (by linarith) (by linarith)

theorem ccwTurn_zero_arg (point : ℂ) :
    ccwTurn 0 (Complex.arg point) = if 0 ≤ Complex.arg point then Complex.arg point
      else Complex.arg point + 2 * π := by
  have := Complex.neg_pi_lt_arg point
  have := Complex.arg_le_pi point
  split_ifs with nonneg
  · simpa using ccwTurn_eq_self (base := 0) (by simpa using nonneg) (by simp; linarith [pi_pos])
  · simpa using ccwTurn_eq_add (base := 0) (by simp; linarith) (by simpa using not_le.mp nonneg)

theorem sin_pos_iff {angle : ℝ} (above : -π < angle) (below : angle < π) :
    0 < sin angle ↔ 0 < angle := by
  refine ⟨fun positive => ?_, fun positive => sin_pos_of_pos_of_lt_pi positive below⟩
  by_contra nonpos
  exact (sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp nonpos) above.le).not_gt positive

/-- An integer vector as a complex number. -/
def direction (vector : ℤ × ℤ) : ℂ := ⟨vector.1, vector.2⟩

/-- The polar argument of an integer vector interpreted as a complex point. -/
noncomputable def angle (vector : ℤ × ℤ) : ℝ := Complex.arg (direction vector)

theorem direction_ne {vector : ℤ × ℤ} (nonzero : vector ≠ 0) : direction vector ≠ 0 := by
  intro zero
  apply nonzero
  have re := congrArg Complex.re zero
  have im := congrArg Complex.im zero
  simp only [direction, Complex.zero_re, Complex.zero_im, Int.cast_eq_zero] at re im
  exact Prod.ext re im

theorem upperHalf_iff {vector : ℤ × ℤ} (nonzero : vector ≠ 0) :
    upperHalf vector = true ↔ ccwTurn 0 (angle vector) < π := by
  have pair : vector.1 ≠ 0 ∨ vector.2 ≠ 0 := by
    by_contra both
    simp only [not_or, not_not] at both
    exact nonzero (Prod.ext both.1 both.2)
  have range := Complex.neg_pi_lt_arg (direction vector)
  have range' := Complex.arg_le_pi (direction vector)
  rw [angle, ccwTurn_zero_arg]
  have nonneg_iff := @Complex.arg_nonneg_iff (direction vector)
  have below_iff := @Complex.arg_lt_pi_iff (direction vector)
  have im_eq : (direction vector).im = vector.2 := rfl
  have re_eq : (direction vector).re = vector.1 := rfl
  rw [im_eq] at nonneg_iff below_iff
  rw [re_eq] at below_iff
  simp only [upperHalf, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  split_ifs with nonneg
  · have im_nonneg : (0 : ℤ) ≤ vector.2 := by exact_mod_cast nonneg_iff.mp nonneg
    constructor
    · intro upper
      refine below_iff.mpr ?_
      rcases upper with up | ⟨level, right⟩
      · exact Or.inr (by exact_mod_cast up.ne')
      · exact Or.inl (by exact_mod_cast right.le)
    · intro below
      rcases below_iff.mp below with right | up
      · have right' : (0 : ℤ) ≤ vector.1 := by exact_mod_cast right
        omega
      · have up' : vector.2 ≠ 0 := by exact_mod_cast up
        omega
  · have im_neg : vector.2 < 0 := by
      by_contra not_neg
      exact nonneg (nonneg_iff.mpr (by exact_mod_cast not_lt.mp not_neg))
    constructor
    · intro upper; omega
    · intro below; linarith

theorem cross_eq_sin {left right : ℤ × ℤ} (left_ne : left ≠ 0) (right_ne : right ≠ 0) :
    (cross left right : ℝ) = ‖direction left‖ * ‖direction right‖ *
      sin (ccwTurn 0 (angle right) - ccwTurn 0 (angle left)) := by
  have := orient_eq_sin (lowest := 0) (by simpa using direction_ne left_ne)
    (by simpa using direction_ne right_ne)
  simp only [orient, sub_zero] at this
  obtain ⟨winding, eq⟩ := ccwTurn_sub 0 (angle left)
  obtain ⟨winding', eq'⟩ := ccwTurn_sub 0 (angle right)
  rw [eq, eq', show angle right - 0 + winding' • (2 * π) - (angle left - 0 + winding • (2 * π)) =
      angle right - angle left + ((winding' - winding : ℤ) : ℝ) * (2 * π) by
    push_cast; rw [zsmul_eq_mul, zsmul_eq_mul]; ring, sin_add_int_mul_two_pi]
  simp only [cross, direction] at this ⊢
  push_cast
  exact this

theorem angleLt_iff {left right : ℤ × ℤ} (left_ne : left ≠ 0) (right_ne : right ≠ 0) :
    angleLt left right = true ↔ ccwTurn 0 (angle left) < ccwTurn 0 (angle right) := by
  have left_pos := norm_pos_iff.mpr (direction_ne left_ne)
  have right_pos := norm_pos_iff.mpr (direction_ne right_ne)
  have cross_pos : 0 < cross left right ↔
      0 < sin (ccwTurn 0 (angle right) - ccwTurn 0 (angle left)) := by
    rw [← Int.cast_pos (R := ℝ), cross_eq_sin left_ne right_ne]
    exact ⟨fun positive => pos_of_mul_pos_right positive (by positivity),
      fun positive => by positivity⟩
  have upper_left := upperHalf_iff left_ne
  have upper_right := upperHalf_iff right_ne
  have := ccwTurn_nonneg 0 (angle left)
  have := ccwTurn_nonneg 0 (angle right)
  have := ccwTurn_lt 0 (angle left)
  have := ccwTurn_lt 0 (angle right)
  have same_half : ∀ (lower upper : ℝ), lower ≤ ccwTurn 0 (angle left) →
      ccwTurn 0 (angle left) < upper → lower ≤ ccwTurn 0 (angle right) →
      ccwTurn 0 (angle right) < upper → upper - lower ≤ π →
      (0 < cross left right ↔ ccwTurn 0 (angle left) < ccwTurn 0 (angle right)) := by
    intro lower upper left_low left_high right_low right_high width
    rw [cross_pos, sin_pos_iff (by linarith) (by linarith)]
    constructor <;> intro <;> linarith
  cases left_half : upperHalf left <;> cases right_half : upperHalf right <;>
    simp only [left_half, right_half, true_iff, false_iff, not_lt, Bool.false_eq_true]
      at upper_left upper_right
  · have comparison : angleLt left right = decide (0 < cross left right) := by
      simp [angleLt, left_half, right_half]
    rw [comparison, decide_eq_true_eq]
    exact same_half π (2 * π) upper_left (by linarith) upper_right (by linarith) (by linarith)
  · have comparison : angleLt left right = false := by
      simp [angleLt, left_half, right_half]
    rw [comparison, Bool.false_eq_true, false_iff]
    linarith
  · have comparison : angleLt left right = true := by
      simp [angleLt, left_half, right_half]
    simp only [comparison, eq_self, true_iff]
    linarith
  · have comparison : angleLt left right = decide (0 < cross left right) := by
      simp [angleLt, left_half, right_half]
    rw [comparison, decide_eq_true_eq]
    exact same_half 0 π (by linarith) upper_left (by linarith) upper_right (by linarith)

theorem direction_relative (base vector : ℤ × ℤ) :
    direction (relative base vector) = (starRingEnd ℂ) (direction base) * direction vector := by
  apply Complex.ext <;>
    simp only [direction, relative, cross, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im] <;> push_cast <;> ring

theorem relative_ne {base vector : ℤ × ℤ} (base_ne : base ≠ 0) (vector_ne : vector ≠ 0) :
    relative base vector ≠ 0 := by
  intro zero
  have := congrArg direction zero
  rw [direction_relative] at this
  have zero_direction : direction 0 = 0 := Complex.ext (by simp [direction]) (by simp [direction])
  rw [zero_direction] at this
  rcases mul_eq_zero.mp this with conj_zero | vector_zero
  · exact direction_ne base_ne (by simpa using conj_zero)
  · exact direction_ne vector_ne vector_zero

theorem ccwTurn_angle_relative {base vector : ℤ × ℤ} (base_ne : base ≠ 0) (vector_ne : vector ≠ 0) :
    ccwTurn 0 (angle (relative base vector)) = ccwTurn (angle base) (angle vector) := by
  have conj_ne : (starRingEnd ℂ) (direction base) ≠ 0 := by
    simpa using direction_ne base_ne
  have sum := Complex.arg_mul_coe_angle conj_ne (direction_ne vector_ne)
  rw [Complex.arg_conj_coe_angle, ← direction_relative] at sum
  have : ((angle (relative base vector) : ℝ) : Real.Angle) = ((angle vector - angle base : ℝ) :
      Real.Angle) := by
    rw [angle, sum, Real.Angle.coe_sub, angle, angle]; abel
  obtain ⟨winding, eq⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp this
  refine ccwTurn_eq_turn.mpr ⟨-winding, ?_⟩
  rw [neg_zsmul, zsmul_eq_mul]
  linarith

/-- `turnsBefore base` compares counterclockwise turns from `base`. -/
theorem turnsBefore_iff {base left right : ℤ × ℤ} (base_ne : base ≠ 0) (left_ne : left ≠ 0)
    (right_ne : right ≠ 0) :
    turnsBefore base left right = true ↔
      ccwTurn (angle base) (angle left) < ccwTurn (angle base) (angle right) := by
  rw [turnsBefore, angleLt_iff (relative_ne base_ne left_ne) (relative_ne base_ne right_ne),
    ccwTurn_angle_relative base_ne left_ne, ccwTurn_angle_relative base_ne right_ne]

end BellmanForest
