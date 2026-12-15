/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale

/-! # Bounds for the road coordinate transformation -/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.CommonPointExistsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem s_pos' (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt' (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  push_cast at h
  exact h

theorem abCoord_zero (g : RoadGeometry f) (y : Plane) :
    abCoord g y 0 = (g.frame y 0 - (g.s : ℝ) * g.frame y 1) / (1 - (g.s : ℝ) ^ 2) := rfl

theorem abCoord_one (g : RoadGeometry f) (y : Plane) :
    abCoord g y 1 = (g.frame y 1 - (g.s : ℝ) * g.frame y 0) / (1 - (g.s : ℝ) ^ 2) := rfl

/-- The frame coordinates of the direction `A`. -/
theorem frame_directionA (g : RoadGeometry f) : g.frame (directionA g) = ![1, (g.s : ℝ)] := by
  ext i
  fin_cases i <;> simp [directionA, frameV, frameW]

/-- The frame coordinates of the direction `B`. -/
theorem frame_directionB (g : RoadGeometry f) : g.frame (directionB g) = ![(g.s : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [directionB, frameV, frameW]

theorem one_sub_sq_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  have := s_pos' g
  have := s_lt' g
  nlinarith

/-- The first frame coordinate in terms of the `(A, B)` coordinates. -/
theorem frame_apply_zero (g : RoadGeometry f) (y : Plane) :
    g.frame y 0 = abCoord g y 0 + (g.s : ℝ) * abCoord g y 1 := by
  have := (one_sub_sq_pos g).ne'
  rw [abCoord_zero, abCoord_one]
  field_simp
  ring

/-- The second frame coordinate in terms of the `(A, B)` coordinates. -/
theorem frame_apply_one (g : RoadGeometry f) (y : Plane) :
    g.frame y 1 = (g.s : ℝ) * abCoord g y 0 + abCoord g y 1 := by
  have := (one_sub_sq_pos g).ne'
  rw [abCoord_zero, abCoord_one]
  field_simp
  ring

/-- The `(A, B)` coordinates of a vector are at most `4/3` times its oblique norm. -/
theorem abCoord_le (g : RoadGeometry f) (w : Plane) (i : Fin 2) :
    |abCoord g w i| ≤ 4 / 3 * ‖g.frame w‖ := by
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have hden := one_sub_sq_pos g
  have h0 : |g.frame w 0| ≤ ‖g.frame w‖ := by simpa using norm_le_pi_norm (g.frame w) 0
  have h1 : |g.frame w 1| ≤ ‖g.frame w‖ := by simpa using norm_le_pi_norm (g.frame w) 1
  set m := ‖g.frame w‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  rw [abs_le] at h0 h1
  have hkey : 0 ≤ m * (1 + g.s) * (1 / 3 - 4 * g.s / 3) := by
    apply mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [abCoord_zero, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hs0.le, mul_le_mul_of_nonneg_left
      h1.2 hs0.le]
  · rw [abCoord_one, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h0.1 hs0.le, mul_le_mul_of_nonneg_left
      h0.2 hs0.le]

end AhlbergHoffman.Strict.Improvement.CommonPointExistsAux
