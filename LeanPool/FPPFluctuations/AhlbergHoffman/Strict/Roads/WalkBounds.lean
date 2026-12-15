/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Tracking

/-! # Displacement bounds for every vertex of a finite walk

Each edge has Euclidean length one;
the operator norm of the oblique frame bounds its length in that frame.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem norm_toPlane_sub_le_length {u v : ℤ × ℤ} (path : grid.Walk u v) :
    ∀ x ∈ path.support, ‖toPlane x - toPlane u‖ ≤ path.length := by
  induction path with
  | nil =>
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst x
    simp only [sub_self, norm_zero, SimpleGraph.Walk.length_nil, Nat.cast_zero, le_refl]
  | @cons u v w huv path ih =>
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [sub_self, norm_zero]
      positivity
    · have ht : toPlane x - toPlane u = (toPlane x - toPlane v) + (toPlane v - toPlane u) :=
      by module
      rw [ht]
      calc
        _ ≤ ‖toPlane x - toPlane v‖ + ‖toPlane v - toPlane u‖ := norm_add_le _ _
        _ ≤ (path.length : ℝ) + 1 := add_le_add (ih x hx) (norm_toPlane_sub_of_adj huv).le
        _ = _ := by simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]

theorem frame_sub_le_length (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    {u v : ℤ × ℤ} (path : grid.Walk u v) {x : ℤ × ℤ} (hx : x ∈ path.support) :
    ‖frame (toPlane x - toPlane u)‖ ≤ ‖frame.toContinuousLinearMap‖ * path.length :=
  (frame.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_toPlane_sub_le_length path x hx) (norm_nonneg _))

theorem short_detour_tracking (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    {u v x y : ℤ × ℤ} (baseline : grid.Walk u v) (hx : x ∈ baseline.support)
    (detour : grid.Walk x y) (hlen : detour.length ≤ 9)
    {z : ℤ × ℤ} (hz : z ∈ detour.support) :
    ‖frame (toPlane z - toPlane u)‖ ≤ ‖frame.toContinuousLinearMap‖ * (baseline.length + 9) := by
  have he : frame (toPlane z - toPlane u) =
      frame (toPlane z - toPlane x) + frame (toPlane x - toPlane u) := by
    rw [← map_add]
    congr 1
    module
  rw [he]
  calc
    _ ≤ ‖frame (toPlane z - toPlane x)‖ + ‖frame (toPlane x - toPlane u)‖ := norm_add_le _ _
    _ ≤ ‖frame.toContinuousLinearMap‖ * detour.length +
        ‖frame.toContinuousLinearMap‖ * baseline.length :=
      add_le_add (frame_sub_le_length frame detour hz) (frame_sub_le_length frame baseline hx)
    _ ≤ ‖frame.toContinuousLinearMap‖ * 9 +
        ‖frame.toContinuousLinearMap‖ * baseline.length := add_le_add
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) (norm_nonneg _)) le_rfl
    _ = _ := by ring

end AhlbergHoffman.Strict.Roads
