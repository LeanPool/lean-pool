/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometry of the rounded cut projections used in the original-sample attachments. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Rounding a projection along the tilt line changes scaled height by at most half a lattice
spacing divided by the transverse scale. -/
theorem hit_layer_projection_height (μ : PtNorm 1) (t r : ℝ) (L : ℕ)
    (O v : Vertex 1) (c : ℤ) (hW : 0 < scaleW μ r t) :
    let y := round ((v.2 0 : ℝ) + t * (((c * L : ℤ) : ℝ) - v.1))
    |scaledY μ t O r (cutSite L c y) - scaledY μ t O r v| ≤ (1 / 2) / scaleW μ r t := by
  dsimp only
  rw [scaledY, scaledY, ← sub_div, abs_div, abs_of_pos hW]
  apply div_le_div_of_nonneg_right _ hW.le
  let x := (v.2 0 : ℝ) + t * (((c * L : ℤ) : ℝ) - v.1)
  have he : lineOffset t 0 (cutSite L c (round x) - O) - lineOffset t 0 (v - O) =
      (round x : ℝ) - x := by
    simp only [x, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, sub_zero,
    cutSite, vtx]
    ring
  rw [he, abs_sub_comm]
  exact abs_sub_round x

/-- If a marked site is between the two layer faces, either face is at most one layer away in
scaled time. The rounded faces inherit its height bound up to the rounding unit. -/
theorem hit_layer_face_bounds (μ : PtNorm 1) (t r : ℝ) (L : ℕ) (O v : Vertex 1) (i : ℤ)
    (hr : 0 < r) (hW : 1 ≤ scaleW μ r t)
    (hleft : i * L ≤ v.1) (hright : v.1 ≤ (i + 1) * L)
    (c : ℤ) (hc : c = i ∨ c = i + 1) :
    let y := round ((v.2 0 : ℝ) + t * (((c * L : ℤ) : ℝ) - v.1))
    |scaledU O r (cutSite L c y) - scaledU O r v| ≤ (L : ℝ) / r ∧
    |scaledY μ t O r (cutSite L c y)| ≤ |scaledY μ t O r v| + 1 := by
  dsimp only
  constructor
  · have hlo : (i : ℝ) * L ≤ (v.1 : ℝ) := by exact_mod_cast hleft
    have hhi : (v.1 : ℝ) ≤ ((i : ℝ) + 1) * L := by exact_mod_cast hright
    simp only [scaledU, cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← sub_div,
      abs_div, abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    rw [abs_le]
    rcases hc with rfl | rfl
    · constructor <;> linarith only [hlo, hhi, Nat.cast_nonneg (α := ℝ) L]
    · push_cast
      constructor <;> linarith only [hlo, hhi, Nat.cast_nonneg (α := ℝ) L]
  · have hW' : 0 < scaleW μ r t := by linarith only [hW]
    have h := hit_layer_projection_height μ t r L O v c hW'
    have h₁ : (1 / 2) / scaleW μ r t ≤ 1 :=
      (div_le_iff₀ hW').mpr (by linarith only [hW])
    have hf := abs_sub_le
      (scaledY μ t O r (cutSite L c (round ((v.2 0 : ℝ) + t * (((c * L : ℤ) : ℝ) - v.1)))))
      (scaledY μ t O r v) 0
    simp only [sub_zero] at hf
    linarith only [hf, h.trans h₁]

end FPPCurvature
