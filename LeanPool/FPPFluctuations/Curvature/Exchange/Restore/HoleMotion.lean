/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import Mathlib.Tactic.Linarith

/-! Accounting for the option's two possible displacements inside the removed hole. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem restore_boolShift_height (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1)
    (L d : ℕ) (i y : ℤ) (e : Bool) (hW : 0 < scaleW μ r t) :
    |scaledY μ t O r (cutSite L i (y - boolShift d e)) -
      scaledY μ t O r (cutSite L i y)| ≤ d / scaleW μ r t := by
  rw [compact_scaledY_sub, abs_div, abs_of_pos hW]
  apply div_le_div_of_nonneg_right _ hW.le
  cases e <;> simp [boolShift, lineOffset, cutSite, vtx, Pi.sub_apply]

/-- Add the ordinary pieces' motion bounds across the two transitions of an option. The bounds
also apply when there is no displacement at either transition. -/
theorem restore_option_hole_height (μ : PtNorm 1) (t r : ℝ) (O : Vertex 1)
    {L d m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ) (x z : Vertex 1)
    (hW : 0 < scaleW μ r t) (A B C : ℝ) :
    let Y := scaledY μ t O r
    |Y (cutSite L i W.y₁) - Y x| ≤ A →
    |Y (cutSite L ((i : ℤ) + 1) W.y₂) - Y (cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ B →
    |Y z - Y (cutSite L ((i : ℤ) + 1) (W.y₂ - boolShift d κ.dispNext))| ≤ C →
    |Y z - Y x| ≤ A + B + C + 2 * (d / scaleW μ r t) := by
  intro Y ha hb hc
  have hd := restore_boolShift_height μ t r O L d i W.y₁ κ.dispCut hW
  have he := restore_boolShift_height μ t r O L d ((i : ℤ) + 1) W.y₂ κ.dispNext hW
  let a := cutSite L i W.y₁
  let b := cutSite L i (W.y₁ - boolShift d κ.dispCut)
  let c := cutSite L ((i : ℤ) + 1) W.y₂
  let e := cutSite L ((i : ℤ) + 1) (W.y₂ - boolShift d κ.dispNext)
  calc
    |Y z - Y x| ≤ |Y z - Y e| + |Y e - Y x| := abs_sub_le _ _ _
    _ ≤ |Y z - Y e| + (|Y e - Y c| + |Y c - Y x|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ ≤ |Y z - Y e| + (|Y e - Y c| + (|Y c - Y b| + |Y b - Y x|)) :=
      add_le_add_right (add_le_add_right (abs_sub_le _ _ _) _) _
    _ ≤ |Y z - Y e| + (|Y e - Y c| + (|Y c - Y b| + (|Y b - Y a| + |Y a - Y x|))) :=
      add_le_add_right (add_le_add_right (add_le_add_right (abs_sub_le _ _ _) _) _) _
    _ ≤ _ := by
      change |Y b - Y a| ≤ d / scaleW μ r t at hd
      change |Y e - Y c| ≤ d / scaleW μ r t at he
      change |Y a - Y x| ≤ A at ha
      change |Y c - Y b| ≤ B at hb
      change |Y z - Y e| ≤ C at hc
      linarith only [ha, hb, hc, hd, he]

end FPPCurvature
