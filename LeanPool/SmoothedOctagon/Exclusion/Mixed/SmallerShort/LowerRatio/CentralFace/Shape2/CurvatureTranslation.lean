/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.Shape2.CurvaturePolynomials
import Mathlib.Tactic.Ring -- shake: keep

/-! # Change of coordinates for the curvature polynomial -/

@[expose] public section

namespace SmoothedOctagon

/-- Expand the original curvature polynomial in the shifted box coordinates. -/
theorem lrcPcx_translated (t s : ℝ) :
    lrcPcx (t + 41 / 25) ((1013 * (t + 41 / 25) + 676) / 2340 - s) = lrcPcs t s := by
  change (fun a : ℝ ↦ lrcPcx (t + 41 / 25) a)
    ((1013 * (t + 41 / 25) + 676) / 2340 - s) = _
  conv_lhs =>
    fun
    intro a
    unfold lrcPcx
    ring_nf
  unfold lrcPcs
  ring

end SmoothedOctagon
