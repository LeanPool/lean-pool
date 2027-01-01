/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Frequency
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Residue

/-! # Seal depth window -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA

open ScaleSeq Growth

/-- Prime-local coupon accuracy (p-adic digits). -/
def sealDepth := hnceil (100 * wickRatio^2 * pencilWidth)

@[trop_trigger hnatCast]
lemma sealDepth_window :
    100 * wickRatio^2 * pencilWidth ≤ sealDepth ∧
    (sealDepth : ℝˢ) ≤ 101 * wickRatio^2 * pencilWidth := by
  unfold sealDepth
  xrtrop +cash

/-- Prime-local coupon price ceiling (not divided by n). -/
@[trop_unfold] def sealCost :=
  pencilWidth * wickRatio * hsqrt wickRatio * Q 2000

end OAI.NumberTheory.RankCircuits.Igneous
