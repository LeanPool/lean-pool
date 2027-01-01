/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Cool

/-! # Short exponentials -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Igneous

theorem shortExp {x : ℝˢ} (h : |x| ≤ 1) : gS.Mod (hexp x) := by
  have : |hexp x| ≤ 3 := by
    standardize with h
    cash [Real.abs_exp_sub_one_le h]
  trop

end OAI.NumberTheory.RankCircuits.Dynamo
