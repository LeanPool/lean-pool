/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Mill
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Good
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Bounded

/-! # Dimension of images of fine zones -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Mill
open OAI.NumberTheory.RankCircuits NSA Growth

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable {z : Input} (m : Mill z)
variable {a b : z.Reg} {x : z.Ore a} {f : z.Map a b}

/-- Fee upper bounds on all good worlds (through negligible error)
give an exact rank upper bound, by Oracle evaluation.
See also `le_dim_image` (lower). -/
theorem dim_image_le (hx : z.Fine x) {c : z.G.R}
    (h : ∀ w, z.Good w → z.feeMap x f w ≤ₐ[z.G.v] c.val) :
    ((m.ingot x).image f).dim ≤ c := by
  have hh := z.eval_le Oracle.master (z.feeMap_bounded x f) h
  rtrop only [hh,m.fee_ingot hx f]

theorem le_dim_image (hx : z.Fine x) {c : z.G.R}
    (h : ∀ w, z.Good w → c.val ≤ₐ[z.G.v] z.feeMap x f w) :
    c ≤ ((m.ingot x).image f).dim := by
  have hh := z.le_eval Oracle.master (z.feeMap_bounded x f) h
  rtrop only [hh,m.fee_ingot hx f]

end OAI.NumberTheory.EllipticRank.FQ.Mill
