/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Errand
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Sections

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

abbrev Schema (E : EC.Env) := ISections (fun r : Row => Arm E (rowLevel r))

variable {E : EC.Env}

@[internal] def chartArm (a : Schema E) (r : Row) : Arm E (rowLevel r) :=
  ★(a r)

theorem chartArm_eq (a : Schema E) (r) :
    chartArm a r = evalSec a (by legal) r := by standardize; rfl

/-- Radius of a grid shift on row r, after the schema basis.
Integer center radius (max norm), not divided by side. -/
@[internal] def drift (a : Schema E) (r : Row) (z : GridM E) : ℝˢ :=
  radius (coord (chartArm a r) (chop (rowLevel r) z))
