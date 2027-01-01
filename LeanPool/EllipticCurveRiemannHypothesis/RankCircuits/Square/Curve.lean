/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Yard.Graded
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Yard.Pi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.WC
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Modify.Pi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Modify.Grade

/-! # Curves in the square -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)

/-- Station work curve. -/
abbrev curve : Curve z.C z.H z.roof := z.yard.modified

example : z.curve.Graded := inferInstance
example : z.curve.IsFree := inferInstance
example : z.curve.HasPi := inferInstance

end Station
end OAI.NumberTheory.RankCircuits.Square
