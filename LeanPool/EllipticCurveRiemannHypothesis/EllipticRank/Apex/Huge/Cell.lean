/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Huge.Jump
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Cell

/-! # Target of a good cell -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

open scoped Classical in
/-- The target for the sector of the good cell `x`, with center `x.center` and width `x.width
e.toEnv 0`. -/
def targetCell {x : Cell e.d} (hx : GoodCell e.toEnv x) :
    Target e (cellSector e.toEnv x) where
  c := x.center
  w := x.width e.toEnv 0
  eq := hx.sector e.valid
  far := hx.center_far e.valid
  bounded := hx.center_bdd e.valid
  range := hx.width_range e.valid

end Huge
end OAI.NumberTheory.EllipticRank.Apex
