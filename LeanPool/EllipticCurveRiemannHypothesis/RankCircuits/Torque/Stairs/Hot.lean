/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Thin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Track
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Stats
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Tail
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Cold

/-! # Suffix subobjects on the Y side -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station) (s : Slot) (p : HPrime) (m : Mode)

/-- The kernel of the Y-side residue map at the slot thinned by `r`. -/
def suffixY (r : ℝˢ) : (z.Y s p m).Sub := (z.resY s (s.thin r) p m).ker

@[legal] lemma legal_suffixY : Legal z.suffixY := by unfold suffixY; legal

end Station
end OAI.NumberTheory.RankCircuits.Square
