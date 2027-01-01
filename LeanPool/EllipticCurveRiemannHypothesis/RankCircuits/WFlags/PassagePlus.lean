/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Passage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Passage.Consequences

/-! # Passage plus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj

namespace SQ
open Square Square.Curve
open scoped Square.CastFees

/-- W-moderate raw degree case of transfer; additional to Passage. -/
class PassagePlus : Prop where
  le {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U}
      (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (k.body s x).d U ≤ₐ[k.f.v] (z.slot s x k.base).d U
  ge {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U} (hu : z.Stable s k.Ω U)
      (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (z.slot s x k.base).d U ≤ₐ[k.f.v] (k.body s x).d U

end SQ
end OAI.NumberTheory.RankCircuits
