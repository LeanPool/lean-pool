/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Bill
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Rate
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.Stability

/-! # Smallness of the base volume -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

open scoped Classical in
/-- The single-cut transfer theorems (proved separately). -/
class Passage : Prop where
  forward {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U}
      (ha : k.f.Mod (min ((k.body s x).d U : ℝˢ) 0)) :
    ((k.body s x).d U ≤ₐ[k.f.v] (z.slot s x k.base).d U) ∧
      z.Stable s k.f U
  strong {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U} (hu : z.Stable s k.Ω U)
      (ha : k.f.Mod ((z.slot s x k.base).d U)) :
    (k.body s x).d U =ₐ[k.f.v] (z.slot s x k.base).d U

namespace Setup

variable {z : Station} (k : Setup z) {s : Slot} {x : ℝˢ}

variable (hs : s.Good k.f) (hx : k.f.Mod x)
include hs hx

open scoped Classical in
theorem mod_base_vol : k.f.Mod (z.slot s x k.base).vol := by
  have m : s.Mod z.u := by trop
  have y : z.u.Mod x := by trop
  trop [k.base_vol_upper m y,k.base_vol_lower (s := s) (by trop) y]

end Setup

end OAI.NumberTheory.RankCircuits.SQ
