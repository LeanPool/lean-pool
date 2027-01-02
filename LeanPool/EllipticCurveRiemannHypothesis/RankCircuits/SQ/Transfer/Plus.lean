/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Score

/-! # Two-sided bounds for plus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

variable {z : Station}

open scoped Classical in
theorem plus_le (k : Setup z) {s : Slot} (hs : k.Sail s)
    {x} (hx : k.f.Mod x) {U}
    (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (k.body s x).d U ≤ₐ[k.f.v] (z.slot s x k.base).d U := by
  have roof := (hs.body_roof x U).mpr (by xtrop only [ha])
  xrtrop only [(hs.body_change roof).2,rents k s U,priced k s U,hs.read_lower hx ha]

open scoped Classical in
theorem plus_ge (k : Setup z) {s : Slot} (hs : k.Sail s)
    {x} (_hx : k.f.Mod x) {U} (hu : z.Stable s k.Ω U)
    (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (z.slot s x k.base).d U ≤ₐ[k.f.v] (k.body s x).d U := by
  have roof := (hs.body_roof x U).mpr (by xtrop only [ha])
  xtrop only [(hs.body_change roof).1, hs.cost_strong (hu.weaken (by xtrop only)),
    hu.split.hl'_eq hs.on (by xtrop only [hs])]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
