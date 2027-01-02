/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Toll.Basis

/-! # Bank degrees of joined and moved flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees

namespace SQ.Fixture

variable {z : Station} (k : Fixture z)
variable {s : Slot}

lemma bank_join {F B : (z.X s).Flag} (hf : F.box 1) (hb : B.box 1)
    {x ma} (p : 0 < x) (a : x ≤ 1) {c : ℝˢ} (l : 0 ≤ c)
    (f : -c ≤ₐ[z.u.v] (k.bank s).dg F)
    (b : -c ≤ₐ[z.u.v] (k.bank s).dg B) :
    -(2*c) ≤ₐ[z.u.v] (k.bank s).dg (F.scale x ma + B) := by
  have g := (k.bank s).dg_add ((hf.scale x ma).fits (by trop)) (hb.fits (by trop))
  rw [dg_scale] at g
  xrtrop only [g, f,b,p,a,l,z.gaps]

lemma bank_move {F : (z.X s).Flag} (hf : F.box 2)
    (g : (z.X s).Aut) {c : ℝˢ} (bud : (k.bank s).Budget z.u (k.bank s) g.hom c) :
    (k.bank s).dg F ≤ₐ[z.u.v] (k.bank s).dg (g.move F) + 4*c := by
  xrtrop only [(k.bank s).dg_auto g hf (by norm_num), bud.pole,z.gaps]

end SQ.Fixture
end OAI.NumberTheory.RankCircuits
