/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Transit
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Weave.Settled
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor

/-! # Settled bounds and strong degree estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj

namespace SQ.Setup
open Square Square.Curve
open scoped Square.CastFees

variable {z : Station} (k : Setup z) {s : Slot} {x : ℝˢ}
variable (hs : s.Good k.f) (hx : k.f.Mod x)
variable {F : (z.X s).Flag} (hf : F.Fits k.f)
include hs hx hf

lemma settled (cost : k.f.Mod ((k.body s x).dg F)) :
    z.Settled s k.f F := by
  have m : k.f.Mod (z.X s).dim := by rw [z.dim_X (by trop)]; rtrop
  have go := (k.ceiling_body le_rfl hs hx).pass_leak hf cost m
  exact ⟨fun t => go _ fun _ c => Sub.leAt_eye.mp ((k.body_stable hs hx c).split t),
    fun a p => go _ fun _ c => Sub.leAt_eye.mp ((k.body_stable hs hx c).scalar a p)⟩

lemma dg_strong {q : Scale} (lo : k.Ω < q) (hi : q ≤ z.G)
    (st : z.Settled s q F)
    (cost : k.f.Mod ((z.slot s x k.base).dg F)) :
    (k.body s x).dg F =ₐ[k.f.v] (z.slot s x k.base).dg F := by
  refine k.dg_via_stable hs hx hf lo hi (fun _ go => ?_) cost
  exact ⟨fun t => Sub.leAt_eye.mpr (go _ (st.pieced t)),
    fun a p => Sub.leAt_eye.mpr (go _ (st.scalar a (by trop)))⟩

end SQ.Setup
end OAI.NumberTheory.RankCircuits
