/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Bond
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FineBooth.Stock
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Placement of courses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St HX.Obj

variable {g : Scale} {z : Archive} {s : Slot}

variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

namespace Course
variable (C : Course z)

/-- The pilot of the course's landing at the high slot of the main object. -/
def place := z.main.pilot hiSlot C.landing

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem high_eq_brand : C.high = z.High.act C.place * C.brand := by
  rw [high,atSlot,packet,board,
    C.landing_pm.clearance.pilot_mul C.admits_base.belt (by trop),
    Arena.Obj.act_mul]; rfl

end Course

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
private theorem Oiled.move (i : (z.main.X hiSlot).Aut)
    (a : ∀ {X}, X.Fits gS →
       highCost z (i.move X) =ₐ[z.main.G.res gS.v] highCost z X)
    {x cost} (h : Oiled x cost) : Oiled (z.High.act i x) cost := by
  obtain ⟨X,y,p,b,f,d⟩ := h
  refine ⟨i.move X,z.High.act i y,?_,?_,?_,?_⟩
  · as_aux_lemma => exact p.act i
  · as_aux_lemma => exact b.move i
  · rtrop only [a p.fits,f]
  · rwa [Arena.Obj.Iso.d]

omit [z.Ukulele] [z.Printer] [z.Airtime] [z.Weld] [z.RichHarp] in
theorem Course.Marked.oiled {C : Course z} {x cost} (h : C.Marked x cost) :
    Oiled (C.high x) cost := by
  rw [C.high_eq_brand,Arena.Obj.Iso.mul_apply]
  exact Oiled.move C.place C.landing_cost h

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
