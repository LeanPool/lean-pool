/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Listen
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Wheel.Sale
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Turntables -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

open Assembly VF
open scoped Square.CastFees
namespace Hi
variable {z : Archive} (C : Course z)

/-- The constant `QS 36000001`. -/
@[trop_unfold] abbrev film := QS 36000001

theorem marked {F x} (p : z.High.Projects F x)
    {cost} (i : (chart C).Insert amplitude F film cost) :
    C.Marked x cost := by
  obtain ⟨Y,b,u,d,_⟩ := i
  rw [fee] at u
  have f : Y.Fits gS := ⟨_,by trop,b⟩
  refine ⟨Y,_,z.High.projects_project Y f,b,u,?_⟩
  · have a := Hi.d (z.High.projects_project Y f) (project_mark C p)
    rw [Rotor.B] at d
    rtrop

end Hi

open Hi

theorem turntable (z : Archive) : Turntable z where
  rough C x J h a := by
    obtain ⟨F,p,b,e⟩ := h
    apply marked C p
    have i := Palette.insert_rough (cap C) (anchor C p b e a)
      (g:=film) (by trop) (by trop)
    rw [Palette.bill, show (chart C).ρ = 1 from rfl,one_mul] at i
    rw [show Fintype.card (Dot z.E) = z.E.r from Fintype.card_fin _] at i
    exact i
  sharp C Y fit q dia x h n a := by
    obtain ⟨F,p,b,e⟩ := h
    obtain ⟨Z,l,zp⟩ := lit C fit
    apply marked C p
    have t : F.nd (Z q) ≺ 1 := by rtrop [Hi.d p (zp q).1]
    have i := l.insert (fun v => (zp v).2) (g:=film) (by trop) (by trop)
      dia (anchor C p b e a) t
    rw [show (chart C).ρ = 1 from rfl,one_mul] at i
    exact i

end OAI.NumberTheory.RankCircuits.MW.Breeze
