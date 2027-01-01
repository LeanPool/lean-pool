/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Duo
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Degree

/-! # Grading of product flags -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth
open HX HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {V W : C.Obj}
variable {X : V.Flag} {Y : W.Flag} {Z : (V ×ₕ W).Flag}

namespace HX.Obj.Flag.Fits

variable {g : Scale}

theorem prod (p : X.Fits g) (q : Y.Fits g) : (X.prod Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := p.both q
  ⟨_,m,x.prod y⟩

theorem left (p : Z.Fits g) : Z.left.Fits g := p.map (leftMap ..)

theorem right (p : Z.Fits g) : Z.right.Fits g := p.map (rightMap ..)

end HX.Obj.Flag.Fits

namespace Square.Curve.Bundle

variable {t : Roof G} {c : Curve C H t} {V' W' : HPrime → H.Obj}
variable (a : c.Bundle V V') (b : c.Bundle W W')

theorem dy_prod [c.Sound] (p) :
    (a ×ᵥ b).dy p (X.prod Y) = (a.dy p X).prod (b.dy p Y) := by
  by_cases h : p ∈ t.primes
  · ext1; simp [cut_dy _ h,red_prod _ _ h]
  · simp [dy,h]

variable [C.Compact] [c.Graded]

theorem dg_prod (x : X.Fits t.h) (y : Y.Fits t.h) (s : t.Speed := t.fast) :
    (a ×ᵥ b).dg (X.prod Y) s =ₐ[G.res t.h.v] a.dg X s + b.dg Y s := by
  have : Legal V' := a.legal_hot
  have : Legal W' := b.legal_hot
  layer u
  by_cases m : t.h.Mod u
  · rw [← Flag.prod_zero (V:=V) (W:=W),Flag.cut_prod,Flag.cut_prod]
    have d := a.d_prod b (X.cut u) (Y.cut u) s
    have e := a.d_prod b (Flag.cut 0 u) (Flag.cut 0 u) s
    right
    rtrop only [m,t.gaps,d,e]
  · left
    rw [(x.prod y).far m,x.far m,y.far m]
    simp

theorem d_left_right (z) (s : t.Speed := t.fast) :
    (a ×ᵥ b).d z s ≤ₐ[t.h.v]
      a.d ((Hom.inl _ _).preimage z) s + b.d ((Hom.snd _ _).image z) s := by
  have h := (a.arrow_snd b).push_d z s
  rw [← Flag.Duo.left_zero] at h
  have e := a.d_prod b ((Hom.inl _ _).preimage z) ⊥ s
  rw [d_bot _ s] at e
  rtrop only [h,e]

theorem dg_left_right (z : Z.Fits t.h) (s : t.Speed := t.fast) :
    (a ×ᵥ b).dg Z s ≤ₐ[G.res t.h.v] a.dg Z.left s + b.dg Z.right s := by
  have : Legal V' := a.legal_hot
  have : Legal W' := b.legal_hot
  layer u
  by_cases m : t.h.Mod u
  · rw [← Flag.prod_zero (V:=V) (W:=W),Flag.cut_prod,Flag.cut_left,Flag.cut_right]
    have d := a.d_left_right b (Z.cut u) s
    have e := a.d_prod b (Flag.cut 0 u) (Flag.cut 0 u) s
    right
    rtrop only [m,t.gaps,d,e]
  · left
    rw [z.far m,z.left.far m,z.right.far m]
    simp

end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
