/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Rotor.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Kite.Pencil
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Stage.CRT
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Koszul pencils -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

open Book Book.Label Tariff

/-- From an adelic pair. -/
theorem pencil {a b : C.Line} {D T : Tariff C.k}
    (d : S.Fund D) (t : S.Spare T)
    (pa : C.Sign D a) (pb : C.Sign D b)
    (na : C.Bright a) (nb : C.Bright b)
    (both : ∀ i, (D - T).Covers (a i) (b i)) :
    S.base.tag.Pencil (C.play S.s a).hom (C.play S.s b).hom (S.fee D) := by
  rw [← S.adel_zero]
  have m := d.modest
  have sa := pa.soft m
  have sb := pb.soft m
  constructor
  · exact Iso.bijective _
  · rw [play_hom S.live sa na, play_hom S.live sb nb]
    exact (comm_listen S.live sa sb).eq
  rw [play_hom S.live sa na, play_hom S.live sb nb]
  refine ⟨S.label (0-D),S.label D,S.modest_zero.drop m d.nn,
    by simpa using m.drop m d.nn, ?_,?_,?_⟩
  · refine Arrow.pair (Arrow.neg ?_) ?_
    · exact Sign.transfer (S.modest_zero.sub m) S.modest_zero (by simpa)
    · exact Sign.transfer (S.modest_zero.sub m) S.modest_zero (by simpa)
  · refine Arrow.copair ?_ ?_
    · exact Sign.transfer S.modest_zero m (by simpa)
    · exact Sign.transfer S.modest_zero m (by simpa)
  refine m.detect (hurdle C.k + 2*D.deg) ?_ ?_
  · rw [add_div,mul_div_assoc]
    change S.r.Mod (_ + 2 * S.amount D)
    trop -triggers only [S.hurdle_tiny,m.amount]
  intro F f deep
  have h := fun i => koszul t.nn f.nn deep (na i) (nb i) (pa i) (pb i) (both i)
  rw [show F-D = 0-(D-F) by abel] at h
  obtain ⟨x,y,eq,px,py⟩ : ∃ x y : C.Line,
      a*x+b*y=1 ∧ C.Sign (0-(D-F)+(T+toll)) x ∧ C.Sign (0-(D-F)+(T+toll)) y := by
    standardize with h
    choose x y e p q using h
    exact ⟨x,y,funext e,p,q⟩
  have v := t.add S.spare_toll
  have i := m.sub f.modest
  have sx := px.soft ((S.modest_zero.sub i).add v.modest)
  have sy := py.soft ((S.modest_zero.sub i).add v.modest)
  apply Ticket.Factor.le
  refine ⟨(C.listen S.s x).pair (C.listen S.s y),?_,?_⟩
  · exact Arrow.pair (a:=S.label (D-F)) (b:=S.label 0) (c:=S.label 0)
      (px.send i S.modest_zero v) (py.send i S.modest_zero v)
  intro o z hz
  refine ⟨by simp [send], ?_⟩
  have e := congrArg (C.listen S.s) eq
  rw [listen_one S.live,listen_add S.live (sa.mul sx) (sb.mul sy),
    listen_mul S.live sa sx,listen_mul S.live sb sy] at e
  have pointwise : C.listen S.s a (C.listen S.s x z) + C.listen S.s b (C.listen S.s y z) = z :=
    ((Hom.add_apply ..).trans
      (congrArg₂ (· + ·) (Hom.mul_apply ..) (Hom.mul_apply ..))).symm.trans
      ((congrArg (fun g : S.V.End => g z) e).trans (Hom.one_apply z))
  have pair := Hom.pair_apply (C.listen S.s x) (C.listen S.s y) z
  simp only [cut,send,Hom.copair_apply]
  refine Eq.trans ?_ (pointwise.trans (Hom.id_apply z).symm)
  exact congrArg₂ (fun u v => C.listen S.s a u + C.listen S.s b v)
    ((congrArg El.fst pair).trans (El.fst_pair ..)) ((congrArg El.snd pair).trans (El.snd_pair ..))

end OAI.NumberTheory.RankCircuits.MW.Rotor
