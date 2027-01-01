/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FineBooth.Toll
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Witness
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.RichRegion
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Stakes and minimizers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA Growth ScaleSeq Arena Square HX HX.Obj VF

variable {z : Archive}

open Tunnel

theorem penalty_toll {J : NSA.Obj.{3}} {X : J → Slate z} (h : Richly X)
    (b : ∀ j, (X j).box amplitude) :
    Penalty (fun j => toll (X j)) := by
  have f : Penalty (fun j => highCost z (X j)) :=
    Region.penalty_charge (r := fun _ => z.hReg low0_low) (by rich) h
  have t : Penalty (fun j => min (z.main.G.res (Q 10)) (highCost z (X j))) := by rich
  exact t.coarsen (by trop) (fun j => by rtrop only [z.highCost_floor ((b j).fits (by trop))])

/-- The weight `(S.res (Q 2080)) ^ 2`. -/
@[trop_unfold] abbrev weight := (S.res (Q 2080)) ^ 2

/-- The stake of the slate `X` at the point `y` relative to `x`: `toll X + weight * (x.d y) ^ 2`. -/
def stake (x : (V z).Pt) (X : Slate z) (y : (V z).Pt) :=
  toll X + weight * (x.d y) ^ 2

theorem penalty_stake {J : NSA.Obj.{3}} {x y : J → (V z).Pt} {X : J → Slate z}
    (l : Richly x) (u : Richly X) (v : Richly y)
    (b : ∀ j, (X j).box amplitude) :
    Penalty (fun j => stake (x j) (X j) (y j)) := by
  have := penalty_toll u b
  unfold stake
  rich

/-- The slate `X` minimizes the stake at `x`: it is boxed by the amplitude, projects to a point, and
no boxed slate has a smaller stake. -/
def Minimizes (x : (V z).Pt) (X : Slate z) :=
  X.box amplitude ∧ ∃ y, (V z).Projects X y ∧ ∀ Y : Slate z, Y.box amplitude →
    ∀ w, (V z).Projects Y w → stake x X y ≤ stake x Y w

theorem reserve_exists {I : NSA.Obj.{0}} [Testable I] (x : I → (V z).Pt) (l : Legal x) :
    ∃ X : I → Slate z, Legal X ∧ ∀ i, Minimizes (x i) (X i) := by
  obtain ⟨k,lo,hi,fine⟩ := Grain.exists_fine z.main.G (-amplitude) amplitude
    z.main.G.v⁻¹ (ab:=by trop) (p:=by trop)
  have box {X : Slate z} (o : X.On k) : X.box amplitude := by
    have b := o.within; rw [lo,hi] at b; exact b
  obtain ⟨X,g,opt⟩ :=
    (Flag.stocked_on (fun _ : I => z.main.X hiSlot) (fun _ => k)).min
      (fun i X => stake (x i) X.val ((V z).project X.val ((box X.property).fits (by trop)))) (by
        intro J u hu X hX
        exact penalty_stake (by rich) (by rich) (by rich) (fun j => box (X j).property))
  refine ⟨fun i => (X i).val,by legal,fun i =>
    ⟨box (X i).property,_,(V z).projects_project _ ((box (X i).property).fits (by trop)),?_⟩⟩
  intro Y b w p
  let a := z.hReg low0_low
  obtain ⟨r,m⟩ := k.exists_pick_cut Y a.expense
  have wb : Y.Within k.lo k.hi := by rw [lo,hi]; exact b
  refine (opt i ⟨Y.round r,Y.round_on r⟩).trans ?_
  dsimp only
  rw [(V z).project_round (hx:=p.fits) wb r (by trop) fine,p.eq]
  have j : highCost z (Y.round r) ≤ highCost z Y := by
    change a.charge (Y.round r) ≤ a.charge Y
    refine (Region.charge_eq ..).trans_le (LE.le.trans_eq ?_ (Region.charge_eq ..).symm)
    exact wb.round_lift_le r _ m
  exact add_le_add (toll_mono j) le_rfl

end Film
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
