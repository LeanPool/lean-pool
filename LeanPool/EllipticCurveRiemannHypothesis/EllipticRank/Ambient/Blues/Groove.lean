/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Blues.Wash
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Offers.Headliner
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Groove -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open DeskTheory
namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)
  {B : P.Shape} (x : P.Ore B)

lemma groove {k g s u v A}
    (m : Projects x (F.lot k) g)
    (stamp : (Flyer.single P.toScenery s u v A).Print (P.item k).sku P.tix)
    (cover : P.Curtained)
    {d} (ready : P.Attends x d) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      F.belt A (F.dye x ((F.spool (.inl 0)).comp g)) ∈ F.wash d s := by
  intro j
  obtain ⟨i,r,h,y,b⟩ := F.active m stamp cover j
  let l := Flyer.single P.toScenery s u v A
  convert (P.shade s).carry y.flicker ((ready i).comp (fun a => l.flicker (r a))) using 1
  funext t
  simp only [dye,belt,Pi.sub_apply,b]
  exact (y.linear 0 (fun _ n => ite_eq_right n) _).symm

end Production.Panel
end OAI.NumberTheory.EllipticRank.Casting
