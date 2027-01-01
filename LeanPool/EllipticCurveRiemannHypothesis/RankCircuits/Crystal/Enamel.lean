/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Seal
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Shield

/-! # Billed lines and lacquered plays -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA

open Growth ScaleSeq Square Igneous

variable {E : EC.Env} {p : HPrime}

lemma Billed.lacquer {n t} {a : Line E} (h : Billed n t a)
    (ht : 0 ≤ t) (cheap : fare E n t ≤ sealCost) :
    Lacquer E (play a) := by
  refine ⟨_, (h.clears ht).mono cheap, fun p g => ?_⟩
  standardize with g
  rw [←p.prop.coprime_iff_not_dvd,Nat.card_fun]
  apply Nat.Coprime.mul_right
  · rw [Nat.card_eq_fintype_card (α := EC.Grid _),EC.Grid.card]
    exact (((E.clean_coprime g.1).pow_right _).pow_right _).pow_right _
  · exact E.purge_coprime _ g.1

lemma Gleams.unitAt {a : Line E} (h : Gleams p a) (hp : TestPrime E p) :
    (field E).UnitAt p (play a) :=
  .linv (by rw [←play_mul,h.1.inv_mul,play_one]) (h.integral hp) (h.inv.integral hp)

lemma lacquer_noteLine (a : Note E) : Lacquer E (play (noteLine a)) :=
  (shield_note a).billed.lacquer (by simp) (by trop)

lemma unitAt_noteLine (a : Note E) (hp : TestPrime E p) :
    (field E).UnitAt p (play (noteLine a)) := ((shield_note a).gleams hp).unitAt hp

end OAI.NumberTheory.RankCircuits.Harp

namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA
variable {k : NF} {I J : Obj.{0}} [HFinite I] [HFinite J] {p : HPrime}
  {F : k.mat I I → k.mat J J} {A : k.mat I I}

lemma Clones.unitAt (h : Clones F) (g : k.UnitAt p A) :
    k.UnitAt p (F A) :=
  .linv (by rw [←h.mul,g.1.inv_mul,h.one]) (h.preservesIntegralAt g.2.1)
    (h.preservesIntegralAt g.2.2)

end OAI.NumberTheory.RankCircuits.Square.NF
