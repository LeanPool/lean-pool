/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.IndexLaw
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Motor
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Roll

/-! # Plans and their operations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Forge
open scoped OAI.NumberTheory.EllipticRank.FQ
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

/-- The model of the lab's motor. -/
abbrev Lab.model (L : Lab z) := L.motor.model

/-- Common engine tickets. -/
abbrev Plan (a : z.sig.Wire) := Card (stock z) (socket a)

namespace Plan

/-- The empty plan on the wire `a`, with bottom guard and zero expression. -/
def nil (a : z.sig.Wire) : Plan a :=
  ⟨⊥,0,(stock z).ok_bot,(stock z).good_zero⟩

/-- The image of the plan `E` along `f`. -/
def map (E : Plan a) (f : z.sig.Arr a b) : Plan b :=
  (Lab.cold z).motor.image E f

/-- The plan `E` cut down to the kernel of `f`. -/
def ker (E : Plan a) (f : z.sig.Arr a b) : Plan a :=
  (Lab.cold z).motor.cutBy E f

/-- The product plan of `E` and `F`. -/
def pair (E : Plan a) (F : Plan b) : Plan (prod a b) :=
  (Lab.cold z).motor.product E F

/-- The plan of sums `x + y` over the pair of `E` and `F`. -/
def either (E F : Plan a) := (E.pair F).map (add a)
/-- The plan of the first coordinate over the pairs of `E` and `F` with equal coordinates. -/
def both (E F : Plan a) := ((E.pair F).ker (sub a)).map (fst a a)

/-- The plan `E` moved forward by the tick `d`. -/
def run (E : Plan a) (d : Tick z.G) : Plan a := E.move d.mod

/-- The kernel plan of `E` for the tick `d`. -/
def lost (E : Plan a) (d : Tick z.G) : Plan a :=
  (Lab.cold z).motor.kernel E d

/-- The plan `E.both (H.either ((E.either H).lost d))` with `H` the plan `F` moved back by `d`. -/
def pre (E : Plan a) (d : Tick z.G) (F : Plan a) :=
  let H : Plan a := F.move d.neg_mod
  E.both (H.either ((E.either H).lost d))

end Plan

namespace Lab

variable (L : Lab z)

/-- The zone of the plan `E` in the lab `L`. -/
def zone (L : Lab z) {a : z.sig.Wire} (E : Plan a) : L.model.Zone a := L.motor.zone E

@[legal] theorem legal_zone : Legal (@zone z L) := L.motor.legal_zone

theorem present {I : Obj} [Testable I] {a : I → z.sig.Wire}
    {U : ∀ i, L.model.Zone (a i)} (h : Legal U) :
    ∃ E : ∀ i, Plan (a i), Legal E ∧ U = fun i => L.zone (E i) :=
  L.motor.present_zone h

theorem rep (U : L.model.Zone a) : ∃ E, U = L.zone E :=
  L.motor.rep_zone U

variable (E : Plan a)

theorem length_eq :
    (L.zone E).dim = L.cost (E.full (seeAll a)) - L.cost E.g := rfl

@[simp] theorem zone_map (f : z.sig.Arr a b) :
    L.zone (E.map f) = (L.zone E).image f :=
  (L.motor.image_zone E f).symm

@[simp] theorem zone_ker (f : z.sig.Arr a b) :
    L.zone (E.ker f) = (L.zone E).ker f :=
  (L.motor.ker_zone E f).symm

@[simp] theorem zone_pair (F : Plan b) :
    L.zone (E.pair F) = (L.zone E).prod (L.zone F) :=
  (L.motor.prod_zone E F).symm

@[simp] theorem zone_either (F : Plan a) :
    L.zone (E.either F) = L.zone E ⊔ L.zone F := by
  rw [Plan.either,zone_map,zone_pair]; rfl

@[simp] theorem zone_both (F : Plan a) :
    L.zone (E.both F) = L.zone E ⊓ L.zone F := by
  rw [Plan.both,zone_map,zone_ker,zone_pair]; rfl

variable (d : Tick z.G)

@[simp] theorem zone_run :
    L.zone (E.run d) = (L.zone E).roll (z.G.res d.val) := by
  rw [Motor.roll_eq_push]; exact (d.push_zone (H:=L.motor) E).symm

@[simp] theorem zone_lost :
    L.zone (E.lost d) = d.ker (L.zone E) :=
  (d.ker_zone (H:=L.motor) E).symm

@[simp] theorem zone_pre (F : Plan a) :
    L.zone (E.pre d F) = (L.zone E).rollPre (z.G.res d.val) (L.zone F) := by
  rw [Motor.pre_eq_pull]
  let H : Plan a := F.move d.neg_mod
  have e : d.push (L.zone H) = L.zone F := d.push_back (H:=L.motor) F
  rw [← e,d.pull_push]
  simp [Plan.pre,H]

@[simp] theorem zone_nil : L.zone (Plan.nil a) = ⊥ := by
  apply bot_unique
  intro o x h
  obtain ⟨i,_,_,rfl⟩ := L.motor.mem_zone (E := Plan.nil a) |>.mp h
  simp [Plan.nil]

end Lab

section
variable {I : Obj.{0}} [z.G.Small I] {w : I → z.sig.Wire}

/-- The product plan of the family of plans `E` on the product wire. -/
def planPi (E : ∀ i, Plan (w i)) (hw : Legal w) (he : Legal E) : Plan (pi w) :=
  (Lab.cold z).motor.stack E hw he

@[simp] theorem Lab.zone_planPi (L : Lab z) (E : ∀ i, Plan (w i)) (hw he) :
    L.zone (planPi E hw he) = L.model.piZone (fun i => L.zone (E i)) :=
  (L.motor.pi_zone E hw he).symm

end

@[legal] theorem legal_planPi : Legal (@planPi z) := (Lab.cold z).motor.legal_stack

namespace Plan

@[legal] theorem legal_nil : Legal (@nil z) := by unfold nil; legal
@[legal] theorem legal_map : Legal (@map z) := by unfold map; legal
@[legal] theorem legal_ker : Legal (@ker z) := by unfold ker; legal
@[legal] theorem legal_pair : Legal (@pair z) := by unfold pair; legal
@[legal] theorem legal_either : Legal (@either z) := by unfold either; legal
@[legal] theorem legal_both : Legal (@both z) := by unfold both; legal
@[legal] theorem legal_run : Legal (@run z) := by unfold run; legal
@[legal] theorem legal_lost : Legal (@lost z) := by unfold lost; legal
@[legal] theorem legal_pre : Legal (@pre z) := by unfold pre; legal

end Plan
end OAI.NumberTheory.EllipticRank.Forge
