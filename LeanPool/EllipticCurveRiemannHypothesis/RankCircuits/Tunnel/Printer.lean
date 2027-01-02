/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Cast
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Deck
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.Pairing
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Near

/-! # Printers: values of actor-indexed data as view points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Square HX Leaf
open scoped Rack

namespace Tunnel
-- Legacy namespace.

end Tunnel

namespace Ramp
/-- The constant `Q 999` viewed in the residue ring of `topS`. -/
@[trop_unfold] def visor : topS.R := topS.res (Q 999)
end Ramp

namespace Leaf
/-- The scale `QS 1010000`. -/
@[trop_unfold] abbrev pressS := QS 1010000
end Leaf

namespace Igneous

variable {E : EC.Env} {B C : NSA.Obj.{0}}

/-- Internal predicates on pairs of packets. -/
abbrev Strokesheet (E : EC.Env) := IPred (Packet E ×ᵢ Packet E)

/-- The relation on pairs of packets where `X` takes equal values. -/
@[internal] def strokesheet (X : Packet E ⟶ᵢ B) : Strokesheet E :=
  ★(fun i => X i.1 = X i.2)

theorem strokesheet_same {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C} (h : hSame X Y) :
    strokesheet X = strokesheet Y := by
  standardize with h
  funext i; exact propext ⟨fun e => h.2 e,fun e => h.1 e⟩

/-- Packet recoding takes X to Y (their partitions match). -/
@[internal] def Sends (p : HPerm (Packet E)) (X : Packet E ⟶ᵢ B) (Y : Packet E ⟶ᵢ C) : Prop :=
  ∀ x y, Y (p x) = Y (p y) ↔ X x = X y

end Igneous

namespace Archive
open Ramp
variable (z : Archive)

/-- Data assigning view points to pigment values and to actor-indexed families, with a mean-square
distance identity and light and dark maps. -/
class Printer where
  /-- The type of pigment values. -/
  pigmentType : NSA.Obj.{0}
  /-- The legal map sending each pigment value to a point of `z.Z`. -/
  value : pigmentType → z.Z.Pt
  legal_value : Legal value
  /-- The legal map sending an actor-indexed family of pigments to a point, with mean-square
  distances. -/
  plant : (Actor z.E ⟶ᵢ pigmentType) → z.Z.Pt
  legal_plant : Legal plant
  d_plant (f g) : (plant f).d (plant g) ^ 2 =
    ravg fun a => (value (f a)).d (value (g a)) ^ 2
  box_plant (f) : (plant f).box visor
  /-- The light pigment map indexed by a strokesheet and an ear. -/
  light : Strokesheet z.E ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  /-- The dark pigment map indexed by a strokesheet and an ear. -/
  dark : Strokesheet z.E ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  /-- The pigment map indexed by a tile and an ear, unchanged under binned ear hits. -/
  beacon : Tile ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  /-- The pigment map indexed by a bit predicate, a tile and an ear. -/
  mask : IPred Bit ⟶ᵢ Tile ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  /-- The pigment map indexed by a tile and an ear, used in the `ignition_eq` invariance. -/
  ignition : Tile ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  light_eq {B C : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (bin : Binned p) (s : Sends p X Y) (ω) :
    light (strokesheet Y) (hitEar p ω) = light (strokesheet X) ω
  dark_eq {B C : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (bin : Binned p) (s : Sends p X Y) (ω) :
    dark (strokesheet Y) (hitEar p ω) = dark (strokesheet X) ω
  beacon_eq {p} (bin : Binned p) (b ω) : beacon b (hitEar p ω) = beacon b ω
  mask_eq {p} (bin : Binned p) (h b ω) : mask h b (hitEar p ω) = mask h b ω
  ignition_eq {p} (bin : Binned p) (s : Sends p (letterbook z.E) (letterbook z.E))
    (b ω) : ignition b (hitEar p ω) = ignition b ω

variable [z.Printer]

/-- Single payload code. -/
abbrev Ink := Printer.pigmentType z

/-- Sharp scene by ink. -/
abbrev Cast := Actor z.E ⟶ᵢ z.Ink

/-- The point of `z.Z` given by the printer's `value` on an ink. -/
def pigment : z.Ink → z.Z.Pt := Printer.value

/-- Actual placement of a cast in the sharp space. -/
def enact : z.Cast → z.Z.Pt := Printer.plant

@[legal] theorem legal_pigment : Legal z.pigment := Printer.legal_value
@[legal] theorem legal_enact : Legal z.enact := Printer.legal_plant

theorem d_enact (f g : z.Cast) : (z.enact f).d (z.enact g) ^ 2 =
    ravg fun a => (z.pigment (f a)).d (z.pigment (g a)) ^ 2 :=
  Printer.d_plant f g

theorem box_enact_one (f : z.Cast) : (z.enact f).box visor :=
  Printer.box_plant f

theorem box_enact (f : z.Cast) : (z.enact f).box (visor + visor) :=
  (z.box_enact_one f).mono (by rtrop)
end Archive
end OAI.NumberTheory.RankCircuits
