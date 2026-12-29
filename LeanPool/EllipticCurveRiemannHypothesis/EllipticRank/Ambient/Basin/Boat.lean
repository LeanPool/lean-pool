/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Basin.Basin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Plates
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX Filter
abbrev Chassis.Bit (z : Chassis) (o : Obs z.G) := z.H.Pin o z.w

structure Pixel (z : Chassis) (p : HPrime) (o : Obs z.G) where
  cell : z.Cell p
  color : z.Bit o → z.yarn cell
  earth (x) : color x ∈ₗ z.earth

structure Buoyant (z : Chassis) where
  master (p : HPrime) : z.H.Zone z.w
  hot {p} (X : z.soil p) : z.H.Zone z.w
  hotPair {p} (X : z.ground p) : z.H.Zone (Knobs.prod z.w z.w)
  legal_master : Legal master
  legal_hot : Legal (@hot)
  legal_hotPair : Legal (@hotPair)
  germ (p o) : Filter (Pixel z p o)

attribute [legal] Buoyant.legal_master Buoyant.legal_hot Buoyant.legal_hotPair

/-- Plates plus hot realization data (including a color test).
At the contract, only part of the printing has to be meaningful;
`hoist` specifies which fields are to be kept in the conclusion. -/
structure Boat extends Plates true where
  keelData : Buoyant toChassis

namespace Boat
variable (z : Boat)

abbrev master := z.keelData.master
abbrev hot {p} := @Buoyant.hot _ z.keelData p
abbrev hotPair {p} := @Buoyant.hotPair _ z.keelData p

@[legal] theorem legal_master : Legal z.master := z.keelData.legal_master
@[legal] theorem legal_hot : Legal (@hot z) := z.keelData.legal_hot
@[legal] theorem legal_hotPair : Legal (@hotPair z) := z.keelData.legal_hotPair

def Sample (p o) := Pixel z.toChassis p o

abbrev Sample.cell {z : Boat} {p o} (ω : z.Sample p o) := Pixel.cell ω
abbrev Sample.color {z : Boat} {p o} (ω : z.Sample p o) :
    z.Bit o → z.yarn ω.cell := Pixel.color ω

abbrev germ (p o) : Filter (z.Sample p o) := z.keelData.germ p o

lemma color_earth {p o} (ω : z.Sample p o) (x) : ω.color x ∈ₗ z.earth :=
  Pixel.earth ω x

end Boat
end OAI.NumberTheory.RankCircuits.Square
