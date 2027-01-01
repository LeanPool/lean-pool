/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Basin.Basin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Plates
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Boats, chassis and pixels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX Filter
/-- The type `z.H.Pin o z.w` of bits of the chassis `z` at the observation `o`. -/
abbrev Chassis.Bit (z : Chassis) (o : Obs z.G) := z.H.Pin o z.w

/-- A pixel of the chassis `z` at `p` and `o`: a cell, a coloring of the bits by vectors of that
cell, valued in `z.earth`. -/
structure Pixel (z : Chassis) (p : HPrime) (o : Obs z.G) where
  /-- The cell of the chassis at `p` to which this pixel belongs. -/
  cell : z.Cell p
  /-- The assignment to each bit at `o` of a vector in `z.yarn cell`. -/
  color : z.Bit o → z.yarn cell
  earth (x) : color x ∈ₗ z.earth

/-- The keel data of a chassis: master and hot zones, hot-pair zones, with legality, and a filter of
pixels at each `p` and `o`. -/
structure Buoyant (z : Chassis) where
  /-- The master zone over `z.w` for each `p`. -/
  master (p : HPrime) : z.H.Zone z.w
  /-- The hot zone over `z.w` for each element `X` of `z.soil p`. -/
  hot {p} (X : z.soil p) : z.H.Zone z.w
  /-- The hot-pair zone over the product `Knobs.prod z.w z.w` for each `X` in `z.ground p`. -/
  hotPair {p} (X : z.ground p) : z.H.Zone (Knobs.prod z.w z.w)
  legal_master : Legal master
  legal_hot : Legal (@hot)
  legal_hotPair : Legal (@hotPair)
  /-- The filter on pixels of the chassis at each `p` and `o`. -/
  germ (p o) : Filter (Pixel z p o)

attribute [legal] Buoyant.legal_master Buoyant.legal_hot Buoyant.legal_hotPair

/-- Plates plus hot realization data (including a color test).
At the contract, only part of the printing has to be meaningful;
`hoist` specifies which fields are to be kept in the conclusion. -/
structure Boat extends Plates true where
  /-- The keel data, a `Buoyant` structure, on the underlying chassis of the boat. -/
  keelData : Buoyant toChassis

namespace Boat
variable (z : Boat)

/-- The master zone function of the keel data of the boat `z`. -/
abbrev master := z.keelData.master
/-- The hot zone function of the keel data of the boat `z`. -/
abbrev hot {p} := @Buoyant.hot _ z.keelData p
/-- The hot-pair zone function of the keel data of the boat `z`. -/
abbrev hotPair {p} := @Buoyant.hotPair _ z.keelData p

@[legal] theorem legal_master : Legal z.master := z.keelData.legal_master
@[legal] theorem legal_hot : Legal (@hot z) := z.keelData.legal_hot
@[legal] theorem legal_hotPair : Legal (@hotPair z) := z.keelData.legal_hotPair

/-- The type `Pixel z.toChassis p o` of samples of the boat `z`. -/
def Sample (p o) := Pixel z.toChassis p o

/-- The cell of the sample `ω`, namely `Pixel.cell ω`. -/
abbrev Sample.cell {z : Boat} {p o} (ω : z.Sample p o) := Pixel.cell ω
/-- The coloring of the bits by vectors of the cell of the sample `ω`, namely `Pixel.color ω`. -/
abbrev Sample.color {z : Boat} {p o} (ω : z.Sample p o) :
    z.Bit o → z.yarn ω.cell := Pixel.color ω

/-- The filter on samples `z.Sample p o` given by the keel data of `z`. -/
abbrev germ (p o) : Filter (z.Sample p o) := z.keelData.germ p o

lemma color_earth {p o} (ω : z.Sample p o) (x) : ω.color x ∈ₗ z.earth :=
  Pixel.earth ω x

end Boat
end OAI.NumberTheory.RankCircuits.Square
