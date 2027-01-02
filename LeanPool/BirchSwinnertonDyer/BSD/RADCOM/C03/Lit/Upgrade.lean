/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Coords

/-! # Upgrading over existing core instances

Bundle the data to add a higher instance with lower instances
preserved definitionally. Use with `letI` (or local instance
attribute, making sure to mark its definition
`@[instance_reducible]`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Data of a `Here` upgrade over `Core`. -/
structure HereData (W : Coh) where
  /-- The chosen place of `W` for each rational place. -/
  places : RP → W.Place
  weight (r) : (places r).weight = 1
  extended (r) : (places r).Extended
  coprime {r q} : r ≠ q → (places r).Coprime (places q)

/-- The `Here` instance assembled from bundled place data. -/
@[instance_reducible]
def HereData.here {W : Coh} [W.Core] (d : W.HereData) : W.Here where
  places := d.places
  weight := d.weight
  extended := d.extended
  coprime := d.coprime

/-- The `Zonal` instance assembled from a zone kit. -/
@[instance_reducible]
def ZoneKit.zonal {W : Coh} [W.Here] (k : W.ZoneKit) : W.Zonal where
  kit := k

/-- Data of a `Coords` upgrade over `Here`. -/
structure AddCoords (W : Coh) [W.Here] where
  /-- The zone projector kit added over the `Here` structure. -/
  kit : W.ZoneKit
  /-- The linear structure on `W` over `KB`. -/
  linear : W.Linear KB
  /-- The literal structure on `W` over the full ground. -/
  lit : W.Lit ⊤
  agrees : @Lit.Agrees W kit.zonal linear lit

/-- The `Coords` instance assembled from additional coordinate data. -/
@[instance_reducible]
def AddCoords.coords {W : Coh} [W.Here] (d : W.AddCoords) : W.Coords where
  toZonal := d.kit.zonal
  toLinear := d.linear
  coords := d.lit
  agrees := d.agrees

/-- Data of a `Coords` upgrade over `Core`. -/
structure CoordsData (W : Coh) [W.Core] where
  /-- The `Here` upgrade data over the core structure. -/
  here : W.HereData
  /-- The further coordinate data over the upgraded `Here` structure. -/
  more : @AddCoords W here.here

/-- The `Coords` instance assembled from full coordinate data. -/
@[instance_reducible]
def CoordsData.coords {W : Coh} [W.Core] (d : W.CoordsData) : W.Coords :=
  let := d.here.here
  d.more.coords

end OAI.NumberTheory.BSD.RADCOM.Coh
