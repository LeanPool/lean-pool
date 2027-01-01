/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: new station extension. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Dense.Grid
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.ViewCompact

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Pages
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Pocket
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Compact

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Solvent

/-! # Penalty height and second-level reduction for a station -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

/-- Remaining station properties. -/
structure Anchorage (z : Factory) : Prop where
  solvent : z.Solvent
  pocket : z.G.Pocket

/-- Station for downstream use. -/
structure Station extends Factory where
  anchor : Anchorage toFactory
  /-- The grid action on the sheets of the station's factory. -/
  grid : GridAction toFactory.toSheets

instance Station.pocket (z : Station) : z.G.Pocket := z.anchor.pocket
instance Station.compact (z : Station) : z.C.Compact :=
  { toFullStock := z.anchor.solvent.stock }

instance Station.box (z : Station) (g : NSA.Scale) [Fact (g < z.G)] :
    Arena.BoxCompact (z.C.views g) :=
  { toBoxStock := z.C.view_stock Fact.out }

example (z : Station) : z.G.Pocket := inferInstance
example (z : Station) : z.C.Compact := inferInstance

instance Station.warm (z : Station) : z.H.Wealth := z.anchor.solvent.warm

namespace Station
open NSA

@[rich] theorem penalty_height (z : Station) {I : NSA.Obj.{3}}
    {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} :
    Petit A → Richly U → Penalty (fun i => z.height (U i)) :=
  z.anchor.solvent.height

@[rich] theorem rich_red₂ (z : Station) {I : NSA.Obj.{3}}
    {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} {p : I → HPrime} :
    Petit A → Richly U → Petit p → Richly (fun i => z.red₂ (p i) (U i)) :=
  z.anchor.solvent.red₂

end Station
end OAI.NumberTheory.RankCircuits.Square
