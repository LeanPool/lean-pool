/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField

/-!
# Cocycle span

`S_n(B₁,B₂)`, equation `eq:Sn`: the difference between the two cocycles along the east axis,
minus their difference along the north axis.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- `S_n(B₁,B₂)`, equation `eq:Sn`: the difference between the two cocycles
along the east axis, minus their difference along the north axis. -/
def cocycleSpan (B₁ B₂ : LatticeField) (n : ℕ) : ℝ :=
  (B₁ (0, 0) ((n : ℤ), 0) - B₂ (0, 0) ((n : ℤ), 0)) +
    (B₂ (0, 0) (0, (n : ℤ)) - B₁ (0, 0) (0, (n : ℤ)))

end LPP.NoThreeGeodesics
