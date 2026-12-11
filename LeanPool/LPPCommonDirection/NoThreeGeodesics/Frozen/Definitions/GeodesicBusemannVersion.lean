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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.FiniteTargetDifference

/-!
# Geodesic Busemann version

A version of `A_π` in `eq:Api`, defined on every environment and ray.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- A version of `A_π` in `eq:Api`, defined on every environment and ray.
It takes the finite-target limit when that limit exists, and zero otherwise.
On the domain of `geodesicBusemann`, it equals `A[ω, π]`. -/
noncomputable def geodesicBusemannVersion
    (ω : WeightEnvironment) (π : ℕ → Lattice) : LatticeField := by
  classical
  exact fun x y =>
    if ∃ a : ℝ,
        Tendsto (finiteTargetDifference ω π x y) atTop (𝓝 a) then
      limUnder atTop (finiteTargetDifference ω π x y)
    else 0

end LPP.NoThreeGeodesics
