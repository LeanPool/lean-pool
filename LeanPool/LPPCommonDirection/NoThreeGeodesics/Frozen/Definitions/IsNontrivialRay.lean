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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth

/-!
# Is nontrivial ray

Nontrivial `π`, Section 2.1: the ray uses both step types.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- Nontrivial `π`, Section 2.1: the ray uses both step types. -/
def IsNontrivialRay (π : ℕ → Lattice) : Prop :=
  (∃ n : ℕ, π (n + 1) = π n + e₁) ∧
  (∃ n : ℕ, π (n + 1) = π n + e₂)

end LPP.NoThreeGeodesics
