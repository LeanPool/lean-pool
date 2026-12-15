/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField

/-!
# Finite target difference

Finite-target differences for `A_π`, equation `eq:Api`.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- Finite-target differences for `A_π`, equation `eq:Api`.
The value is zero until the target is reachable from both sites. -/
noncomputable def finiteTargetDifference
    (ω : WeightEnvironment) (π : ℕ → Lattice)
    (x y : Lattice) (n : ℕ) : ℝ := by
  classical
  exact if x ≤ π n ∧ y ≤ π n then
    lastPassage ω x (natDisplacement x (π n)) -
      lastPassage ω y (natDisplacement y (π n))
  else 0

end LPP.NoThreeGeodesics
