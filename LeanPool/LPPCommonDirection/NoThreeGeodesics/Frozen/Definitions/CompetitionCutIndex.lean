/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.Busemann.Probability.AtomlessFutureLevelNoTies
import Mathlib.Tactic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PassageTo
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CompetitionTarget
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth

/-!
# Competition cut index

The last north-colored site on relative level `n+1`, in the competition interface of Remark
4.4.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- The last north-colored site on relative level `n+1`, in the competition
interface of Remark 4.4. The north axis is colored north, and the east axis is excluded
from the range. Ties at interior sites are assigned north on every environment. -/
noncomputable def competitionCutIndex (ω : WeightEnvironment)
    (y : Lattice) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k =>
    k = 0 ∨
      passageTo ω (y + e₁) (competitionTarget y (n + 1) k) ≤
        passageTo ω (y + e₂) (competitionTarget y (n + 1) k)).sup id

end LPP.NoThreeGeodesics
