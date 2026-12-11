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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ClosedDirection
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionCoordinate
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ClosedDirectionOfUnitCoordinate
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ForwardIncrement
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth

/-!
# Jump cut direction

`Θ_{y,i,q}` in Lemma 7.3, using forward increment versions. `east = true` is `i = 1`; `east =
false` is `i = 2`.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- `Θ_{y,i,q}` in Lemma 7.3, using forward increment versions.
`east = true` is `i = 1`; `east = false` is `i = 2`.
Adjoining zero gives the prescribed empty-supremum value. The clamp makes
the total codomain explicit and does not change this bounded supremum. -/
noncomputable def jumpCutDirection (D : Set Direction)
    (y : Lattice) (east : Bool) (q : ℚ) (ω : WeightEnvironment) :
    ClosedDirection := by
  classical
  let S : Set ℝ :=
    {t | ∃ ζ ∈ D, t = directionCoordinate ζ ∧
      if east then (q : ℝ) < forwardIncrement ζ y (y + e₁) ω
      else forwardIncrement ζ y (y + e₂) ω < (q : ℝ)}
  let t : ℝ := sSup ({0} ∪ S)
  exact closedDirectionOfUnitCoordinate
    ⟨max 0 (min 1 t),
      le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩

end LPP.NoThreeGeodesics
