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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.AntidiagonalLevel
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.JumpDirections
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SelectedCocycleGeodesic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BranchField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.HasTie
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.FieldGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.FaceDirectedGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.HasAtMostTwo
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.AxisRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LeftmostGeodesic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RightmostGeodesic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.AllExtremalGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SemiInfiniteGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BusemannMinus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BusemannPlus

/-!
# Multiplicity conclusions

The four conclusions on `Ω₃` in Theorem 4.2, in the paper's order.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- The four conclusions on `Ω₃` in Theorem 4.2, in the paper's order.
The sign of the Busemann branch and the choice at path ties are independent. -/
def MultiplicityConclusions
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment) : Prop :=
  -- Theorem 4.2(a): both branches have no ties at jumps and each has one ray per root.
  (∀ ξ ∈ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω),
    (∀ (plus : Bool) (x : Lattice),
      ¬HasTie (branchField P ξ plus ω) x) ∧
    (∀ (u : Lattice) (plus : Bool),
      selectedCocycleGeodesic (branchField P ξ plus ω) true u =
        selectedCocycleGeodesic (branchField P ξ plus ω) false u ∧
      fieldGeodesics ω (branchField P ξ plus ω) u =
        {selectedCocycleGeodesic (branchField P ξ plus ω) false u})) ∧
  -- Theorem 4.2(b): all ties at a continuity direction have the same level.
  (∀ ξ : Direction,
    ξ ∉ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω) →
    ∀ x y : Lattice,
      HasTie (B⁻[P, ξ] ω) x → HasTie (B⁻[P, ξ] ω) y →
      antidiagonalLevel x = antidiagonalLevel y) ∧
  -- Theorem 4.2(c): the face-directed set is exactly the two selected extremes.
  (∀ (ξ : Direction) (u : Lattice),
    faceDirectedGeodesics ω g ξ u =
      {leftmostGeodesic P ω ξ u, rightmostGeodesic P ω ξ u} ∧
    HasAtMostTwo (faceDirectedGeodesics ω g ξ u)) ∧
  -- Theorem 4.2(d): these selected rays and the two axes exhaust all ordinary rays.
  (∀ u : Lattice,
    𝒢[ω,u] =
      {axisRay u false, axisRay u true} ∪ allExtremalGeodesics P ω u)

end LPP.NoThreeGeodesics
