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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ShapeGradient
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ShiftEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BusemannPlus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth

/-!
# Birkhoff event

The event of Birkhoff convergence in `eq:erg`, at every lattice shift.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- The event of Birkhoff convergence in `eq:erg`, at every lattice shift.
This event is shift invariant and is separate from the sign-equality event `Ω₁'`. -/
def birkhoffEvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction) :
    Set WeightEnvironment :=
  P.event ∩
    {ω | ∀ (z : Lattice) (ζ : Direction), ζ ∈ D →
      ∀ e : Lattice, e = e₁ ∨ e = e₂ →
        Tendsto
          (fun n : ℕ =>
            B⁺[P, ζ] (shiftEnvironment z ω) (0, 0) ((n : ℤ) • e) /
              (n : ℝ))
          atTop
          (𝓝 ((shapeGradient g ζ) ((e.1 : ℝ), (e.2 : ℝ))))}

end LPP.NoThreeGeodesics
