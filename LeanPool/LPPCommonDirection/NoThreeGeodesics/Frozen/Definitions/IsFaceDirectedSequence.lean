/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ForwardWeightSigma
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OrderedPassage
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorm
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.NormalizedLatticePoint
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GFace

/-!
# Is face directed sequence

A `𝒰_ξ`-directed target sequence, Section 2.1 and `eq:buslim`: its norm diverges and every
normalized cluster point belongs to `𝒰_ξ`.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- A `𝒰_ξ`-directed target sequence, Section 2.1 and `eq:buslim`:
its norm diverges and every normalized cluster point belongs to `𝒰_ξ`.
The index need not equal the target's antidiagonal level. -/
def IsFaceDirectedSequence (g : DifferentiableShape) (ξ : Direction)
    (v : ℕ → Lattice) : Prop :=
  Tendsto (fun n => latticeNorm (v n)) atTop atTop ∧
    ∀ η : ℝ × ℝ,
      MapClusterPt η atTop (fun n => normalizedLatticePoint (v n)) →
      η ∈ quadrantInclusion '' (Subtype.val '' 𝒰[g, ξ])

end LPP.NoThreeGeodesics
