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

/-!
# Directional target

A deterministic northeast target sequence in direction `ξ`, used to construct the
forward-measurable version in Theorem 3.4.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- A deterministic northeast target sequence in direction `ξ`, used to
construct the forward-measurable version in Theorem 3.4. Its use in the construction
does not restrict the target sequences in that theorem. -/
noncomputable def directionalTarget
    (u : Lattice) (ξ : Direction) (n : ℕ) : Lattice :=
  u + ((⌊(n : ℝ) * (ξ.val.1 : ℝ)⌋ : ℤ),
    (⌊(n : ℝ) * (ξ.val.2 : ℝ)⌋ : ℤ))

end LPP.NoThreeGeodesics
