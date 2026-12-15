/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannEvent

/-!
# Geodesic Busemann environment

Environments in the probability-one event on which `A_π` in `eq:Api` exists for every geodesic
that escapes in both coordinates.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory LPPStatements

namespace LPP.NoThreeGeodesics

/-- Environments in the probability-one event on which `A_π` in
`eq:Api` exists for every geodesic that escapes in both coordinates. -/
abbrev GeodesicBusemannEnvironment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2) :=
  {ω : WeightEnvironment // ω ∈ geodesicBusemannEvent μ hμ hmoment}

end LPP.NoThreeGeodesics
