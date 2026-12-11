/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.RealGeodesicCocycles
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment

/-!
# Geodesic Busemann event

An event of probability one for constructing `A_π` in `eq:Api`, assuming an absolute moment of
order greater than two.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory LPPStatements LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- An event of probability one for constructing `A_π` in `eq:Api`,
assuming an absolute moment of order greater than two. This event is defined
separately from the common process event `Ω₁` of Theorem 3.5(g). -/
noncomputable def geodesicBusemannEvent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2) : Set WeightEnvironment :=
  Classical.choose (exists_full_event_unique_real_geodesic_cocycle μ hμ hmoment)

end LPP.NoThreeGeodesics
