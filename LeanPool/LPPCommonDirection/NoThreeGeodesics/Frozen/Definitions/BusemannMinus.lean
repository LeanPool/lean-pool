/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess

/-!
# Busemann minus

`B^{ξ-}(ω)`, Theorem 3.5: the minus branch, defined on every environment.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory

namespace LPP.NoThreeGeodesics

/-- `B^{ξ-}(ω)`, Theorem 3.5: the minus branch, defined on every environment. -/
abbrev busemannMinus {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) := P.minus

/-- Notation for the left Busemann branch of a process at a direction. -/
scoped notation "B⁻[" P "," ξ "]" => busemannMinus P ξ

end LPP.NoThreeGeodesics
