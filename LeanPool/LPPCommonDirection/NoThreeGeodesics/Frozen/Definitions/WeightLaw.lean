/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.EnvironmentLaw

/-!
# Weight law

`ℙ`, Section 2.1: the law of independent, identically distributed vertex weights with common
distribution `μ`.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory

namespace LPP.NoThreeGeodesics

/-- `ℙ`, Section 2.1: the law of independent, identically distributed
vertex weights with common distribution `μ`. -/
noncomputable abbrev weightLaw (μ : Measure ℝ) := environmentLaw μ

end LPP.NoThreeGeodesics
