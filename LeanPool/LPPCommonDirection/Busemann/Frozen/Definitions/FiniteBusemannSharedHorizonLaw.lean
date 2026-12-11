/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.EnvironmentLaw
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.UniformOrigin

/-!
# Finite Busemann shared horizon law

The product law pairs the environment with one horizon shared by all array coordinates.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory

namespace LPP.Busemann

/-- The product law pairs the environment with one horizon shared by all array coordinates. -/
noncomputable def finiteBusemannSharedHorizonLaw (μ : Measure ℝ)
    (n : ℕ) :
    Measure (Environment × Fin (n + 1)) :=
  uniformOriginProduct (environmentLaw μ) n

end LPP.Busemann
