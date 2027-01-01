/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! The closed conic hull and its lineality in the real parameter space. -/

open scoped NNReal

namespace Dugue

variable {d : ℕ}

/-- Closure of the finite nonnegative real linear combinations. -/
def closedCone (S : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  closure (Submodule.span ℝ≥0 S : Set (Fin d → ℝ))

/-- The vectors whose entire real line belongs to the closed cone. -/
def lineality (S : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {q | q ∈ closedCone S ∧ -q ∈ closedCone S}

end Dugue
