/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Paper.Colour
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-! Theorem 1.2, conditional on Proposition 3.6. -/

@[expose] public section

namespace EN

open Samplers

universe u

/-- The truncated simplex in Section 4.5 satisfies the hypotheses of
Brouwer's fixed-point theorem. -/
theorem Samplers.truncatedSimplex_fixedPoint : TruncatedSimplexFixedPoint.{u} := by
  intro V _ _ η hη hη₁ f
  exact TauCeti.brouwerFixedPoint_compactConvex (truncatedSimplex_compact V hη.le)
    (truncatedSimplex_convex V η) (truncatedSimplex_nonempty V hη₁.le) f

/-- Theorem 1.2 under Proposition 3.6, the graph-theoretic implication. -/
theorem main (h : MainInequality.{u}) : ErdosNesetrilLarge.{u} :=
  Paper.final_argument Samplers.truncatedSimplex_fixedPoint h

end EN
