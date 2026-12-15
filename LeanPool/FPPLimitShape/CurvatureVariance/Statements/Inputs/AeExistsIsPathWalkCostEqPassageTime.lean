/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.LatticeGraph
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Providers.AeExistsIsPathWalkCostEqPassageTime

/-!
# `CurvatureVariance.ae_exists_isPath_walkCost_eq_passageTime`

A result the paper cites, stated with Mathlib and the definitions of this directory only, and proved
in this library: its proof is `CurvatureVariance.Providers.ae_exists_isPath_walkCost_eq_passageTime`
applied to its binders.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- **[ADH, Proposition 4.4]** (cited in Section `sec:prelim`), in the combined form of parts 1
and 2: if `F(0) < p_c`, then almost surely, for all `u, v ∈ ℤ^d`, a geodesic from `u` to `v`
exists, a simple path whose passage time is `T(u, v)`. -/
theorem ae_exists_isPath_walkCost_eq_passageTime {m : ℕ} (hm : 1 ≤ m) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (h0 : F {0} < ENNReal.ofReal (bondCriticalProb m))
    (P : Measure (Config m)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∀ᵐ ω ∂P, ∀ u v : Vertex m, ∃ γ : (latticeGraph m).Walk u v,
      γ.IsPath ∧ walkCost ω γ = passageTime ω u v :=
  by exact CurvatureVariance.Providers.ae_exists_isPath_walkCost_eq_passageTime hm F h0 P hP

end CurvatureVariance
