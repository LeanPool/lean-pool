/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.SupNorm
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.OpenGraph
import LeanPool.FPPLimitShape.CurvatureVariance.Providers.MeasureReachableSphereLe

/-!
# `CurvatureVariance.measure_reachable_sphere_le`

A result the paper cites, stated with Mathlib and the definitions of this directory only, and proved
in this library: its proof is `CurvatureVariance.Providers.measure_reachable_sphere_le` applied to
its binders.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- **[Duminil-Copin and Tassion, Theorem 1.1(1)]** (the decay below `p_c` behind Kesten's estimate
under `F(0) < p_c`): for bond percolation on `ℤ^d`, `d ≥ 2`, and
`p < p_c`, there is `c = c(p) > 0` such that `P_p[0 ↔ ∂Λ_n] ≤ e^{−cn}` for every `n ≥ 1`. -/
theorem measure_reachable_sphere_le {m : ℕ} (hm : 1 ≤ m) (p : unitInterval)
    (hp : (p : ℝ) < bondCriticalProb m) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      setBernoulli (Set.univ : Set (Edge m)) p
          {S | ∃ x : Vertex m, supNorm x = n ∧ (openGraph m S).Reachable 0 x} ≤
        ENNReal.ofReal (Real.exp (-(c * n))) :=
  by exact CurvatureVariance.Providers.measure_reachable_sphere_le hm p hp

end CurvatureVariance
