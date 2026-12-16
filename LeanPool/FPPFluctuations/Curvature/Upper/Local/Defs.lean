/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime

/-! The least nonnegative shortfall in the global free-cost bound (pl:1010–1014). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped ENNReal

/-- The shortfall `J_n` of (u:global): the least `J ≥ 0` making (u:global) hold for all pairs of
sites (relative to `o`) with `−H ≤ r₁ ≤ r₂ ≤ H`; valued in `ℝ≥0∞`. -/
noncomputable def upperLocalShortfall (μ : PtNorm 1) (σ : ℤ) (n t Q w p c ε H : ℝ) (o : Vertex 1)
    (ω : Config 1) : ℝ≥0∞ :=
  ⨆ (q₁ : Vertex 1) (q₂ : Vertex 1)
    (_ : -H ≤ upperAdaptedR σ n t (q₁ - o) ∧ upperAdaptedR σ n t (q₁ - o) ≤
      upperAdaptedR σ n t (q₂ - o) ∧ upperAdaptedR σ n t (q₂ - o) ≤ H),
    ENNReal.ofReal (c * |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)| -
      ε * (|upperAdaptedY σ n t w (q₁ - o)| + |upperAdaptedY σ n t w (q₂ - o)|) -
      ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) / Q)

end FPPCurvature
