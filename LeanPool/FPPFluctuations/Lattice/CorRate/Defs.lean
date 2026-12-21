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
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! Free lower-deviation rates along lattice rays, in the corridor chart normalization. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Negative log probability of a fast passage at length `n + 1`, normalized by distance. -/
noncomputable def corRateTerm (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ) (n : ℕ) : EReal :=
  -ENNReal.log (P {ω | (passageTime ω 0 ((n + 1) • z.val) : ℝ) ≤
    (n + 1 : ℝ) * (μ.val (point z.val) - a * corRadius k z.val)}) /
    (((n + 1 : ℝ) * corRadius k z.val : ℝ) : EReal)

/-- Infimum of the normalized fast-passage costs over the available integer lengths. -/
noncomputable def corRate (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ) : EReal :=
  ⨅ n : ℕ, corRateTerm P μ k z a n

end FPPLattice
