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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime

/-! # Threshold increase of the lattice weights -/

@[expose] public section

open CurvatureVariance
open scoped NNReal

namespace FPPLattice

/-- The increased weight `τ⁺ = τ + 1{τ ≥ v}` (corridors.tex l.145, lattice.tex l.139). -/
noncomputable def bumpWeight (v : ℝ≥0) (x : ℝ≥0) : ℝ≥0 := x + if v ≤ x then 1 else 0

/-- The increased configuration `ω⁺(e) = ω(e) + 1{ω(e) ≥ v}`; `T⁺ = passageTime (bumpConfig v ω)`.
-/
noncomputable def bumpConfig (v : ℝ≥0) (ω : Config 1) : Config 1 := fun e => bumpWeight v (ω e)

/-- The number of steps of a walk across edges of weight at least `v` (with multiplicity). -/
noncomputable def heavyCount (v : ℝ≥0) (ω : Config 1) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) : ℕ :=
  (γ.darts.filter fun d => decide (v ≤ ω ⟨d.edge, d.edge_mem⟩)).length

end FPPLattice
