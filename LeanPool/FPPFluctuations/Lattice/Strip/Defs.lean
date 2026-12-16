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

/-! The edge set, walks, passage time and weight restriction of an integer strip. -/

@[expose] public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- The edges of the integer strip `[a, b] × ℤ` with the vertical edges on its two faces omitted
(lattice.tex l.103–105, intrinsic.tex l.176, regularity.tex l.176): both endpoints have first
coordinate in `[a, b]`, and the edge does not lie on the face line `{a} × ℤ` or `{b} × ℤ`. -/
def stripEdgeSet (a b : ℤ) : Set (Edge 1) :=
  {e | (∀ x ∈ (e : Sym2 (Vertex 1)), a ≤ x.1 ∧ x.1 ≤ b) ∧
    ¬ ∃ c ∈ ({a, b} : Set ℤ), ∀ x ∈ (e : Sym2 (Vertex 1)), x.1 = c}

/-- A lattice walk is a walk of the strip `[a, b] × ℤ` if all its edges are strip edges. -/
def IsStripWalk (a b : ℤ) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : Prop :=
  ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b

/-- The strip passage time `d(u, v)` in `[a, b] × ℤ` (face vertical edges omitted): the infimum of
the costs of the strip walks from `u` to `v`, and `⊤` if there is none. For `a + 2 ≤ b`, any two
strip vertices are joined by a strip walk. The empty walk joins every vertex to itself. -/
noncomputable def stripTime (a b : ℤ) (ω : Config 1) (u v : Vertex 1) : ℝ≥0∞ :=
  ⨅ (p : (latticeGraph 1).Walk u v) (_ : IsStripWalk a b p), (walkCost ω p : ℝ≥0∞)

/-- The weights of the strip edges (the strip field). -/
def stripRestrict (a b : ℤ) (ω : Config 1) : stripEdgeSet a b → ℝ≥0 := fun e => ω e

/-- A vertex lies in the strip `[a, b] × ℤ`. -/
def InStrip (a b : ℤ) (x : Vertex 1) : Prop := a ≤ x.1 ∧ x.1 ≤ b

end FPPLattice
