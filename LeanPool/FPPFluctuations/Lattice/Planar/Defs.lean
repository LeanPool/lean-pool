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
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime

/-! Vertices, rectangles, connected sets and Monge kernels for lattice planarity. -/

@[expose] public section

namespace FPPLattice

open CurvatureVariance

/-- The second coordinate of a planar vertex (`Vertex 1 = ℤ × (Fin 1 → ℤ)`). -/
def vtxY (x : Vertex 1) : ℤ := x.2 0

/-- A set of vertices is connected by lattice walks inside it. -/
def IsWalkConnected (K : Set (Vertex 1)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ p : (latticeGraph 1).Walk x y, ∀ z ∈ p.support, z ∈ K

/-- The closed lattice rectangle `[a₁, a₂] × [b₁, b₂]`. -/
def InRect (a₁ a₂ b₁ b₂ : ℤ) (x : Vertex 1) : Prop :=
  a₁ ≤ x.1 ∧ x.1 ≤ a₂ ∧ b₁ ≤ vtxY x ∧ vtxY x ≤ b₂

/-- Two vertex sets are adjacent: some lattice edge joins them. -/
def IsAdjSets (K L : Set (Vertex 1)) : Prop :=
  ∃ x ∈ K, ∃ y ∈ L, (latticeGraph 1).Adj x y

/-- A kernel `K : α → β → ℝ` on two linear orders has the Monge (submodularity) property. -/
def IsMonge {α β : Type*} [LinearOrder α] [LinearOrder β] (K : α → β → ℝ) : Prop :=
  ∀ x₁ x₂ : α, ∀ y₁ y₂ : β, x₁ < x₂ → y₁ < y₂ → K x₁ y₁ + K x₂ y₂ ≤ K x₁ y₂ + K x₂ y₁

end FPPLattice
