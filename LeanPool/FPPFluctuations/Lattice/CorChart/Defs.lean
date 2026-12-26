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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost

/-! Integer charts and physical edge restrictions for corridors.tex, lines 558–570. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Longitudinal integer coordinate after the strip shear. -/
def corColumn (k : ℤ) (x : Vertex 1) : ℤ := x.1 + k * x.2 0

/-- Lattice vertex with sheared column `l` and transverse coordinate `j`. -/
def corVtx (k l j : ℤ) : Vertex 1 := vtx (l - k * j) j

/-- The sheared column of the vertex is between the two strip boundaries. -/
def corInStrip (k a b : ℤ) (x : Vertex 1) : Prop :=
  a ≤ corColumn k x ∧ corColumn k x ≤ b

/-- Edges lying in the strip with edges along either boundary removed. -/
def corStripEdges (k a b : ℤ) : Set (Edge 1) :=
  {e | (∀ x ∈ (e : Sym2 (Vertex 1)), corInStrip k a b x) ∧
    ¬ ∃ l ∈ ({a,b} : Set ℤ), ∀ x ∈ (e : Sym2 (Vertex 1)), corColumn k x = l}

/-- Every dart of the walk uses an edge in `A`. -/
def corWalkIn (A : Set (Edge 1)) {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) : Prop :=
  ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ A

/-- Infimum of walk costs using only the edges in `A`. -/
noncomputable def corTimeIn (A : Set (Edge 1)) (ω : Config 1) (x y : Vertex 1) : ℝ≥0∞ :=
  ⨅ (p : (latticeGraph 1).Walk x y) (_ : corWalkIn A p), (walkCost ω p : ℝ≥0∞)

/-- Passage time restricted to the sheared strip. -/
noncomputable def corTime (k a b : ℤ) (ω : Config 1) (x y : Vertex 1) : ℝ≥0∞ :=
  corTimeIn (corStripEdges k a b) ω x y

/-- Maximum of the absolute sheared column and transverse coordinates. -/
def corRadius (k : ℤ) (z : Vertex 1) : ℕ :=
  max (corColumn k z).natAbs (z.2 0).natAbs

/-- Lattice box of sheared radius `r` about `x`. -/
def corBox (k : ℤ) (x : Vertex 1) (r : ℕ) : Set (Vertex 1) :=
  {y | corRadius k (y - x) ≤ r}

/-- The edge set induced by the vertices of `B`. -/
def corInternalEdges (B : Set (Vertex 1)) : Set (Edge 1) :=
  {e | ∀ x ∈ (e : Sym2 (Vertex 1)), x ∈ B}

/-- Norm cost of a unit transverse displacement along a fixed sheared column. -/
noncomputable def corVertical (μ : PtNorm 1) (k : ℤ) : ℝ :=
  μ.val (point (corVtx k 0 1))

/-- Sheared maximum norm of a point with real coordinates. -/
noncomputable def corPointRadius (k : ℤ) (x : Pt 1) : ℝ :=
  max |x.fst + (k : ℝ) * x.snd 0| |x.snd 0|

/-- Vertices lying within sheared distance `h` of the segment from the origin to `z`. -/
def corTube (k : ℤ) (z : Vertex 1) (h : ℝ) : Set (Vertex 1) :=
  {u | ∃ t ∈ Icc (0 : ℝ) 1, corPointRadius k (point u - t • point z) ≤ h}

/-- Event that the specified endpoints admit a simple path of cost at most `s` using edges in
`A`. -/
def corCheapPath (A : Set (Edge 1)) (u v : Vertex 1) (s : ℝ) : Set (Config 1) :=
  {ω | ∃ γ : (latticeGraph 1).Walk u v, γ.IsPath ∧ corWalkIn A γ ∧ (walkCost ω γ : ℝ) ≤ s}

/-- Event that two simple paths in the prescribed box meet the paired cost and separation
bounds. -/
def corCheapPair (μ : PtNorm 1) (A : Set (Edge 1)) (B : Set (Vertex 1))
    (saving : ℝ) : Set (Config 1) :=
  {ω | ∃ (u v u' v' : B) (γ : (latticeGraph 1).Walk u.val v.val)
      (γ' : (latticeGraph 1).Walk u'.val v'.val),
      γ.IsPath ∧ γ'.IsPath ∧ corWalkIn A γ ∧ corWalkIn A γ' ∧
      List.Disjoint γ.edges γ'.edges ∧
      (walkCost ω γ : ℝ) ≤ μ.val (point (v.val - u.val)) - saving ∧
      (walkCost ω γ' : ℝ) ≤ μ.val (point (v'.val - u'.val)) - saving}

/-- Replace the edge weights on `A` by the corresponding entries of the refill field `ξ`. -/
noncomputable def corRefill (A : Set (Edge 1)) (ω ξ : Config 1) : Config 1 := by
  classical
  exact fun e => if e ∈ A then ξ e else ω e

end FPPLattice
