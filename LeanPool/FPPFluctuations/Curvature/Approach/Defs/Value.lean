/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic

/-! Prices, layered values, and edge sets for the approach and encounter problems. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The lattice edges used by a walk. -/
def walkEdgeSet {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) : Set (Edge 1) :=
  {e | (e : Sym2 (Vertex 1)) ∈ π.edges}

/-- The priced reduced cost `f(a) + A(π) + g(b)` of a walk between the faces `i₀, i₁` (e:value,
pl:3812–3815); prices are real or `+∞` (EReal; `⊥` is excluded by the finiteness premises of the
  statements), the tangent slope is `p = g'(t)`. -/
noncomputable def pricedCost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : ℤ → EReal)
    (ω : Config 1) {a b : ℤ} (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)) :
    EReal :=
  f a + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) +
    g b

/-- The layered problem `U* = inf_{π : a → b} {f(a) + A(π) + g(b)}` over layered walks from the
initial face (cut `i₀`) to the final face (cut `i₁`) (e:value, pl:3812–3815). -/
noncomputable def layeredValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : ℤ → EReal) (ω : Config 1) : EReal :=
  ⨅ (a : ℤ) (b : ℤ) (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (_ : IsLayeredWalk L i₀ i₁ π), pricedCost μ t L i₀ i₁ f g ω π

/-- The edges of the layers `κ₀ ≤ ι < κ₁` with both endpoints in `R` ("just the indicated layers and
edges with both endpoints in the box", pl:3822). -/
def regionEdges (L : ℕ) (κ₀ κ₁ : ℤ) (R : Set (Vertex 1)) : Set (Edge 1) :=
  {e | ¬ IsJoiningVertical L e ∧ κ₀ ≤ layerOf L e ∧ layerOf L e < κ₁ ∧
    ∀ v ∈ (e : Sym2 (Vertex 1)), v ∈ R}

end FPPCurvature
