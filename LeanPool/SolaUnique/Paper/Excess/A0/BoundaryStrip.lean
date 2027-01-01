/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Sets.Opens

/-!
# Distance from the boundary and the boundary strip (`eq:a0#boundary-strip`)

In the paper: "we shall denote by
`δ_Γ(x) := dist(x, ∂Ω)`, `Γ_s := {x ∈ Ω: δ_Γ(x) < s}` for `s > 0` the distance from the boundary
and the part of `Ω` at distance less than `s` from `∂Ω`".

Two definitions. The distance is Euclidean (frozen `len`) and is the infimum
`⨅_{y ∈ ∂Ω} |x - y|`, taken in `ℝ≥0∞` so that it is the true infimum without side conditions
(it would be `⊤` only for an empty boundary; for the bounded nonempty domain of the standing
assumptions it is finite). `∂Ω` is the topological `frontier`. `δ_Γ` is the distance function of
`∂Ω`, defined by the same formula at every point; the source evaluates it on `Ω`. The radius
restriction `s > 0` of `Γ_s` is a hypothesis that does not enter the body.
-/

@[expose] public section

namespace PLaplace.Paper

/-- `eq:a0#boundary-strip`: `δ_Γ(x) = dist(x, ∂Ω)`, the Euclidean distance to the
boundary, in `ℝ≥0∞`. -/
noncomputable def boundaryDist {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (x : Fin n → ℝ) : ENNReal :=
  ⨅ y ∈ frontier (Ω : Set (Fin n → ℝ)), ENNReal.ofReal (len (x - y))

/-- `eq:a0#boundary-strip`: `Γ_s = {x ∈ Ω : δ_Γ(x) < s}` for `s > 0`. -/
def boundaryStrip {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (s : ℝ) (_hs : 0 < s) :
    Set (Fin n → ℝ) :=
  {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ boundaryDist Ω x < ENNReal.ofReal s}

end PLaplace.Paper

end
