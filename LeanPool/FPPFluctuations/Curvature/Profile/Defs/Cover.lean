/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs

/-! Fractional vertex covers and support families of strip crossings. -/

@[expose] public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- A fractional vertex cover supported on `V` of a family of vertex sets (k:cover, pl:2678–2680).
-/
def IsFracVertexCover (V : Finset (Vertex 1)) (fam : Set (Finset (Vertex 1)))
    (a : Vertex 1 → ℝ) : Prop :=
  (∀ x, 0 ≤ a x) ∧ (∀ x, x ∉ V → a x = 0) ∧ ∀ π ∈ fam, 1 ≤ ∑ x ∈ π, a x

/-- The least mass of a fractional vertex cover on `V` (k:mass, pl:2692–2697). -/
noncomputable def fracCoverMass (V : Finset (Vertex 1)) (fam : Set (Finset (Vertex 1))) : ℝ :=
  sInf {m : ℝ | ∃ a : Vertex 1 → ℝ, IsFracVertexCover V fam a ∧ m = ∑ x ∈ V, a x}

/-- Vertex sets of the simple crossings of the strip `[a, a + s]` inside `V`, starting at a height
in `I` on the initial face, ending anywhere on the final face, with cost reduced by `ℓ` at most `L`
(k:dual, k:mass; `ℓ = tangentLine μ t (g'(t))` gives the reduced cost `A`). -/
def crossingSupports (ℓ : Vertex 1 → ℝ) (ω : Config 1) (a : ℤ) (s : ℕ) (I : Set ℤ)
    (V : Finset (Vertex 1)) (L : ℝ) : Set (Finset (Vertex 1)) :=
  {U | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
    IsStripWalk a (a + s) π ∧ x.1 = a ∧ x.2 0 ∈ I ∧ y.1 = a + s ∧ π.support.toFinset ⊆ V ∧
    (walkCost ω π : ℝ) - ℓ (y - x) ≤ L ∧ U = π.support.toFinset}

end FPPCurvature
