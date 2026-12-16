/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndpointColumnAux

/-!
# The last column `j_n` is comparable to `N`

Source: Part V, Proposition 8.3: "Let `x_n^⋆` be a deterministic nearest vertex of `𝒢_n` to `N a`,
and put `j_n = ⌊u(x_n^⋆)/d + ½⌋`, `𝒥_n = {0, …, j_n - 1}`. For large `n`, `c N ≤ j_n ≤ C N`."
Deterministic. `u/d = ξ₁`
(`u = d ξ₁`, Part V, Section 8), so `j_n = ⌊ξ₁(z/n) + ½⌋` for the lattice point `z = nearestVertex
(n N e)` (any `z` within `1` of `n N e`; `e` the endpoint toward which `A` points). At `v = e`, `w =
e'` one has
`ξ(e) = (1/d, -s/d)`, so `ξ₁(e) = 1/d ∈ (1, 16/15)`; by continuity of `[v w]⁻¹` for `v, w` near the
independent vectors `e, e'` (`hee`: the two endpoints of the face), `ξ₁(e) ∈ [1/2, 3/2]` and
`|ξ₁(w)| ≤ C_ξ ‖w‖` on the neighborhood. Hence `N/4 ≤ j_n ≤ 4 N` for `N ≥ N₁`, uniformly over the
geometries with `‖v - e‖, ‖w - e'‖ ≤ δ₀` (any `s < 1/4`, any scale `n ≥ 1`).
This supplies `c = 1/4 - …` and `C_j = 4` of `extraction`. Uniform over the initial direction
neighborhoods (Part V, Section 3.2 and Proposition 8.3): `δ₀` and `N₁` precede the geometry.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The last column is comparable to `N` (Part V, Proposition 8.3). -/
theorem endpointColumn (μ : PlaneNorm) (f : FlatFace μ) (e e' : Plane)
    (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) :
    ∃ (δ₀ : ℝ) (N₁ : ℕ), 0 < δ₀ ∧ ∀ g : RoadGeometry f, ‖frameV g - e‖ ≤ δ₀ → ‖frameW g - e'‖ ≤ δ₀ →
      ∀ (n : ℕ+) (N : ℕ), N₁ ≤ N → ∀ z : ℤ × ℤ, ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1 →
        (N : ℝ) / 4 ≤ (⌊abPos g n z 0 + 1 / 2⌋₊ : ℝ) ∧ (⌊abPos g n z 0 + 1 / 2⌋₊ : ℝ) ≤
          4 * (N : ℝ) := by
  exact EndpointColumnAux.main μ f e e' hee

end AhlbergHoffman.Strict.Improvement
