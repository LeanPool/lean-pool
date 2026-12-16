/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PassageTime
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadGeometry
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Scale constants, mean passage times and road coordinates

Source: Part V, Sections 1 and 3.

* `tilt n` is `λ_n = 1 - 1/(2n²)` (Part V, Section 3.1).
* `meanPassage P z` is `g(z) = E T(0,z)` (Part V, Section 1), as an extended nonnegative mean
(finite under the moment hypothesis).
* `directionA g`, `directionB g` are `A = v + s w`, `B = w + s v` (Part V, Section 3.2), with `v, w`
the frame's basis vectors.
* `abCoord g x` are the coordinates of `x` in the basis `(A, B)` (Part V, Section 3.2), computed
from the frame coordinates
  `(x̂₀, x̂₁) = [v w]⁻¹ x` by `ξ₁ = (x̂₀ - s x̂₁)/(1 - s²)`, `ξ₂ = (x̂₁ - s x̂₀)/(1 - s²)`.
* `latticeConstant g` is `K_lat = max_i ‖e_i‖_*` (Part V, (3.5)), the oblique norm `‖x‖_* = |[v w]⁻¹
x|_∞` being `‖g.frame x‖`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The tilt `λ_n = 1 - 1/(2n²)` of the supporting form at scale `n` (Part V, Section 3.1). -/
noncomputable def tilt (n : ℕ+) : ℝ := 1 - 1 / (2 * (n : ℝ) ^ 2)

/-- The mean passage time `g(z) = E T(0,z)` (Part V, Section 1), in `[0, ∞]`. -/
noncomputable def meanPassage (P : Measure Config) (z : ℤ × ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂P

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The first face-cone direction `v = [v w] e₀` of a road geometry. -/
noncomputable def frameV (g : RoadGeometry f) : Plane := g.frame.symm (Pi.single 0 1)

/-- The second face-cone direction `w = [v w] e₁` of a road geometry. -/
noncomputable def frameW (g : RoadGeometry f) : Plane := g.frame.symm (Pi.single 1 1)

/-- The road direction `A = v + s w` (Part V, Section 3.2). -/
noncomputable def directionA (g : RoadGeometry f) : Plane := frameV g + (g.s : ℝ) • frameW g

/-- The road direction `B = w + s v` (Part V, Section 3.2). -/
noncomputable def directionB (g : RoadGeometry f) : Plane := frameW g + (g.s : ℝ) • frameV g

/-- The coordinates `(ξ₁, ξ₂)` of `x` in the basis `(A, B)` (Part V, Section 3.2). -/
noncomputable def abCoord (g : RoadGeometry f) (x : Plane) : Fin 2 → ℝ :=
  ![(g.frame x 0 - (g.s : ℝ) * g.frame x 1) / (1 - (g.s : ℝ) ^ 2),
    (g.frame x 1 - (g.s : ℝ) * g.frame x 0) / (1 - (g.s : ℝ) ^ 2)]

/-- `K_lat = max(‖e₁‖_*, ‖e₂‖_*)` for the standard basis vectors (Part V, (3.5)). -/
noncomputable def latticeConstant (g : RoadGeometry f) : ℝ :=
  max ‖g.frame (toPlane (1, 0))‖ ‖g.frame (toPlane (0, 1))‖

end AhlbergHoffman.Strict.Improvement
