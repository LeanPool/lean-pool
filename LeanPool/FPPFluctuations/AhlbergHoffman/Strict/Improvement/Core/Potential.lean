/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.ParametrizedWalk

/-!
# The stationary supremum potential

Source: Part V, Section 3.1 (`eq:fb-calibration`). At scale `n` and microscopic vertex `x = n x̂`,
`P(x̂) = sup_{z ∈ ℤ²} {λ_n h(z - x) - T(x, z)}`. The term `z = x` is `0`, so the supremum is the
same as the supremum
of the positive parts; it is taken in `[0, ∞]` (finiteness and integrability are Lemma 3.1,
`calibration:construction`, proved separately). On an edge the potential is interpolated affinely
(Part V, Section 3.1), here at an
occurrence coordinate `u` of a parametrized walk, between the vertices of occurrences `⌊u⌋` and `⌊u⌋
+ 1`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The potential `P` of `eq:fb-calibration` (Part V, (3.1)) at the microscopic vertex `x`, for the
supporting form `h`
at scale `n`. -/
noncomputable def potential (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (x : ℤ × ℤ) : ℝ≥0∞ :=
  ⨆ z : ℤ × ℤ, ENNReal.ofReal (tilt n * h (toPlane z - toPlane x) - (passageTime ω x z : ℝ))

/-- The potential at the occurrence coordinate `u` of a parametrized walk, by affine interpolation
on the
occurrence edge (Part V, Section 3.1). -/
noncomputable def occurrencePotential (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p :
ParametrizedWalk)
    (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - (u - ⌊u⌋)) * potential h n ω (p.val.1 ⌊u⌋) +
    ENNReal.ofReal (u - ⌊u⌋) * potential h n ω (p.val.1 (⌊u⌋ + 1))

end AhlbergHoffman.Strict.Improvement
