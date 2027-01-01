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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FloorMeanTendstoAux

/-!
# Convergence of the floor means to the shape norm (`model:section`)

Source: Part V, Theorem 1.1 (`μ(x) = lim k⁻¹ g(⌊kx⌋)`, the limit over positive integers, floors
coordinatewise), Part V, Section 1
(uniform integrability) and Part V, Section 2 (floor means converge at every real `x`). This
identifies the almost-sure shape
norm `μ` (`IsShapeNorm`) with the paper's floor-mean limit. Proof: with `z_k = ⌊kx⌋` the shape
theorem gives
`T(0,z_k)/k → μ(x)` almost surely (for `x = 0` all terms vanish); a coordinate path gives
`‖T(0,z)‖_p ≤ |z|₁ ‖τ‖_p`, so
`T(0,z_k)/k` is bounded in `L^p`, `p > 1`, hence uniformly integrable, and the means converge. `g`
is finite
(`E T(0,z) ≤ E τ |z|₁`), so `toReal` loses nothing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The floor means `k⁻¹ g(⌊kx⌋)` converge to `μ(x)` for every `x` in the plane (Part V, Theorem 1.1
and Sections 1 and 2).
-/
theorem floorMean_tendsto
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) :
    Tendsto (fun k : ℕ+ =>
        ((k : ℕ) : ℝ)⁻¹ * (meanPassage P (latticeFloor (((k : ℕ) : ℝ) • x))).toReal)
      atTop (𝓝 (μ.val x)) := by
  exact FloorMeanAux.floorMean_tendsto_of_moment hPF
    (MI.integrable_weight_of_moment hp hMoment) hμ x

end AhlbergHoffman.Strict.Improvement
