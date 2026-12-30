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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FloorMeanTendsto
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitz
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FloorMeanUniformAux

/-!
# Uniform convergence of the floor means (`model:section`)

Source: Part V, Section 2 (last sentence: "A finite mesh with the same Lipschitz bound gives uniform
convergence on each
compact set of `x`") and Part V, Section 3.3 (used for `f(n) = o(n)`). Taking `x = z/n`, so that
`⌊nx⌋ = z`: for every `C, ε > 0` there
is `N` such that `|g(z) - μ(z)| ≤ ε n` for all `n ≥ N` and all lattice `z` with `|z|₁ ≤ C n`. Proof:
a finite `ℓ¹` mesh
of the ball of radius `C`, pointwise convergence at the mesh points (`floorMean_tendsto`) and the
common Lipschitz
bound `w(|x - x'|₁ + 2/n)` for the floor means (`meanPassage_lipschitz`) and `μ_max |x - x'|₁` for
`μ`.
Uses: `floorMean_tendsto`, `meanPassage_lipschitz`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Uniform convergence of the floor means on `ℓ¹`-balls of radius proportional to `n` (Part V,
Section 2).
-/
theorem floorMean_uniform
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : ℤ × ℤ, latticeL1 z ≤ C * n →
      |(meanPassage P z).toReal - μ.val (toPlane z)| ≤ ε * n := by
  obtain ⟨w, hw, -, hlip⟩ := meanPassage_lipschitz P F hPF p hp hMoment hAtom μ hμ
  exact FloorMeanUniformAux.uniform_of_lipschitz_of_tendsto
    (fun z => (meanPassage P z).toReal) μ w hw (fun z z' => (hlip z z').2)
    (fun x => floorMean_tendsto P F hPF p hp hMoment hAtom μ hμ x) C ε hC hε

end AhlbergHoffman.Strict.Improvement
