/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MetricLowerDeficitProbAux

/-!
# The lower deficit over vertex pairs (Proposition 2.4, `model:metric`)

Source: Part V, Proposition 2.4 and Section 2. With `ξ = 9/10`: for every `C₁ > 0` and every `k`,
`n^k · sup_a P(∃ lattice x, y in the box {u : |u_i - a_i| ≤ C₁ n}, T(x,y) < μ(y - x) - n^ξ) → 0`;
the supremum is over all
deterministic translates `a` of the plane. Proof (Part V, Proposition 2.4 and Section 2): for `|y -
x|₁ ≤ n^{ξ/2}` use `T ≥ 0` and
`μ(y-x) ≤ μ_max |y-x|₁`; for larger distances `C R^{7/8} ≤ n^ξ` (`R ≤ 4 C₁ n`, `n` large), `g ≥ μ`,
and
`proxy_path` (translation invariance gives the law of `T(x,y)`) bound a pair by `C exp(-c n^{ξ/8})`;
sum over the
`O_{C₁}(n⁴)` pairs, uniformly in `a`.
Uses: `proxy_path`, `shapeNorm_le_meanPassage`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The probability of a lower deviation among vertex pairs of a box tends to `0` faster than every
inverse power
(Proposition 2.4, vertex pairs). -/
theorem metric_lowerDeficit_prob
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (C₁ : ℝ) (hC₁ : 0 < C₁) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ k *
        ⨆ a : Plane, P {ω | ∃ x y : ℤ × ℤ,
          (∀ i : Fin 2, |toPlane x i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |toPlane y i - a i| ≤ C₁ * n)
          ∧
          (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ)})
      atTop (𝓝 0) := by
  exact MetricLowerDeficitProbAux.tendsto_main P F hPF p hp hMoment hAtom μ hμ C₁ hC₁ k

end AhlbergHoffman.Strict.Improvement
