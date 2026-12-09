/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.CheapPaths

/-!
# Passage-time concentration

The concentration hypothesis controls the tails of centered passage times.
It gives almost-sure directional convergence in the time-constant argument.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CurvatureVariance.Infra.FPP

variable {m : ℕ}

/-- **Concentration of the passage time at the scale `|x|^{1/2}`**, exponential form, with
constants `C, c`: `P(|T(0,x) − E T(0,x)| > u |x|^{1/2}) ≤ C e^{-c u}` for `|x| ≥ 2` and `u ≥ 0`
(`|x|` the Euclidean norm). -/
def PassageTimeConcentration (P : Measure (Config m)) (C c : ℝ) : Prop :=
  ∀ x : Vertex m, 2 ≤ ‖point x‖ → ∀ u : ℝ, 0 ≤ u →
    P {ω | u * Real.sqrt ‖point x‖ <
      |(passageTime ω 0 x : ℝ) - ∫ ω', (passageTime ω' 0 x : ℝ) ∂P|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * u)))

end CurvatureVariance.Infra.FPP
