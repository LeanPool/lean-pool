/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Hypotheses
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli

/-! Gaussian lower-tail estimates used in the mean passage-time argument. -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace CurvatureVariance.Infra.FPP

variable {m : ℕ}

/-- **The Gaussian lower tail of least costs over bounded edge sets** with constants `C, c`: for
every finite nonempty family `𝓕` of edge sets of at most `K` edges, the least total weight
`min_{F ∈ 𝓕} ∑_F ω` falls `t` below its mean with probability at most `C exp(-c t²/(K + 1))`. -/
def MinCostLowerTail (P : Measure (Config m)) (C c : ℝ) : Prop :=
  ∀ (𝓕 : Finset (Finset (Edge m))) (h𝓕 : 𝓕.Nonempty) (K : ℕ), (∀ F ∈ 𝓕, F.card ≤ K) →
    ∀ t : ℝ, 0 ≤ t →
      P {ω | 𝓕.inf' h𝓕 (fun F => ∑ e ∈ F, (ω e : ℝ)) ≤
          (∫ ω', 𝓕.inf' h𝓕 (fun F => ∑ e ∈ F, (ω' e : ℝ)) ∂P) - t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * (t ^ 2 / ((K : ℝ) + 1)))))

end CurvatureVariance.Infra.FPP
