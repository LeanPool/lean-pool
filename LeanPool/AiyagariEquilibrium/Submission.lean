/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AiyagariEquilibrium.Models.AiyagariTauchenWitness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_aiyagariTauchen_equilibriumRate_unique_Ioo :
    ∀ {n : ℕ} {ρ σ c cap : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ < 1} {hσ : 0 < σ} {hc : 0 < c}
      {hcap : 0 ≤ cap} {r₁ r₂ : ℝ},
      r₁ ∈ Set.Ioo (-2 / 25) (1 / 24) →
        r₂ ∈ Set.Ioo (-2 / 25) (1 / 24) →
          2 * (24 / 25) * (c * Real.exp (3 * σ)) < (1 - 24 / 25 * (1 + Max.max r₁ r₂)) * cap →
            ∀ (hrr₁ : (LeanEconomics.aiyagariTauchen n ρ σ c cap hρ0 hρ1 hσ hc hcap).RateOK r₁)
              (hrr₂ : (LeanEconomics.aiyagariTauchen n ρ σ c cap hρ0 hρ1 hσ hc hcap).RateOK r₂)
              {μ₁ μ₂ :
                MeasureTheory.ProbabilityMeasure
                  (LeanEconomics.aiyagariTauchen n ρ σ c cap hρ0 hρ1 hσ hc hcap).State},
              ((LeanEconomics.aiyagariTauchen n ρ σ c cap hρ0 hρ1 hσ hc hcap).withRate r₁
                      hrr₁).IsStationary
                  μ₁ →
                ((LeanEconomics.aiyagariTauchen n ρ σ c cap hρ0 hρ1 hσ hc hcap).withRate r₂
                        hrr₂).IsStationary
                    μ₂ →
                  (LeanEconomics.aiyagariTauchen n ρ σ c cap hρ0 hρ1 hσ hc hcap).aggregateCapital
                        μ₁ =
                      LeanEconomics.normalisedDemand (9 / 25) (2 / 25) r₁ →
                    (LeanEconomics.aiyagariTauchen n ρ σ c cap hρ0 hρ1 hσ hc
                              hcap).aggregateCapital
                          μ₂ =
                        LeanEconomics.normalisedDemand (9 / 25) (2 / 25) r₂ →
                      r₁ = r₂ :=
  _root_.LeanEconomics.aiyagariTauchen_equilibriumRate_unique_Ioo
