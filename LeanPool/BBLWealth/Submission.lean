/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BBLWealth.Relative
meta import LeanPoolLinters.Challenge

/-! # Challenges for the Benhabib–Bisin–Luo wealth model -/

challenge_pair

open BBL MeasureTheory Filter Topology Finset Real Matrix
open scoped ENNReal

universe u v

public theorem problem_wealth_nonstationarity :
    ∀ {Z : Type u} [Fintype Z] [Nonempty Z]
      [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
      {Ω : Type v} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
      {E : Economy Z} {z : ℕ → Ω → Z} {a₀ : Ω → ℝ}, E.Assumptions →
      ∀ [IsProbabilityMeasure μ] {T : ℕ}, (∀ i, (E.L i).T = T) →
        IsMarkovChain μ ℱ E.P z → Measurable[ℱ 0] a₀ → (∀ ω, 0 < a₀ ω) →
        ∀ {zs : Z}, 0 < E.P zs zs → (E.L zs).Lc < (E.L zs).Y →
          ∀ {ϖ : Z → ℝ}, IsStationaryDist E.P ϖ →
            (∀ᵐ ω ∂μ, Tendsto (fun n => E.wealth a₀ z n ω) atTop atTop) ∧
              (∀ ν : Measure (ℝ × Z), ¬ E.IsStationary ν) ∧
              (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (E.wealth a₀ z n ω) / n) atTop
                (𝓝 (T * ∑ j, ϖ j * log (E.L j).R))) ∧
              0 < T * ∑ j, ϖ j * log (E.L j).R :=
  BBL.Economy.Assumptions.theorem_1

public theorem problem_relative_wealth :
    ∀ {Z : Type u} [Fintype Z] [Nonempty Z]
      [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
      {Ω : Type v} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
      {E : Economy Z} {z : ℕ → Ω → Z} {a₀ : Ω → ℝ}, E.Assumptions →
      ∀ [DecidableEq Z] [IsProbabilityMeasure μ] {T : ℕ}, (∀ i, (E.L i).T = T) →
        IsMarkovChain μ ℱ E.P z → Measurable[ℱ 0] a₀ → (∀ ω, 0 < a₀ ω) → Integrable a₀ μ →
        ∀ {zs : Z}, (E.L zs).Lc < (E.L zs).Y → (∀ i, 0 < E.P i i) →
          (∃ i j, (E.L i).R ≠ (E.L j).R) → ∀ {ϖ : Z → ℝ}, IsStationaryDist E.P ϖ →
            Tendsto (fun n : ℕ => log (E.meanWealth μ a₀ z n) / n) atTop
              (𝓝 (log (specRad (E.P * diagonal fun z => (E.L z).R ^ T)))) ∧
            T * ∑ j, ϖ j * log (E.L j).R <
              log (specRad (E.P * diagonal fun z => (E.L z).R ^ T)) ∧
            (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (E.wealth a₀ z n ω) / n) atTop
              (𝓝 (T * ∑ j, ϖ j * log (E.L j).R))) ∧
            (∀ᵐ ω ∂μ, Tendsto (fun n => E.relWealth μ a₀ z n ω) atTop (𝓝 0)) ∧
            (∀ n, ∫ ω, E.relWealth μ a₀ z n ω ∂μ = 1) ∧
            ∀ p, 0 < p → p < 1 →
              Tendsto (fun n => topShare μ (E.relWealth μ a₀ z n) p) atTop (𝓝 1) :=
  BBL.Economy.Assumptions.theorem_2
