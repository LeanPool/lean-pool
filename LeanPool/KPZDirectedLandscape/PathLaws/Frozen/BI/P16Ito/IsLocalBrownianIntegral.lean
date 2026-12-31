/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P13ContinuousIntegral.IsContinuousBrownianIntegral
public import Mathlib.Probability.Process.Stopping

/-! # Is local brownian integral -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A stochastic integral represented by continuous Brownian integrals after localization. -/
def IsLocalBrownianIntegral
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (H I : Set.Iic T → Ω → ℝ) : Prop :=
  (∀ u : Set.Iic T, Measurable[ℱ u.val] (I u)) ∧
  (∀ᵐ ω ∂P, Continuous (fun u : Set.Iic T => I u ω)) ∧
  ∃ ρ : ℕ → Ω → Set.Iic T,
    (∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0))) ∧
    (∀ ω, Monotone (fun n => ρ n ω)) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩) ∧
    ∀ n, ∃ (f : elementaryIntegralDomain ℱ T P) (J : Set.Iic T → Ω → ℝ),
      (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.val z = if z.1 ≤ (ρ n z.2).val then H ⟨z.1, hz⟩ z.2 else 0) ∧
      IsContinuousBrownianIntegral hB i f J ∧
      ∀ᵐ ω ∂P, ∀ u : Set.Iic T, J u ω = I (min u (ρ n ω)) ω

end PathLaws

end
