/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183OddsResidual.Limit

/-! The conditional Gaussian limit under complete field magnitudes. -/

@[expose] public section
namespace C183OddsResidualReview
open C183OddsResidual C183Centered C183Inference Filter MeasureTheory unitInterval
open scoped Topology

/-- Actual DRE9 strict-sector log-odds residual: the limiting posterior
is on disorder given measured field magnitudes, not on equilibrium spins. -/
theorem actual_conditioned_strict_odds_gaussian
    {J t K ρ ℓ : ℝ} (field_pos : 0 < t) (exchange_gap : t < J)
    (β : ℕ → ℝ) (p : ℕ → I) (cold : Tendsto β atTop atTop)
    (volume : ∀ᶠ L : ℕ in atTop, Real.log (L : ℝ) ≤ K * β L)
    (collar : ∀ᶠ L : ℕ in atTop, 4 * ⌈(β L) ^ 2⌉₊ < L)
    (interior : ∀ᶠ L : ℕ in atTop, 0 < (p L : ℝ) ∧ (p L : ℝ) < 1)
    (local_bias : Tendsto (fun L => meanSign (p L) * Real.sqrt (L : ℝ)) atTop (𝓝 ρ))
    (critical : Tendsto (fun L : ℕ=>(L:ℝ)*sideQuantum β J t L) atTop (𝓝 ℓ))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun w : Word (n+3)=>|strictTest (p (n+3)) (β (n+3)) J t w f-
      ∫ x,f x ∂(residualGaussian ρ ℓ : Measure ℝ)|)) atTop (𝓝 0) := by
  exact actual_conditional_strict_odds_residual_gaussian_mean field_pos exchange_gap β p
    cold volume collar interior local_bias critical f

end C183OddsResidualReview
