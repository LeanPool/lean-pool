/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.Limit
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.MeanConvergence

/-! # Existence of the stationary calibration law

The marginal is the original law, the cocycle is dominated by its passage metric, and every
increment has its prescribed mean. Conditioning on the environment is performed separately.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

theorem increment_shiftState (u : ℤ × ℤ) (ξ : State) (x y : ℤ × ℤ) :
    increment (shiftState u ξ) x y = increment ξ (x + u) (y + u) := rfl

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem integral_limit_increment (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x)
    (hBM : MIBoundaryMean P μ) {ν : ProbabilityMeasure State} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hν : Tendsto (fun k => averagedProbability h P (φ k)) atTop (𝓝 ν))
    (u : ℤ × ℤ) :
    Integrable (fun ξ => increment ξ 0 u) (ν : Measure State) ∧
      (∫ ξ, increment ξ 0 u ∂(ν : Measure State)) = h (toPlane u) := by
  have hui : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ k,
      (∫⁻ ξ, ENNReal.ofReal (|increment ξ 0 u| - M)
        ∂(averagedProbability h P (φ k) : Measure State)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨M, hM, htail⟩ := exists_passageTime_tail_le
      (Shape.integrable_passageTime hPF hmin 0 u) hε
    exact ⟨M, hM, fun k =>
      (lintegral_averaged_increment_tail_le hPF h (φ k) 0 u M).trans htail⟩
  obtain ⟨hi, ht⟩ := WeakLimit.tendsto_integral_of_tendsto_of_uniformIntegrable hν
    (continuous_apply (incrementIndex 0 u)) hui
  refine ⟨hi, tendsto_nhds_unique ht ?_⟩
  exact (tendsto_averaged_increment_mean hPF hmin h hdom hBM u).comp hφ.tendsto_atTop

/-- The stationary extension and its cocycle with prescribed means, including
all countably many domination and additivity clauses on a single event. -/
theorem exists_stationary_calibration (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x) :
    ∃ ν : ProbabilityMeasure State,
      MeasurePreserving environment (ν : Measure State) P ∧
      (∀ u : ℤ × ℤ, MeasurePreserving (shiftState u) (ν : Measure State) (ν : Measure State)) ∧
      (∀ᵐ ξ ∂(ν : Measure State),
        (∀ x y z, increment ξ x z = increment ξ x y + increment ξ y z) ∧
        ∀ x y, |increment ξ x y| ≤ (passageTime (environment ξ) x y : ℝ)) ∧
      ∀ x y : ℤ × ℤ, Integrable (fun ξ => increment ξ x y) (ν : Measure State) ∧
        (∫ ξ, increment ξ x y ∂(ν : Measure State)) = h (toPlane (y - x)) := by
  obtain ⟨ν, φ, hφ, hν⟩ := exists_tendsto_averagedProbability hPF h
  refine ⟨ν, measurePreserving_environment hPF hν, measurePreserving_shiftState hφ hν, ?_, ?_⟩
  · filter_upwards [ae_limit_constraints hν] with ξ hξ
    exact hξ.2
  · intro x y
    obtain ⟨hi, he⟩ := integral_limit_increment hPF hmin h hdom
      (BoundaryMean.miBoundaryMean hPF hmin hμ) hφ hν (y - x)
    have hmp := measurePreserving_shiftState hφ hν x
    have heq : (fun ξ => increment ξ 0 (y - x)) ∘ shiftState x =
        (fun ξ => increment ξ x y) := by
      funext ξ
      simp only [Function.comp_apply, increment_shiftState, zero_add, sub_add_cancel]
    refine ⟨by simpa only [heq] using hmp.integrable_comp_of_integrable hi, ?_⟩
    have hh := integral_comp_eq hmp hi.aestronglyMeasurable
    rw [← he]
    simpa only [increment_shiftState, zero_add, sub_add_cancel] using hh

end AhlbergHoffman.Strict.Calibration
