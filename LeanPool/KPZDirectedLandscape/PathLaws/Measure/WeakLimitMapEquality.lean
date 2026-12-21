/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Transfer equality of mapped probability laws through almost-sure limits. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

/-- Equal laws of approximating readouts have equal limiting laws when both readouts converge
almost surely. This is the generic transfer used for the joint readouts in DOV P:uniq-sheet. -/
theorem map_eq_of_ae_tendsto_of_map_eq {Ω Ω' X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω')
    (f : ℕ → Ω → X) (g : ℕ → Ω' → X) (F : Ω → X) (G : Ω' → X)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hF : Measurable F) (hG : Measurable G)
    (heq : ∀ n, μ.map (f n) = ν.map (g n))
    (hlimf : ∀ᵐ x ∂(μ : Measure Ω), Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hlimg : ∀ᵐ x ∂(ν : Measure Ω'), Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    μ.map F = ν.map G := by
  -- Almost-sure convergence gives weak convergence of both sequences of laws.
  have hFweak := tendstoInDistribution_of_ae_tendsto
    (fun n => (hf n).aemeasurable) hF.aemeasurable hlimf
  have hGweak := tendstoInDistribution_of_ae_tendsto
    (fun n => (hg n).aemeasurable) hG.aemeasurable hlimg
  -- Replacing the second approximating sequence by its equal laws gives a common sequence.
  have hcommon : TendstoInDistribution f atTop G (fun _ => (μ : Measure Ω)) ν := by
    refine ⟨fun n => (hf n).aemeasurable, hG.aemeasurable, ?_⟩
    exact hGweak.tendsto.congr fun n =>
      Subtype.ext (congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) (heq n).symm)
  -- Uniqueness of weak limits identifies the two limiting readout laws.
  apply Subtype.ext
  exact tendstoInDistribution_unique f hFweak hcommon
