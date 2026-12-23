/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.SolaUnique.Paper.Conditional.Prelim.Strict.PositiveTightness
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague

/-!
# Positive vague convergence with mass (`lem:strict#positive-tightness`)

The statement `lem:strict#positive-tightness`, proved from
`PLaplace.Paper.lem_strict.positive_tightness_of_inputs` and the library results
`PLaplace.Radon.tight_of_vague_mass` and `PLaplace.Radon.narrow_of_vague_mass`.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace PLaplace.Paper

/-- `lem:strict#positive-tightness`: vague convergence of nonnegative
measures on `Ω` with convergent masses gives narrow convergence and uniform tightness. -/
theorem lem_strict.positive_tightness {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (μs : ℕ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (μ : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hconv : ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ x, φ x ∂(μs j : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
        (𝓝 (∫ x, φ x ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω)))))
    (hmass : Tendsto (fun j => (μs j : Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ) atTop
      (𝓝 ((μ : Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ))) :
    (∀ φ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ,
      Tendsto (fun j => ∫ x, φ x ∂(μs j : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
        (𝓝 (∫ x, φ x ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω))))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : Set ↥(Problem.dirichlet.carrier Ω), IsCompact K ∧
      ∀ j, (μs j : Measure ↥(Problem.dirichlet.carrier Ω)) Kᶜ ≤ ENNReal.ofReal ε := by
  exact lem_strict.positive_tightness_of_inputs PLaplace.Radon.tight_of_vague_mass
    PLaplace.Radon.narrow_of_vague_mass Ω μs μ hconv hmass

end PLaplace.Paper

end
