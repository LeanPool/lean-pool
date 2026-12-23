/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Narrow convergence and tightness from positive vague convergence with mass convergence

This file proves the conditional version `lem_strict.positive_tightness_of_inputs` of the paper's
statement `lem:strict#positive-tightness` (Lemma `lem:strict` (s2)): if
finite measures `μs j` on the Dirichlet carrier `↥Ω` of an open set `Ω ⊆ ℝⁿ` converge vaguely to
`μ` and their total masses converge to that of `μ`, then they converge against every bounded
continuous function, and the sequence is tight.

The work happens on `X = ↥(Problem.dirichlet.carrier Ω)`. Instance search does not see through
`Problem.carrier`, so the proof supplies `LocallyCompactSpace` from the
`PLaplace.Radon.locallyCompactSpace_opens Ω`; the other instances are Mathlib's subtype instances.
The mass hypothesis is turned from `ℝ≥0∞` into `ℝ≥0` with `FiniteMeasure.ennreal_mass` and
`ENNReal.tendsto_coe`.

Premises used:
* `h_narrow` — `PLaplace.Radon.narrow_of_vague_mass`. Used with `l = atTop` on `ℕ` for the first
conjunct:
  it gives `Tendsto μs atTop (𝓝 μ)` in `FiniteMeasure`, which
  `FiniteMeasure.tendsto_iff_forall_integral_tendsto` turns into convergence against bounded
  continuous functions.
* `h_tight` — `PLaplace.Radon.tight_of_vague_mass`. Used for the second conjunct with
`ε.toNNReal`, since
  `ENNReal.ofReal ε` is by definition `(ε.toNNReal: ℝ≥0∞)`.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace PLaplace.Paper

/-- Conditional version of `lem:strict#positive-tightness`: the
statement, from `Radon.tight_of_vague_mass` and `Radon.narrow_of_vague_mass`
taken as premises. -/
theorem lem_strict.positive_tightness_of_inputs
    (h_tight : ∀ {X : Type} [MetricSpace X] [LocallyCompactSpace X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      {m : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
      (_h : ∀ φ : C_c(X, ℝ),
        Tendsto (fun j => ∫ x, φ x ∂(m j : Measure X)) atTop (𝓝 (∫ x, φ x ∂(μ : Measure X))))
      (_hm : Tendsto (fun j => (m j).mass) atTop (𝓝 μ.mass)),
      ∀ ε : NNReal, 0 < ε → ∃ K : Set X, IsCompact K ∧
        ∀ j, (m j : Measure X) Kᶜ ≤ (ε : ENNReal))
    (h_narrow : ∀ {X : Type} [MetricSpace X] [LocallyCompactSpace X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      {ι : Type} {l : Filter ι} [l.NeBot]
      {m : ι → FiniteMeasure X} {μ : FiniteMeasure X}
      (_h : ∀ φ : C_c(X, ℝ),
        Tendsto (fun i => ∫ x, φ x ∂(m i : Measure X)) l (𝓝 (∫ x, φ x ∂(μ : Measure X))))
      (_hm : Tendsto (fun i => (m i).mass) l (𝓝 μ.mass)),
      Tendsto m l (𝓝 μ))
    {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
  -- `Problem.dirichlet.carrier Ω` unfolds to `↑Ω`, but instance search does not see it.
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
    Radon.locallyCompactSpace_opens Ω
  have hm : Tendsto (fun j => (μs j).mass) atTop (𝓝 μ.mass) := by
    rw [← ENNReal.tendsto_coe]
    simpa only [FiniteMeasure.ennreal_mass] using hmass
  refine ⟨?_, ?_⟩
  · exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (h_narrow hconv hm)
  · intro ε hε
    obtain ⟨K, hK, hKj⟩ := h_tight hconv hm ε.toNNReal (Real.toNNReal_pos.mpr hε)
    exact ⟨K, hK, hKj⟩

end PLaplace.Paper

end
