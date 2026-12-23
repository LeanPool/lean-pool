/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Order.LiminfLimsup

/-!
# Upper bounds on compact masses under positive vague convergence

This file proves the conditional version `lem_strict.compact_upper_bound_of_inputs` of the paper's
statement `lem:strict#compact-upper-bound` (Lemma `lem:strict` (s4)): if
locally finite measures `μs j` on an open set `Q ⊆ ℝⁿ` converge vaguely to `μ`, then
`limsup_j μs j K ≤ μ K` for every compact `K ⊆ Q`.

Premise used:
* `h_compact_limsup` — `PLaplace.Radon.compact_limsup_of_vague`. The whole proof applies it on `X
= ↥Q`, whose
  `LocallyCompactSpace` instance is `PLaplace.Radon.locallyCompactSpace_opens`; the
  other instances on `↥Q` are Mathlib's subtype instances.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- Conditional version of `lem:strict#compact-upper-bound`: the
statement, from `Radon.compact_limsup_of_vague` taken as a premise. -/
theorem lem_strict.compact_upper_bound_of_inputs
    (h_compact_limsup : ∀ {X : Type} [MetricSpace X] [LocallyCompactSpace X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      {m : ℕ → Measure X} {μ : Measure X}
      [∀ j, IsLocallyFiniteMeasure (m j)] [IsLocallyFiniteMeasure μ]
      (_h : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂(m j)) atTop (𝓝 (∫ x, φ x ∂μ)))
      {K : Set X} (_hK : IsCompact K),
      atTop.limsup (fun j => m j K) ≤ μ K)
    {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (μs : ℕ → Measure Q) [∀ j, IsLocallyFiniteMeasure (μs j)]
    (μ : Measure Q) [IsLocallyFiniteMeasure μ]
    (hconv : ∀ φ : C_c(Q, ℝ),
      Tendsto (fun j => ∫ x, φ x ∂(μs j)) atTop (𝓝 (∫ x, φ x ∂μ)))
    (K : Set Q) (hK : IsCompact K) :
    atTop.limsup (fun j => μs j K) ≤ μ K := by
  exact h_compact_limsup hconv hK

end PLaplace.Paper

end
