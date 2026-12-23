/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Defs
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# A unique measure from a bounded functional on dense tests

A real linear functional with a uniform sup-norm bound on a dense submodule of `C₀(Y, ℝ)`, `Y` a
locally compact second-countable metric Borel space, is integration against exactly one finite
signed measure: `PLaplace.existsUnique_measure_of_dense_tests`. It is the `∃!` form of
`PLaplace.Radon.existsUnique_of_dense_tests`, with the mass bound dropped and the representing
equation written `T φ = ∫ᵛ …`.
-/

public section

open MeasureTheory
open scoped ZeroAtInfty

namespace PLaplace

/-- A real linear functional with a uniform sup-norm bound on a dense submodule of `C₀(Y, ℝ)`, `Y`
a locally compact second-countable metric Borel space, is integration against a unique finite
signed measure. -/
theorem existsUnique_measure_of_dense_tests {Y : Type*}
    [MetricSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (S : Submodule ℝ C₀(Y, ℝ)) (hS : Dense (S : Set C₀(Y, ℝ)))
    (T : S →ₗ[ℝ] ℝ) (M : NNReal) (hT : ∀ φ : S, |T φ| ≤ (M : ℝ) * ‖(φ : C₀(Y, ℝ))‖) :
    ∃! σ : SignedMeasure Y, ∀ φ : S, T φ = ∫ᵛ x, (φ : C₀(Y, ℝ)) x ∂<•σ := by
  obtain ⟨s, hs, -, huniq⟩ := Radon.existsUnique_of_dense_tests S hS T M hT
  exact ⟨s, fun φ => (hs φ).symm, fun t ht => huniq t fun φ => (ht φ).symm⟩

end PLaplace

end
