/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Positive Riesz representation and uniqueness

On a locally compact, second-countable metric space `X` with its Borel σ-algebra, this file
specializes two Mathlib results:

* `PLaplace.Radon.riesz_integral`: the Riesz measure `RealRMK.rieszMeasure T` of a positive
  linear functional `T` on `C_c(X, ℝ)` integrates every test `φ` to `T φ`
  (`RealRMK.integral_rieszMeasure`);
* `PLaplace.Radon.pos_ext_cc`: two regular measures with the same integrals against every
  `φ ∈ C_c(X, ℝ)` are equal (`MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported`).
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty

namespace PLaplace.Radon

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Positive Riesz–Markov–Kakutani: the Riesz measure of a positive functional on `C_c(X, ℝ)`
integrates every test to its value. -/
theorem riesz_integral (T : C_c(X, ℝ) →ₚ[ℝ] ℝ) (φ : C_c(X, ℝ)) :
    ∫ x, φ x ∂(RealRMK.rieszMeasure T) = T φ := by
  -- `SecondCountableTopology X` is part of the frozen ambient setting but not needed here;
  -- naming it keeps the binder (and hence the statement) as in the `variable` line.
  have _hX : SecondCountableTopology X := inferInstance
  exact RealRMK.integral_rieszMeasure T φ

/-- Regular measures agreeing on every `C_c(X, ℝ)` integral are equal. -/
theorem pos_ext_cc {μ ν : Measure X} [μ.Regular] [ν.Regular]
    (h : ∀ φ : C_c(X, ℝ), ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) : μ = ν := by
  have _hX : SecondCountableTopology X := inferInstance
  exact Measure.ext_of_integral_eq_on_compactlySupported h

end PLaplace.Radon

end
