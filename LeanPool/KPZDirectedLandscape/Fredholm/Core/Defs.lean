/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Certified Fredholm series

The determinant of `I - K` is the sampled-minor series of Matetski–Quastel–Remenik,
Appendix A, (A.1), with the sign convention of `landscape.tex`, lines 685–691.
Admissibility certifies each tuple integral and gives a summable majorant for the series.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

/-- A sampled principal minor of a pointwise kernel. -/
@[expose] def minor {X R : Type*} [CommRing R] {k : ℕ}
    (K : X → X → R) (z : Fin k → X) : R :=
  (Matrix.of fun i j => K (z i) (z j)).det

/-- The measure on tuples of (k) points. -/
@[expose] noncomputable def tupleMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k : ℕ) : Measure (Fin k → X) :=
  Measure.pi fun _ => μ

/-- The natural domain of the absolutely convergent Fredholm series. -/
structure IsAdmissible {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → 𝕜) : Prop where
  integrable_minor : ∀ k, Integrable (minor (k := k) K) (tupleMeasure μ k)
  summable_abs_integrals :
    Summable fun k => (∫ z, ‖minor K z‖ ∂tupleMeasure μ k) / (k.factorial : ℝ)

/-- Pointwise kernels whose Fredholm series is absolutely defined. -/
abbrev Kernel {X : Type*} (𝕜 : Type*) [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ] :=
  {K : X → X → 𝕜 // IsAdmissible μ K}

/-- The order-`k` contribution to the series for `det(I - K)`. -/
@[expose] noncomputable def term {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} [SigmaFinite μ] (K : Kernel 𝕜 μ) (k : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ k / (k.factorial : 𝕜) * ∫ z, minor K.val z ∂tupleMeasure μ k

/-- The Fredholm determinant of `I - K` in the series convention. -/
@[expose] noncomputable def detOneSub {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} [SigmaFinite μ] (K : Kernel 𝕜 μ) : 𝕜 :=
  ∑' k, term K k

end KPZDirectedLandscape.Fredholm
