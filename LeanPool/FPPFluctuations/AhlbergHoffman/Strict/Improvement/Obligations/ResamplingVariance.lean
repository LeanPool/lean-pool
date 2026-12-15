/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ResamplingVarianceAuxMain

/-!
# The resampling identity and the variance bound

Source: Part V, Section 9.1. Generic probability. Let `ν` be a probability law on `ℝ≥0` (the edge
weight law), `b_hi > ℓ`
with `p_L = ν[0, ℓ] > 0` and `p_H = ν(b_hi, ∞)`, `ι` a finite index set (the bonds of the strip
`S`), `τ = (τ_i)` iid of law
`ν` (`Measure.pi`), and `f` a measurable function of `τ` with values in `[0, B]` (in the application
`f = min(2a + Δ, (L₊ + a -
L₋)₊)` with the exterior fixed, `B = 2a + Δ`). For `i ∈ ι` write `g_i(τ) = E f(τ with τ_i replaced
by an independent draw of
`ν` conditioned on `[0, ℓ]`)`, the average of `f^{i,L}` over the independent low draw. Then
`∑_i E[1_{τ_i > b_hi} (g_i - f)] = E[f ∑_i ((p_H/p_L) 1_{τ_i ≤ ℓ} - 1_{τ_i > b_hi})]` (product
integration in the `i`-th coordinate:
`E[1_{H_i} g_i] = (p_H/p_L) E[1_{L_i^0} f]`), the sum of indicators with coefficients is centered
with variance
`(p_H + p_H²/p_L) |ι|`, and by Cauchy--Schwarz (`E f² ≤ B²`)
`∑_i E[1_{H_i}(g_i - f)] ≤ B √((p_H + p_H²/p_L) |ι|)`.
This is the inequality of Part V, Section 9.1 before division by `Δ k₀` (the factor `32 + Δ` is `B =
2a + Δ`, `a = 16`).
Used by `priceDifference_small`. No other dependencies.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The resampling identity and the Cauchy--Schwarz bound for the sum of single low replacements
(Part V, Section 9.1).
-/
theorem resampling_variance_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (bHi ℓ : ℝ≥0) (hℓ : ℓ < bHi) (hL : 0 < ν (Set.Iic ℓ))
    (B : ℝ) (fn : (ι → ℝ≥0) → ℝ) (hfm : Measurable fn) (hf0 : ∀ τ, 0 ≤ fn τ) (hfB : ∀ τ, fn τ ≤ B) :
    ∑ i : ι, ∫ τ, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i}
        (fun τ => (∫ u, fn (Function.update τ i u) ∂((ν (Set.Iic ℓ))⁻¹ • ν.restrict (Set.Iic ℓ))) -
          fn τ) τ
        ∂(Measure.pi fun _ : ι => ν) ≤
      B * Real.sqrt ((Fintype.card ι : ℝ) *
        ((ν (Set.Ioi bHi)).toReal + (ν (Set.Ioi bHi)).toReal ^ 2 / (ν (Set.Iic ℓ)).toReal)) := by
  exact ResamplingVarianceAux.resampling_variance_bound_aux ν bHi ℓ hℓ hL B fn hfm hf0 hfB

end AhlbergHoffman.Strict.Improvement
