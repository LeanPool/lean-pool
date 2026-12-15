/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondL1Aux

/-!
# `L¹` contraction of the centered projection

Source: Part V, Section 4.2 (the centered projection `𝓒_I F = E[F | 𝓕_I] - E F`), used at Part V,
(4.5) ("Consequently
`‖W - E W - 𝓒_I W‖₁ ≤ 2 C β`") and at Part V, Section 4.3 ("`|𝓒_U Q|` bounded by twice the absolute
mean": Jensen). Generic. For every region
`I` and measurable `Φ`, `E |𝓒_I Φ| ≤ 2 E |Φ|` in `[0, ∞]`, with no integrability assumption (if
`E|Φ| = ∞` there is nothing to
prove, otherwise `Φ` is integrable, `|E[Φ | I]| ≤ E[|Φ| | I]` and the `I`-conditional means of `|Φ|`
have mean `E|Φ|`). Proof: triangle inequality, `ofReal (∫ f) ≤ ∫⁻ ofReal f`, Tonelli, and
`mergeWorld_measurePreserving`. Used by `transverseIncrement_centered`, `sameRoad_increment_far`,
`exteriorProjection`,
`markedGauge_increment_transverse` and `windowAux_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The centered projection is a contraction up to a factor `2` in `L¹` (Part V, Section 4.2 and
(4.5)).
-/
theorem centeredCond_L1
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I : Set Plane) (Φ : World U Λ → ℝ)
    (hΦ : letI := worldMeasurableSpace U Λ; Measurable Φ) :
    letI := worldMeasurableSpace U Λ
    ∫⁻ x, ENNReal.ofReal |centeredCond P I Φ x| ∂(worldLaw P U Λ) ≤
      2 * ∫⁻ x, ENNReal.ofReal |Φ x| ∂(worldLaw P U Λ) := by
  exact lintegral_ofReal_abs_centeredCond_le P F hPF U I Φ hΦ

end AhlbergHoffman.Strict.Improvement
