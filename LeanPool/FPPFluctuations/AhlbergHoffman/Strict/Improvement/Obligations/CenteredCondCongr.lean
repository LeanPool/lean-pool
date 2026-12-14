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
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondCongrAux

/-!
# Centered projections onto regions that agree on the support of the variable

Source: Part V, Section 4.2 ("For a variable supported in `N`, conditioning on `I` integrates
exactly the coordinates outside
`I ∩ N`") and the identity (4.5) (Part V, Section 4.2: `𝓒_I F_X = 𝓒_{U_x} F_X`, "Thus `S_X ∩ I = S_X
∩ U_x`").
Generic. If `Φ` is, almost surely, unchanged when the inputs located outside `T` are resampled, and
two regions `I₁`, `I₂`
have the same trace on `T`, then `𝓒_{I₁} Φ = 𝓒_{I₂} Φ` almost surely. Proof: for almost every `(x,
y, z)`
(`mergeWorld_measurePreserving`) `Φ (mergeWorld I₁ x y) = Φ (mergeWorld T (mergeWorld I₁ x y) z)`
and
`mergeWorld T (mergeWorld I₁ x y) z = mergeWorld T (mergeWorld I₂ x y) z` because `I₁ ∩ T = I₂ ∩ T`;
integrate in `y`.
Used by `markedGauge_increment_transverse`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Regions with the same trace on the support of `Φ` give the same centered projection (Part V,
Section 4.2).
-/
theorem centeredCond_congr
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I₁ I₂ T : Set Plane) (Φ : World U Λ → ℝ)
    (hT : I₁ ∩ T = I₂ ∩ T)
    (hloc : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), Φ (mergeWorld T x y) = Φ x) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ x ∂(worldLaw P U Λ), centeredCond P I₁ Φ x = centeredCond P I₂ Φ x := by
  let := worldMeasurableSpace U Λ
  have := isProbabilityMeasure_worldLaw P U Λ
  have h := Measure.ae_ae_of_ae_prod (ae_merge_eq_of_trace P F hPF U I₁ I₂ T Φ hT hloc)
  filter_upwards [h] with x hx
  unfold centeredCond condMean
  rw [integral_congr_ae hx]

end AhlbergHoffman.Strict.Improvement
