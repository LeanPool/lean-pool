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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# The `L¹` bound of the centered projection

The world law is a probability measure (a product of probability measures). The conditional mean
`condMean P I Φ x` is bounded in `ℝ≥0∞`-norm by the integral of `‖Φ (mergeWorld I x ·)‖ₑ`, whose
mean over `x` is
`∫⁻ ‖Φ‖ₑ` by Tonelli and `mergeWorld_measurePreserving`. The triangle inequality for
`𝓒_I Φ = E[Φ | 𝓕_I] - E Φ` then gives `E |𝓒_I Φ| ≤ 2 E |Φ|`, with no integrability assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The world law is a probability measure. -/
theorem worldLaw_isProbabilityMeasure
    (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) (Λ : Type) :
    letI := worldMeasurableSpace U Λ
    IsProbabilityMeasure (worldLaw P U Λ) := by
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  unfold worldLaw
  infer_instance

/-- The mean over `x` of the mean over `y` of `‖Φ (mergeWorld I x y)‖ₑ` is the mean of `‖Φ‖ₑ`. -/
theorem lintegral_lintegral_enorm_mergeWorld
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I : Set Plane) (Φ : World U Λ → ℝ)
    (hΦ : letI := worldMeasurableSpace U Λ; Measurable Φ) :
    letI := worldMeasurableSpace U Λ
    ∫⁻ x, ∫⁻ y, ‖Φ (mergeWorld I x y)‖ₑ ∂(worldLaw P U Λ) ∂(worldLaw P U Λ) =
      ∫⁻ x, ‖Φ x‖ₑ ∂(worldLaw P U Λ) := by
  let _ := worldMeasurableSpace U Λ
  have := worldLaw_isProbabilityMeasure P U Λ
  have hmp := mergeWorld_measurePreserving P F hPF U (Λ := Λ) I
  have hmeas : Measurable fun z : World U Λ × World U Λ => ‖Φ (mergeWorld I z.1 z.2)‖ₑ :=
    hΦ.eNorm.comp hmp.measurable
  calc ∫⁻ x, ∫⁻ y, ‖Φ (mergeWorld I x y)‖ₑ ∂(worldLaw P U Λ) ∂(worldLaw P U Λ)
      = ∫⁻ z, ‖Φ (mergeWorld I z.1 z.2)‖ₑ ∂((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
        (lintegral_prod _ hmeas.aemeasurable).symm
    _ = ∫⁻ x, ‖Φ x‖ₑ ∂(worldLaw P U Λ) :=
        hmp.lintegral_comp (f := fun x : World U Λ => ‖Φ x‖ₑ) hΦ.eNorm

/-- The centered projection is a contraction up to a factor `2` in `L¹`, in `ℝ≥0∞`. -/
theorem lintegral_ofReal_abs_centeredCond_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I : Set Plane) (Φ : World U Λ → ℝ)
    (hΦ : letI := worldMeasurableSpace U Λ; Measurable Φ) :
    letI := worldMeasurableSpace U Λ
    ∫⁻ x, ENNReal.ofReal |centeredCond P I Φ x| ∂(worldLaw P U Λ) ≤
      2 * ∫⁻ x, ENNReal.ofReal |Φ x| ∂(worldLaw P U Λ) := by
  let _ := worldMeasurableSpace U Λ
  have := worldLaw_isProbabilityMeasure P U Λ
  have hpoint : ∀ x, ENNReal.ofReal |centeredCond P I Φ x| ≤
      (∫⁻ y, ‖Φ (mergeWorld I x y)‖ₑ ∂(worldLaw P U Λ)) + ‖∫ y, Φ y ∂(worldLaw P U Λ)‖ₑ := by
    intro x
    rw [← Real.eNorm_eq_ofReal_abs]
    calc ‖centeredCond P I Φ x‖ₑ
        ≤ ‖condMean P I Φ x‖ₑ + ‖∫ y, Φ y ∂(worldLaw P U Λ)‖ₑ := eNorm_sub_le
      _ ≤ _ := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
  have hmean : ‖∫ y, Φ y ∂(worldLaw P U Λ)‖ₑ ≤ ∫⁻ x, ‖Φ x‖ₑ ∂(worldLaw P U Λ) :=
    eNorm_integral_le_lintegral_eNorm _
  calc ∫⁻ x, ENNReal.ofReal |centeredCond P I Φ x| ∂(worldLaw P U Λ)
      ≤ ∫⁻ x, ((∫⁻ y, ‖Φ (mergeWorld I x y)‖ₑ ∂(worldLaw P U Λ)) +
          ‖∫ y, Φ y ∂(worldLaw P U Λ)‖ₑ) ∂(worldLaw P U Λ) := lintegral_mono hpoint
    _ = (∫⁻ x, ∫⁻ y, ‖Φ (mergeWorld I x y)‖ₑ ∂(worldLaw P U Λ) ∂(worldLaw P U Λ)) +
          ‖∫ y, Φ y ∂(worldLaw P U Λ)‖ₑ := by
        rw [lintegral_add_right _ measurable_const]
        simp
    _ = (∫⁻ x, ‖Φ x‖ₑ ∂(worldLaw P U Λ)) + ‖∫ y, Φ y ∂(worldLaw P U Λ)‖ₑ := by
        rw [lintegral_lintegral_enorm_mergeWorld P F hPF U I Φ hΦ]
    _ ≤ (∫⁻ x, ‖Φ x‖ₑ ∂(worldLaw P U Λ)) + ∫⁻ x, ‖Φ x‖ₑ ∂(worldLaw P U Λ) := by gcongr
    _ = 2 * ∫⁻ x, ENNReal.ofReal |Φ x| ∂(worldLaw P U Λ) := by
        rw [two_mul]
        simp only [Real.eNorm_eq_ofReal_abs]

end AhlbergHoffman.Strict.Improvement
