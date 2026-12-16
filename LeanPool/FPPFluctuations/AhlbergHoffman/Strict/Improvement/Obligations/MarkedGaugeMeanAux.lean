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
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The centered conditional mean of an integrable variable (helpers for `markedGauge_mean`)

For an integrable variable `G` of a world and any region `I`, the conditional mean `E[G | 𝓕_I]` is
integrable with
mean `E G`, hence `𝓒_I G = E[G | 𝓕_I] - E G` is integrable with mean zero. The proof pushes
`worldLaw ⊗ worldLaw`
forward by `mergeWorld I` (`mergeWorld_measurePreserving`) and applies Fubini.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux

/-- The conditional mean of an integrable variable is integrable with the same mean. -/
theorem integrable_condMean (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField) {Λ :
      Type}
    (I : Set Plane) (G : World U Λ → ℝ)
    (hG : letI := worldMeasurableSpace U Λ; Integrable G (worldLaw P U Λ)) :
    letI := worldMeasurableSpace U Λ
    Integrable (condMean P I G) (worldLaw P U Λ) ∧
      ∫ x, condMean P I G x ∂(worldLaw P U Λ) = ∫ x, G x ∂(worldLaw P U Λ) := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  have hprob : IsProbabilityMeasure (worldLaw P U Λ) := by
    unfold worldLaw
    infer_instance
  have hm := mergeWorld_measurePreserving P F hPF U (Λ := Λ) I
  have hcomp : Integrable (fun z : World U Λ × World U Λ => G (mergeWorld I z.1 z.2))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    hm.integrable_comp_of_integrable hG
  refine ⟨Integrable.integral_prod_left hcomp, ?_⟩
  have h1 : ∫ z, G (mergeWorld I z.1 z.2) ∂((worldLaw P U Λ).prod (worldLaw P U Λ)) =
      ∫ x, G x ∂(worldLaw P U Λ) := by
    have h := integral_map hm.measurable.aemeasurable (f := G)
      (by rw [hm.map_eq]; exact hG.aestronglyMeasurable)
    rw [hm.map_eq] at h
    exact h.symm
  rw [← h1, integral_prod _ hcomp]
  rfl

/-- The centered conditional mean of an integrable variable is integrable with mean zero. -/
theorem integrable_centeredCond (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField) {Λ :
      Type}
    (I : Set Plane) (G : World U Λ → ℝ)
    (hG : letI := worldMeasurableSpace U Λ; Integrable G (worldLaw P U Λ)) :
    letI := worldMeasurableSpace U Λ
    Integrable (centeredCond P I G) (worldLaw P U Λ) ∧
      ∫ x, centeredCond P I G x ∂(worldLaw P U Λ) = 0 := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  have hprob : IsProbabilityMeasure (worldLaw P U Λ) := by
    unfold worldLaw
    infer_instance
  obtain ⟨h1, h2⟩ := integrable_condMean P F hPF U I G hG
  refine ⟨h1.sub (integrable_const _), ?_⟩
  have e : centeredCond P I G = fun x => condMean P I G x - ∫ y, G y ∂(worldLaw P U Λ) := rfl
  rw [e, integral_sub h1 (integrable_const _), h2]
  simp

end AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux
