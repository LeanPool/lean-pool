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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAux
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The tower property of the conditional mean on the inputs in a region

The pair `(x, y) ↦ mergeWorld I x y` pushes `worldLaw ⊗ worldLaw` to `worldLaw`
(`mergeWorld_measurePreserving_core`). For `G` bounded, measurable and depending only on the inputs
located in `I`,
and `H` integrable, the function `(x, y) ↦ G (mergeWorld I x y) * H (mergeWorld I x y)` is
integrable for the product
law, and Fubini gives
`∫ G * condMean I H = ∫∫ G x * H (mergeWorld I x y) = ∫∫ G (mergeWorld I x y) * H (mergeWorld I x y)
= ∫ G * H`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CondMeanTowerAux

/-- The tower property in the form `E[G · E[H | 𝓕_I]] = E[G H]` for `G` depending only on the inputs
in `I`.
-/
theorem integral_mul_condMean_eq
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I : Set Plane)
    (H G : World U Λ → ℝ) :
    letI := worldMeasurableSpace U Λ
    Integrable H (worldLaw P U Λ) → Measurable G → (∃ C : ℝ, ∀ x, |G x| ≤ C) →
    (∀ x y, G (mergeWorld I x y) = G x) →
    ∫ x, G x * H x ∂(worldLaw P U Λ) = ∫ x, G x * condMean P I H x ∂(worldLaw P U Λ) := by
  intro hH hG hbd hloc
  let _ := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hprob : IsProbabilityMeasure (worldLaw P U Λ) := by
    unfold worldLaw
    infer_instance
  have hmp := mergeWorld_measurePreserving_core P F hPF U (Λ := Λ) I
  obtain ⟨C, hC⟩ := hbd
  have hGH : Integrable (fun x => G x * H x) (worldLaw P U Λ) :=
    hH.bdd_mul hG.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  have hint : Integrable (fun z : World U Λ × World U Λ =>
      G (mergeWorld I z.1 z.2) * H (mergeWorld I z.1 z.2))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    hmp.integrable_comp_of_integrable (g := fun x => G x * H x) hGH
  have hcomp : ∫ z, G (mergeWorld I z.1 z.2) * H (mergeWorld I z.1 z.2)
      ∂((worldLaw P U Λ).prod (worldLaw P U Λ)) = ∫ x, G x * H x ∂(worldLaw P U Λ) := by
    have := integral_map hmp.measurable.aemeasurable
      (f := fun x : World U Λ => G x * H x) (by
        rw [hmp.map_eq]
        exact hGH.aestronglyMeasurable)
    rw [hmp.map_eq] at this
    exact this.symm
  rw [← hcomp, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [condMean, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hloc x y]

end AhlbergHoffman.Strict.Improvement.CondMeanTowerAux
