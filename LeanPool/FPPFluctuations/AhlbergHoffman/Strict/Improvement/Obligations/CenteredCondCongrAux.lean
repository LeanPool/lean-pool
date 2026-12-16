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
# Auxiliary lemmas for `centeredCond_congr`

Merging along two regions with the same trace on `T` and then resampling outside `T` gives the same
world
(`mergeWorld_trace_congr`); hence a variable that is unchanged by resampling outside `T` takes the
same value on the
two merges for almost every pair of worlds (`ae_merge_eq_of_trace`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- Regions with the same trace on `T` agree on `T`. -/
theorem mem_iff_of_inter_eq {I₁ I₂ T : Set Plane} (hT : I₁ ∩ T = I₂ ∩ T) {p : Plane} (hp : p ∈ T) :
    p ∈ I₁ ↔ p ∈ I₂ := by
  constructor
  · intro h
    have : p ∈ I₁ ∩ T := ⟨h, hp⟩
    rw [hT] at this
    exact this.1
  · intro h
    have : p ∈ I₂ ∩ T := ⟨h, hp⟩
    rw [← hT] at this
    exact this.1

/-- Merging along `T` after merging along either of two regions with the same trace on `T` gives the
same world.
-/
theorem mergeWorld_trace_congr {U : PrivateField} {Λ : Type} {I₁ I₂ T : Set Plane}
    (hT : I₁ ∩ T = I₂ ∩ T) (x y z : World U Λ) :
    mergeWorld T (mergeWorld I₁ x y) z = mergeWorld T (mergeWorld I₂ x y) z := by
  classical
  unfold mergeWorld
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases h : edgeMidpoint e ∈ T
    · simp only [h, ite_true, mem_iff_of_inter_eq hT h]
    · simp only [h, ite_false]
  · by_cases h : U.location i ∈ T
    · simp only [h, ite_true, mem_iff_of_inter_eq hT h]
    · simp only [h, ite_false]
  · by_cases h : edgeMidpoint e ∈ T
    · simp only [h, ite_true, mem_iff_of_inter_eq hT h]
    · simp only [h, ite_false]

/-- The world law is a probability measure. -/
theorem isProbabilityMeasure_worldLaw (P : Measure Config) [IsProbabilityMeasure P] (U :
  PrivateField)
    (Λ : Type) :
    letI := worldMeasurableSpace U Λ
    IsProbabilityMeasure (worldLaw P U Λ) := by
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  unfold worldLaw
  infer_instance

/-- For almost every pair of worlds, a variable unchanged by resampling outside `T` takes the same
value on the
merges along two regions with the same trace on `T`. -/
theorem ae_merge_eq_of_trace
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I₁ I₂ T : Set Plane) (Φ : World U Λ → ℝ)
    (hT : I₁ ∩ T = I₂ ∩ T)
    (hloc : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), Φ (mergeWorld T x y) = Φ x) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ z ∂((worldLaw P U Λ).prod (worldLaw P U Λ)),
      Φ (mergeWorld I₁ z.1 z.2) = Φ (mergeWorld I₂ z.1 z.2) := by
  let := worldMeasurableSpace U Λ
  have := isProbabilityMeasure_worldLaw P U Λ
  have h₁ := (mergeWorld_measurePreserving P F hPF U (Λ := Λ) I₁).quasiMeasurePreserving.ae hloc
  have h₂ := (mergeWorld_measurePreserving P F hPF U (Λ := Λ) I₂).quasiMeasurePreserving.ae hloc
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  obtain ⟨w, hw₁, hw₂⟩ := (hz₁.and hz₂).exists
  rw [← hw₁, ← hw₂, mergeWorld_trace_congr hT]

end AhlbergHoffman.Strict.Improvement
