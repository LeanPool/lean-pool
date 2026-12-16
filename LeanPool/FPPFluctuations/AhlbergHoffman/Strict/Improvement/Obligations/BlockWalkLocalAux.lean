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
# Helpers for `blockWalk_local`

A larger region only enlarges the set of unchanged inputs: if a variable `f` is almost surely
unchanged when the
inputs outside `I₁` are replaced by an independent copy, then it is almost surely unchanged when the
inputs outside
any larger region `I₂ ⊇ I₁` are replaced (`ae_ae_mergeWorld_mono`). It is used to run the two halves
of the locality
of the block walks (the primary chain and the alternative paths) with a common radius.

* `mergeWorld_mergeWorld_of_subset`: merging first along `I₂` and then along `I₁ ⊆ I₂` ignores the
intermediate copy.
* `ae_ae_mergeWorld_mono`: monotonicity of the locality statement in the region (the world law is
preserved by
  `mergeWorld`, `mergeWorld_measurePreserving`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkLocalAux

variable {U : PrivateField} {Λ : Type}

/-- Merging along `I₂` and then along a smaller region `I₁` ignores the intermediate copy. -/
theorem mergeWorld_mergeWorld_of_subset {I₁ I₂ : Set Plane} (h : I₁ ⊆ I₂) (x y y' : World U Λ) :
    mergeWorld I₁ (mergeWorld I₂ x y) y' = mergeWorld I₁ x y' := by
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases hm : edgeMidpoint e ∈ I₁
    · simp [mergeWorld, hm, h hm]
    · simp [mergeWorld, hm]
  · by_cases hm : U.location i ∈ I₁
    · simp [mergeWorld, hm, h hm]
    · simp [mergeWorld, hm]
  · by_cases hm : edgeMidpoint e ∈ I₁
    · simp [mergeWorld, hm, h hm]
    · simp [mergeWorld, hm]

/-- The locality of a variable is monotone in the region: if `f` is almost surely unchanged when the
inputs outside `I₁`
are replaced by an independent copy, the same holds for every larger region `I₂`. -/
theorem ae_ae_mergeWorld_mono
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {β : Type*} (f : World U Λ → β) {I₁ I₂ : Set Plane} (h : I₁ ⊆ I₂)
    (hf : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), f (mergeWorld I₁ x y) = f x) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), f (mergeWorld I₂ x y) = f x := by
  let _ := worldMeasurableSpace U Λ
  have hprob : IsProbabilityMeasure (worldLaw P U Λ) := by
    let := U.sampleMeasurable
    let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
    unfold worldLaw
    infer_instance
  have hmp := mergeWorld_measurePreserving P F hPF U (Λ := Λ) I₂
  have h2 : ∀ᵐ p ∂((worldLaw P U Λ).prod (worldLaw P U Λ)), ∀ᵐ y' ∂(worldLaw P U Λ),
      f (mergeWorld I₁ (mergeWorld I₂ p.1 p.2) y') = f (mergeWorld I₂ p.1 p.2) :=
    hmp.quasiMeasurePreserving.ae hf
  have h3 := Measure.ae_ae_of_ae_prod h2
  filter_upwards [hf, h3] with x hx hx'
  filter_upwards [hx'] with y hy
  obtain ⟨y', h4, h5⟩ := (hx.and hy).exists
  rw [mergeWorld_mergeWorld_of_subset h] at h5
  rw [← h5, h4]

end AhlbergHoffman.Strict.Improvement.BlockWalkLocalAux
