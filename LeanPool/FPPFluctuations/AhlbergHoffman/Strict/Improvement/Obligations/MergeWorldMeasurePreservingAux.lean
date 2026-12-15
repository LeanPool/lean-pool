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
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.IIDPermutation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAuxBasic

/-!
# Merging two independent worlds along a region

The world law is `P ⊗ ⨂_ℓ (⨂_i U.law i ⊗ P)` over the labels `ℓ`. By `IsIIDWeights`, `P` is the
product law
of the edge weights. Merging along a region `I` selects each coordinate from the first or the second
world
according to the location of the coordinate, so it is built from coordinatewise selections:
`measurePreserving_mergeConfig` (the physical weights, or a label's private copy of them),
`measurePreserving_mergePrivate` (a label's private array), then `measurePreserving_mergeLabel`
(their product),
and finally `mergeWorld_measurePreserving_core`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- Merging two independent weight configurations along a region has the law of the weights. -/
theorem measurePreserving_mergeConfig
    (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (I : Set Plane) :
    open scoped Classical in
    MeasurePreserving
      (fun a : Config × Config => fun e : Edge => if edgeMidpoint e ∈ I then a.1 e else a.2 e)
      (P.prod P) P := by
  classical
  have hP : P = Measure.infinitePi fun _ : Edge => F := eq_infinitePi_of_iIndepFun hPF.1 hPF.2
  rw [hP]
  exact measurePreserving_infinitePi_merge (fun _ : Edge => F)
    (fun e a => if edgeMidpoint e ∈ I then a.1 else a.2)
    (fun e => measurePreserving_select F (edgeMidpoint e ∈ I))

/-- Merging two independent private arrays along a region has the law of a private array. -/
theorem measurePreserving_mergePrivate (U : PrivateField) (I : Set Plane) :
    open scoped Classical in
    letI := U.sampleMeasurable
    letI : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
    MeasurePreserving
      (fun a : (U.Index → U.Sample) × (U.Index → U.Sample) =>
        fun i : U.Index => if U.location i ∈ I then a.1 i else a.2 i)
      ((Measure.infinitePi U.law).prod (Measure.infinitePi U.law)) (Measure.infinitePi U.law) := by
  classical
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  exact measurePreserving_infinitePi_merge U.law
    (fun i a => if U.location i ∈ I then a.1 else a.2)
    (fun i => measurePreserving_select (U.law i) (U.location i ∈ I))

/-- Merging two independent label inputs along a region has the law of a label input. -/
theorem measurePreserving_mergeLabel
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) (I : Set Plane) :
    open scoped Classical in
    letI := U.sampleMeasurable
    letI : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
    MeasurePreserving
      (fun z : LabelInput U × LabelInput U =>
        ((fun i : U.Index => if U.location i ∈ I then z.1.1 i else z.2.1 i),
          (fun e : Edge => if edgeMidpoint e ∈ I then z.1.2 e else z.2.2 e)))
      (((Measure.infinitePi U.law).prod P).prod ((Measure.infinitePi U.law).prod P))
      ((Measure.infinitePi U.law).prod P) := by
  classical
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  exact measurePreserving_prod_merge (Measure.infinitePi U.law) P _ _
    (measurePreserving_mergePrivate U I) (measurePreserving_mergeConfig P F hPF I)

/-- Merging two independent worlds along a region has the world law (Part V, Section 4.2). -/
theorem mergeWorld_measurePreserving_core
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I : Set Plane) :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving (fun z : World U Λ × World U Λ => mergeWorld I z.1 z.2)
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) (worldLaw P U Λ) := by
  classical
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hΛ := measurePreserving_infinitePi_merge
    (fun _ : Λ => (Measure.infinitePi U.law).prod P)
    (fun _ z => ((fun i : U.Index => if U.location i ∈ I then z.1.1 i else z.2.1 i),
      (fun e : Edge => if edgeMidpoint e ∈ I then z.1.2 e else z.2.2 e)))
    (fun _ => measurePreserving_mergeLabel P F hPF U I)
  exact measurePreserving_prod_merge P (Measure.infinitePi fun _ : Λ => (Measure.infinitePi
    U.law).prod P) _
    _ (measurePreserving_mergeConfig P F hPF I) hΛ

end AhlbergHoffman.Strict.Improvement
