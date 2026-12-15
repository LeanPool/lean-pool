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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondCongrAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Helpers for `sameRoad_increment_far`

* `mergeWorld_empty`: merging along the empty region returns the second world.
* `centeredCond_eq_zero_of_local`: a variable that is almost surely unchanged by resampling the
inputs outside `T` has
  vanishing centered projection onto every region disjoint from `T`.
* `centeredCond_add_ae`: the centered projection is additive on integrable variables, almost surely.
* `measurePreserving_world_fst`: the physical weights of a world have law `P`.
* `copyCut_mono`: the marked cuts of a copy are ordered by nominal level.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.SameRoadIncrementFarAux

variable {U : PrivateField} {Λ : Type}

/-- Merging along the empty region returns the second world. -/
theorem mergeWorld_empty (x y : World U Λ) : mergeWorld ∅ x y = y := by
  classical
  unfold mergeWorld
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · simp
  · simp
  · simp

/-- The physical weights of a world have law `P`. -/
theorem measurePreserving_world_fst (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField)
    (Λ : Type) :
    MeasurePreserving (fun x : World U Λ => x.1) (worldLaw P U Λ) P := by
  have : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  unfold worldLaw
  exact measurePreserving_fst

/-- A variable that is almost surely unchanged when the inputs outside `T` are resampled has
vanishing centered
projection onto every region `R` with `R ∩ T = ∅`. -/
theorem centeredCond_eq_zero_of_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (R T : Set Plane) (hRT : R ∩ T = ∅)
    (Φ : World U Λ → ℝ)
    (hloc : ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), Φ (mergeWorld T x y) = Φ x) :
    ∀ᵐ x ∂(worldLaw P U Λ), centeredCond P R Φ x = 0 := by
  have := isProbabilityMeasure_worldLaw P U Λ
  have h := Measure.ae_ae_of_ae_prod
    (ae_merge_eq_of_trace P F hPF U R ∅ T Φ (by rw [hRT]; simp) hloc)
  filter_upwards [h] with x hx
  unfold centeredCond condMean
  simp only [mergeWorld_empty] at hx
  rw [integral_congr_ae hx, sub_self]

/-- The centered projection is additive on integrable variables, almost surely. -/
theorem centeredCond_add_ae
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (R : Set Plane) (Φ D : World U Λ → ℝ)
    (hΦ : Integrable Φ (worldLaw P U Λ)) (hD : Integrable D (worldLaw P U Λ)) :
    ∀ᵐ x ∂(worldLaw P U Λ),
      centeredCond P R (fun w => Φ w + D w) x = centeredCond P R Φ x + centeredCond P R D x := by
  have := isProbabilityMeasure_worldLaw P U Λ
  have hmp := mergeWorld_measurePreserving P F hPF U (Λ := Λ) R
  have h1 : Integrable (fun z : World U Λ × World U Λ => Φ (mergeWorld R z.1 z.2))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    (hmp.integrable_comp hΦ.aestronglyMeasurable).2 hΦ
  have h2 : Integrable (fun z : World U Λ × World U Λ => D (mergeWorld R z.1 z.2))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    (hmp.integrable_comp hD.aestronglyMeasurable).2 hD
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx1 hx2
  unfold centeredCond condMean
  rw [integral_add hx1 hx2, integral_add hΦ hD]
  ring

/-- Marked cuts of a copy are ordered. -/
theorem copyCut_mono {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {s t : ℝ}
    (hst : s ≤ t) : copyCut π c x s ≤ copyCut π c x t :=
  Roads.monotone_cutParameter (copyWalk π c x) hst

end AhlbergHoffman.Strict.Improvement.SameRoadIncrementFarAux
