/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleRoadPairAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux

/-! Coordinate projections of the admissible road pair. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement
namespace RoadFieldPair

/-- A coordinate projection preserving locations, translations, and coordinate laws. -/
structure Projection (V U : PrivateField) where
  /-- The index in the larger field corresponding to each retained coordinate. -/
  index : U.Index → V.Index
  injective : Function.Injective index
  /-- Recover a sample of the retained coordinate from the larger field. -/
  decode : U.Index → V.Sample → U.Sample
  measurable_decode : letI := V.sampleMeasurable; letI := U.sampleMeasurable
    ∀ i, Measurable (decode i)
  map_decode : letI := V.sampleMeasurable; letI := U.sampleMeasurable
    ∀ i, (V.law (index i)).map (decode i) = U.law i
  location : ∀ i, V.location (index i) = U.location i
  shift_index : ∀ z i, index (U.shift z i) = V.shift z (index i)
  shift_decode : ∀ z i, decode (U.shift z i) = decode i

variable {V U : PrivateField}

/-- Project an array of samples to the retained coordinates and decode their values. -/
noncomputable def Projection.inputs (p : Projection V U) (x : V.Index → V.Sample) : U.Index →
  U.Sample :=
  fun i => p.decode i (x (p.index i))

/-- Project the private inputs while retaining the physical edge-weight field. -/
noncomputable def Projection.world (p : Projection V U) (q : Config × (V.Index → V.Sample)) :
    Config × (U.Index → U.Sample) := (q.1, p.inputs q.2)

theorem Projection.measurable_inputs (p : Projection V U) :
    letI := V.sampleMeasurable; letI := U.sampleMeasurable
    Measurable p.inputs := by
  let := V.sampleMeasurable
  let := U.sampleMeasurable
  exact measurable_pi_iff.mpr fun i => (p.measurable_decode i).comp (measurable_pi_apply _)

theorem Projection.measurePreserving_inputs (p : Projection V U) :
    letI := V.sampleMeasurable; letI := U.sampleMeasurable
    MeasurePreserving p.inputs (Measure.infinitePi V.law) (Measure.infinitePi U.law) := by
  let := V.sampleMeasurable
  let := U.sampleMeasurable
  let := V.probability
  let := U.probability
  refine ⟨p.measurable_inputs, ?_⟩
  have hr := infinitePi_map_restrict_comp V.law p.index p.injective
  have hd := Measure.infinitePi_map_pi (fun i => V.law (p.index i)) p.measurable_decode
  rw [show (fun i => (V.law (p.index i)).map (p.decode i)) = U.law from
    funext p.map_decode] at hd
  rw [← hr] at hd
  have hm : Measurable (fun x : U.Index → V.Sample => fun i => p.decode i (x i)) :=
    measurable_pi_iff.mpr fun i => (p.measurable_decode i).comp (measurable_pi_apply i)
  have hrm : Measurable (fun x : V.Index → V.Sample => fun i => x (p.index i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (p.index i)
  exact (Measure.map_map (μ := Measure.infinitePi V.law) hm hrm).symm.trans hd

theorem Projection.measurable_world (p : Projection V U) :
    letI := V.sampleMeasurable; letI := U.sampleMeasurable
    Measurable p.world := by
  let := V.sampleMeasurable
  let := U.sampleMeasurable
  exact measurable_fst.prodMk (p.measurable_inputs.comp measurable_snd)

theorem Projection.measurePreserving_world (p : Projection V U) (P : Measure Config)
  [IsProbabilityMeasure P] :
    letI := V.sampleMeasurable; letI := U.sampleMeasurable
    MeasurePreserving p.world (P.prod (Measure.infinitePi V.law))
      (P.prod (Measure.infinitePi U.law)) := by
  let := V.sampleMeasurable
  let := U.sampleMeasurable
  let := V.probability
  let := U.probability
  exact (MeasurePreserving.id P).prod p.measurePreserving_inputs

theorem Projection.world_shift (p : Projection V U) (z : ℤ × ℤ)
    (q : Config × (V.Index → V.Sample)) :
    p.world (q.1 ∘ Bridge.edgeShift z, q.2 ∘ V.shift z) =
      ((p.world q).1 ∘ Bridge.edgeShift z, (p.world q).2 ∘ U.shift z) := by
  refine Prod.ext (by rfl) ?_
  funext i
  change p.decode i (q.2 (V.shift z (p.index i))) =
    p.decode (U.shift z i) (q.2 (p.index (U.shift z i)))
  rw [p.shift_index, p.shift_decode]

variable {P : Measure Config} [IsProbabilityMeasure P]
    {N : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ}

/-- Reading a road through a local, equivariant projection of private fields. -/
noncomputable def Projection.road (p : Projection V U)
    (R : AdmissibleRoad P N frame d r U) : AdmissibleRoad P N frame d r V where
  period_lattice := R.period_lattice
  rule q := R.rule (p.world q)
  measurable_rule := by
    let := V.sampleMeasurable
    let := U.sampleMeasurable
    exact R.measurable_rule.comp p.measurable_world
  tracking := by
    let := V.sampleMeasurable
    let := U.sampleMeasurable
    exact (p.measurePreserving_world P).quasiMeasurePreserving.ae R.tracking
  locality := by
    let := V.sampleMeasurable
    let := U.sampleMeasurable
    intro a b hab
    apply (R.locality a b hab).comp
    apply measurable_comap_iff.mpr
    let tube : Set Plane := {x | ∃ t ∈ Set.Icc a b, ‖frame (x - t • d)‖ ≤ 10}
    let E : Set Edge := {e | ∃ x y : ℤ × ℤ, e.val = s(x, y) ∧
      ∃ t : unitInterval,
        (1 / (N : ℝ)) • ((1 - (t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) ∈ tube}
    let JU : Set U.Index := {i | (1 / (N : ℝ)) • U.location i ∈ tube}
    let JV : Set V.Index := {i | (1 / (N : ℝ)) • V.location i ∈ tube}
    let e : JU → JV := fun i => ⟨p.index i, by
      change (1 / (N : ℝ)) • V.location (p.index i) ∈ tube
      rw [p.location]
      exact i.property⟩
    let f : ((E → ℝ≥0) × (JV → V.Sample)) → ((E → ℝ≥0) × (JU → U.Sample)) :=
      fun q => (q.1, fun i => p.decode i.val (q.2 (e i)))
    have hf : Measurable f := measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (p.measurable_decode i.val).comp ((measurable_pi_apply (e i)).comp measurable_snd))
    exact hf.comp (comap_measurable
      (fun q : Config × (V.Index → V.Sample) =>
        ((fun e : E => q.1 e.val), fun i : JV => q.2 i.val)))
  covariance := by
    let := V.sampleMeasurable
    let := U.sampleMeasurable
    filter_upwards [(p.measurePreserving_world P).quasiMeasurePreserving.ae R.covariance]
      with q hq
    intro i z hz
    simpa only [p.world_shift z q] using hq i z hz
  finite_period_mean := by
    let := V.sampleMeasurable
    let := U.sampleMeasurable
    intro i
    exact (p.measurePreserving_world P).integrable_comp_of_integrable (R.finite_period_mean i)

theorem Projection.periodMean_road (p : Projection V U)
    (R : AdmissibleRoad P N frame d r U) (h : Plane →L[ℝ] ℝ) :
    periodMean h (p.road R) = periodMean h R := by
  let := V.sampleMeasurable
  let := U.sampleMeasurable
  have hm : Measurable (fun q : Config × (U.Index → U.Sample) =>
      periodExcess h N q.1 (R.rule q) 0) := by
    unfold periodExcess
    exact copyMeasurable_forward h N measurable_fst R.measurable_rule
      (Roads.measurable_cutParameter R.measurable_rule ((0 : ℤ) : ℝ))
      (Roads.measurable_cutParameter R.measurable_rule (((0 : ℤ) : ℝ) + 1))
  have hp := p.measurePreserving_world P
  unfold periodMean
  change (∫ q, periodExcess h N (p.world q).1 (R.rule (p.world q)) 0
    ∂(P.prod (Measure.infinitePi V.law))) = _
  have hi := integral_map (μ := P.prod (Measure.infinitePi V.law)) hp.measurable.aemeasurable
    (f := fun q : Config × (U.Index → U.Sample) => periodExcess h N q.1 (R.rule q) 0)
    hm.aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi.symm

end RoadFieldPair
end AhlbergHoffman.Strict.Improvement
