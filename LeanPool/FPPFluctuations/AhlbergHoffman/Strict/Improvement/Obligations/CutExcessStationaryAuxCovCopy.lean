/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxCovBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxPeriod
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux

/-!
# Covariance of the copies of the grid roads and of the wall bounds (helpers for
`cutExcess_stationary`)

Source: Part V, Sections 7.1 and 7.3.

* `translate_data`: the copy of the wall `labelShift Δ₁ Δ₂ ℓ'` translated by the whole number of
periods
  `longShift ℓ'.1 Δ₁ Δ₂` along its own direction is the copy of `ℓ'` translated by the lattice
  vector `Δ₁ a + Δ₂ b`
  and relabelled.
* `ae_copyCorr_tr`: almost surely the walk of the wall `labelShift Δ₁ Δ₂ ℓ'` in `x` corresponds
(reindexing of the
  occurrences by an integer, translation of the nominal clock by `longShift`) to the walk of the
  wall `ℓ'` in the
  transformed world `tr a b Δ₁ Δ₂ x`, and so do the marked gauges (`markedGauge_translate`, through
  `LinkLawTranslateAux`).
* `ae_condMean_tr`: conditional means over a region are covariant under the transformation (Fubini
on the merge of
  two independent worlds).
* `ae_wallBound_tr`: almost surely the wall bound of the cell `ζ' + (Δ₁, Δ₂)` at the wall
`labelShift Δ₁ Δ₂ ℓ'` in `x`
  is the wall bound of the cell `ζ'` at the wall `ℓ'` in the transformed world.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux (labelShift)

namespace AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Whole periods of the walls -/

theorem translate_data {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (Δ₁ Δ₂ : ℤ) (ℓ' : Bool × ℤ) :
    ∃ z₁ : ℤ × ℤ,
      toPlane z₁ = (n : ℝ) • (((longShift ℓ'.1 Δ₁ Δ₂ : ℤ) : ℝ) •
        copyDirection g (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ'))) ∧
      (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')).translate z₁ =
        ⟨(gridRoad g n 0 ℓ').isB, (gridRoad g n 0 ℓ').shift + (Δ₁ • a + Δ₂ • b),
          labelShiftEquiv Δ₁ Δ₂ (gridRoad g n 0 ℓ').label⟩ := by
  rcases ℓ' with ⟨_ | _, k⟩
  · have h1 : gridRoad g n 0 (labelShift Δ₁ Δ₂ (false, k)) =
        ⟨false, (k + Δ₂) • b, (false, k + Δ₂)⟩ := GridCornerPotentialMeanAux.gridRoad_false hb (k +
          Δ₂)
    have h2 : gridRoad g n 0 (false, k) = ⟨false, k • b, (false, k)⟩ :=
      GridCornerPotentialMeanAux.gridRoad_false hb k
    refine ⟨Δ₁ • a, ?_, ?_⟩
    · rw [h1]
      change toPlane (Δ₁ • a) = (n : ℝ) • ((Δ₁ : ℝ) • directionA g)
      rw [GridCornerPotentialMeanAux.toPlane_zsmul, ha, smul_comm]
    · rw [h1, h2]
      change (⟨false, (k + Δ₂) • b + Δ₁ • a, (false, k + Δ₂)⟩ : RoadCopy (Bool × ℤ)) =
        ⟨false, k • b + (Δ₁ • a + Δ₂ • b), (false, k + Δ₂)⟩
      congr 1
      module
  · have h1 : gridRoad g n 0 (labelShift Δ₁ Δ₂ (true, k)) =
        ⟨true, (k + Δ₁) • a, (true, k + Δ₁)⟩ := GridCornerPotentialMeanAux.gridRoad_true ha (k + Δ₁)
    have h2 : gridRoad g n 0 (true, k) = ⟨true, k • a, (true, k)⟩ :=
      GridCornerPotentialMeanAux.gridRoad_true ha k
    refine ⟨Δ₂ • b, ?_, ?_⟩
    · rw [h1]
      change toPlane (Δ₂ • b) = (n : ℝ) • ((Δ₂ : ℝ) • directionB g)
      rw [GridCornerPotentialMeanAux.toPlane_zsmul, hb, smul_comm]
    · rw [h1, h2]
      change (⟨true, (k + Δ₁) • a + Δ₂ • b, (true, k + Δ₁)⟩ : RoadCopy (Bool × ℤ)) =
        ⟨true, k • a + (Δ₁ • a + Δ₂ • b), (true, k + Δ₁)⟩
      congr 1
      module

/-- Almost surely the walks and marked gauges of the wall `labelShift Δ₁ Δ₂ ℓ'` in `x` correspond to
those of the wall
`ℓ'` in the transformed world. -/
theorem ae_copyCorr_tr
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (Δ₁ Δ₂ : ℤ) (ℓ' : Bool × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∃ k : ℤ,
      LinkLawTranslateAux.CopyCorr π (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')) (gridRoad g n 0 ℓ') x
        (tr a b Δ₁ Δ₂ π.U x) k (longShift ℓ'.1 Δ₁ Δ₂) (Δ₁ • a + Δ₂ • b) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  obtain ⟨z₁, hz₁, hc⟩ := translate_data ha hb Δ₁ Δ₂ ℓ'
  filter_upwards [LinkLawTranslateAux.ae_corr_translate F hPF p hp hMoment hAtom hμ π
      (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')),
    LinkLawTranslateAux.ae_markedGauge_period F hPF p hp hMoment hAtom hμ π
      (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')) (longShift ℓ'.1 Δ₁ Δ₂) z₁ hz₁] with x hx hg
  obtain ⟨k, hk⟩ := hx _ z₁ hz₁
  have hT := LinkLawTranslateAux.walkCorr_transform π (Δ₁ • a + Δ₂ • b) (labelShiftEquiv Δ₁ Δ₂)
    (gridRoad g n 0 ℓ') x
  rw [← hc] at hT
  have hm : ∀ m : ℤ, markedGauge π (gridRoad g n 0 ℓ') (tr a b Δ₁ Δ₂ π.U x) m =
      markedGauge π ((gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')).translate z₁) x m := fun m => by
    have := LinkLawTranslateAux.markedGauge_transform F hPF p hp hMoment hAtom hμ π (Δ₁ • a + Δ₂ •
    b)
      (labelShiftEquiv Δ₁ Δ₂) (gridRoad g n 0 ℓ') x m
    rw [← hc] at this
    exact this
  refine ⟨k, ⟨?_, hT.weights⟩, fun m => (hg m).symm.trans (hm m).symm⟩
  have := hk.comp hT.walk
  rwa [add_zero, add_zero, zero_add] at this

/-! ### Conditional means -/

theorem measurePreserving_tr
    (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (a b : ℤ × ℤ) (Δ₁ Δ₂ : ℤ) (U : PrivateField) :
    letI := worldMeasurableSpace U (Bool × ℤ)
    MeasurePreserving (tr a b Δ₁ Δ₂ U) (worldLaw P U (Bool × ℤ)) (worldLaw P U (Bool × ℤ)) :=
  GridCornerPotentialMeanAux.measurePreserving_worldTransform P F hPF U
    (GridCornerPotentialMeanAux.labelShift_injective Δ₁ Δ₂) (Δ₁ • a + Δ₂ • b)

/-- Conditional means over corresponding regions are covariant under the transformation of worlds.
-/
theorem ae_condMean_tr
    (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) (a b : ℤ × ℤ) (Δ₁ Δ₂ : ℤ) (I I' : Set Plane)
    (hI : {p | p - toPlane (Δ₁ • a + Δ₂ • b) ∈ I'} = I)
    (H H' : World U (Bool × ℤ) → ℝ)
    (hH' : Measurable[worldMeasurableSpace U (Bool × ℤ), inferInstance] H')
    (h : letI := worldMeasurableSpace U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P U (Bool × ℤ)), H w = H' (tr a b Δ₁ Δ₂ U w)) :
    letI := worldMeasurableSpace U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P U (Bool × ℤ)), condMean P I H x = condMean P I' H' (tr a b Δ₁ Δ₂ U x) := by
  let := worldMeasurableSpace U (Bool × ℤ)
  have hprob := WorldLawIndep.isProbabilityMeasure_worldLaw P U (Bool × ℤ)
  have hΦ := measurePreserving_tr P F hPF a b Δ₁ Δ₂ U
  have hmerge := mergeWorld_measurePreserving_core P F hPF U (Λ := Bool × ℤ) I
  have hxy := hmerge.quasiMeasurePreserving.ae h
  have hx := Measure.ae_ae_of_ae_prod hxy
  filter_upwards [hx] with x hx
  have hmg : ∀ y : World U (Bool × ℤ), tr a b Δ₁ Δ₂ U (mergeWorld I x y) =
      mergeWorld I' (tr a b Δ₁ Δ₂ U x) (tr a b Δ₁ Δ₂ U y) := fun y => by
    unfold tr
    rw [AccessFieldIidAux.worldTransform_mergeWorld, hI]
  have hH : Measurable (fun y : World U (Bool × ℤ) => H' (mergeWorld I' (tr a b Δ₁ Δ₂ U x) y)) :=
    hH'.comp ((WorldLawIndep.measurable_mergeWorld _).comp (measurable_const.prodMk measurable_id))
  have hint := integral_map (μ := worldLaw P U (Bool × ℤ)) hΦ.measurable.aemeasurable
    (φ := tr a b Δ₁ Δ₂ U) hH.aestronglyMeasurable
  rw [hΦ.map_eq] at hint
  unfold condMean
  calc
    ∫ y, H (mergeWorld I x y) ∂(worldLaw P U (Bool × ℤ))
      = ∫ y, H' (tr a b Δ₁ Δ₂ U (mergeWorld I x y)) ∂(worldLaw P U (Bool × ℤ)) :=
        integral_congr_ae hx
    _ = ∫ y, H' (mergeWorld I' (tr a b Δ₁ Δ₂ U x) (tr a b Δ₁ Δ₂ U y))
          ∂(worldLaw P U (Bool × ℤ)) := by
      simp only [hmg]
    _ = ∫ y, H' (mergeWorld I' (tr a b Δ₁ Δ₂ U x) y) ∂(worldLaw P U (Bool × ℤ)) := hint.symm

/-! ### Wall bounds -/

theorem measurable_periodSlope_cov (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (i : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ => periodSlope π c x i) := by
  let _ := worldMeasurableSpace π.U Λ
  have hr := copyMeasurable_walk π c
  have hc (t : ℝ) := Roads.measurable_cutParameter hr t
  have hf (i : ℤ) (j : ℕ) : Measurable (fun x => copyForward π c x i j) :=
    copyMeasurable_forward f.h n measurable_fst hr (hc i) (hc (i + j))
  have hm (i : ℤ) : Measurable (fun x : World π.U Λ => markedGauge π c x i) :=
    measurable_const.sub (copyMeasurable_centered π (gaugeWindow g n c i) (hf i 100))
  exact ((hf i 1).sub (hm (i + 1))).add (hm i)

/-- Almost surely the wall bound of the cell `ζ' + (Δ₁, Δ₂)` at the wall `labelShift Δ₁ Δ₂ ℓ'` is
the wall bound of the
cell `ζ'` at the wall `ℓ'` in the transformed world. -/
theorem ae_wallBound_tr
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (S rObs : ℕ) (Δ₁ Δ₂ : ℤ) (ζ' : ℤ × ℤ) (ℓ' : Bool × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      wallBound π S rObs (ζ' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x =
        wallBound π S rObs ζ' ℓ' (tr a b Δ₁ Δ₂ π.U x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hI : {p | p - toPlane (Δ₁ • a + Δ₂ • b) ∈ observationRegion g n rObs ζ'} =
      observationRegion g n rObs (ζ' + (Δ₁, Δ₂)) := by
    have := AccessFieldIidAux.setOf_sub_mem_observationRegion ha hb rObs (ζ' + (Δ₁, Δ₂)) ζ'
    simpa [AccessFieldIidAux.shiftVec] using this
  have hH' : Measurable (fun y : World π.U (Bool × ℤ) =>
      ∑ j ∈ Finset.Icc (longitudinal ℓ'.1 ζ' - ((S / 2 : ℕ) : ℤ) - 4) (longitudinal ℓ'.1 ζ' + ((S /
      2 : ℕ) : ℤ) + 4),
        |periodSlope π (gridRoad g n 0 ℓ') y j|) :=
    Finset.measurable_sum _ fun j _ => (continuous_abs.measurable.comp (measurable_periodSlope_cov π
    (gridRoad g n 0 ℓ') j))
  have hcov : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
      (∑ j ∈ Finset.Icc (longitudinal (labelShift Δ₁ Δ₂ ℓ').1 (ζ' + (Δ₁, Δ₂)) - ((S / 2 : ℕ) : ℤ) -
      4)
        (longitudinal (labelShift Δ₁ Δ₂ ℓ').1 (ζ' + (Δ₁, Δ₂)) + ((S / 2 : ℕ) : ℤ) + 4),
        |periodSlope π (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')) w j|) =
      ∑ j ∈ Finset.Icc (longitudinal ℓ'.1 ζ' - ((S / 2 : ℕ) : ℤ) - 4) (longitudinal ℓ'.1 ζ' + ((S /
      2 : ℕ) : ℤ) + 4),
        |periodSlope π (gridRoad g n 0 ℓ') (tr a b Δ₁ Δ₂ π.U w) j| := by
    filter_upwards [ae_copyCorr_tr F hPF p hp hMoment hAtom hμ π ha hb Δ₁ Δ₂ ℓ'] with w ⟨k, hk⟩
    have hl : longitudinal (labelShift Δ₁ Δ₂ ℓ').1 (ζ' + (Δ₁, Δ₂)) =
        longitudinal ℓ'.1 ζ' + longShift ℓ'.1 Δ₁ Δ₂ := longitudinal_add ℓ'.1 ζ' Δ₁ Δ₂
    rw [hl, show longitudinal ℓ'.1 ζ' + longShift ℓ'.1 Δ₁ Δ₂ - ((S / 2 : ℕ) : ℤ) - 4 =
        (longitudinal ℓ'.1 ζ' - ((S / 2 : ℕ) : ℤ) - 4) + longShift ℓ'.1 Δ₁ Δ₂ by ring,
      show longitudinal ℓ'.1 ζ' + longShift ℓ'.1 Δ₁ Δ₂ + ((S / 2 : ℕ) : ℤ) + 4 =
        (longitudinal ℓ'.1 ζ' + ((S / 2 : ℕ) : ℤ) + 4) + longShift ℓ'.1 Δ₁ Δ₂ by ring,
      sum_Icc_add (fun j => |periodSlope π (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')) w j|)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinkLawTranslateAux.periodSlope_corr hk j]
  have hcm := ae_condMean_tr P F hPF π.U a b Δ₁ Δ₂ _ _ hI _ _ hH' hcov
  filter_upwards [hcm] with x hx
  unfold wallBound
  rw [hx]

end AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux
