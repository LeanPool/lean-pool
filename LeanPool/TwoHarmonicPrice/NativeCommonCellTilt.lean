/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCommonCellHaar

/-! Transport the actual stationary density and physical-time path through the common source. -/
@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector.Common
open StationaryExp SpeedChange.OneSided

variable (L : ℝ) [Fact (0 < L)] (d : AddCircle L →ᵇ ℝ) {ι : Type*} [Fintype ι] (i : ι)
  (b m e : ℝ)

/-- Weights the joint Haar and Brownian law by the pulled-back selector density. -/
def tilt (ι : Type*) [Fintype ι] : Measure (Horizontal × BlockNoise ι (Fin 2)) :=
  (haar.prod blockNoiseLaw).withDensity (fun x => ENNReal.ofReal (density L d x.1))

theorem tilt_prob (ι : Type*) [Fintype ι] (d0 : ∀ x, 0 ≤ d x)
    (hd : (∫ x in 0..L, d (x : AddCircle L)) = L) : IsProbabilityMeasure (tilt L d ι) := by
  have h :
    Integrable (fun y : Horizontal × BlockNoise ι (Fin 2) => density L d y.1)
      (haar.prod blockNoiseLaw) :=
    ((density L d).integrable haar).comp_fst _
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ←
    ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun y => d0 (scale L y.1.2)),
    integral_fun_fst (density L d), probReal_univ, one_smul, density_mass L d hd,
    ENNReal.ofReal_one]

attribute [-instance] torusLiftedTrajectoryMeasurableSpace in
theorem project_tilt (d0 : ∀ x, 0 ≤ d x) (hd : (∫ x in 0..L, d (x : AddCircle L)) = L) :
    MeasurePreserving (project L i b m e) (tilt L d ι) (upperCellClockSourceLaw L d b m e) := by
  let μ := nativeUpperCellStationaryLaw L b m e
  let w : UpperCellTrajectory L → ℝ≥0∞ := fun p => ENNReal.ofReal (upperCellPathDensity L d p)
  let _ := tilt_prob L d ι d0 hd
  have hm := project_preserves L i b m e
  have wm : Measurable w := (upperCellPathDensity L d).continuous.measurable.ennreal_ofReal
  have eq : (tilt L d ι).map (project L i b m e) = μ.withDensity w := by
    change _ = (nativeUpperCellStationaryLaw L b m e).withDensity w
    rw [← hm.map_eq]
    ext s hs
    rw [map_apply hm.measurable hs, tilt, withDensity_apply _ (hm.measurable hs),
      withDensity_apply _ hs, setLIntegral_map hs wm hm.measurable]
    apply setLIntegral_congr_fun (hm.measurable hs)
    intro z _
    change ENNReal.ofReal (d (scale L z.1.2)) = ENNReal.ofReal (d (start L z.1 1))
    rw [start_hidden]
  have mass : (μ.withDensity w) univ = 1 := by
    rw [← eq, map_apply hm.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  refine ⟨hm.measurable, eq.trans ?_⟩
  change _ = ((μ.withDensity w) univ)⁻¹ • (μ.withDensity w)
  rw [mass, inv_one, one_smul]

variable {lo : ℝ} (hl : 0 < lo) (h : ∀ x, lo ≤ d x)

/-- Constructs the chosen cell trajectory and applies its density clock. -/
def projectTime :=
  upperCellTimeChangedTrajectory L d hl h ∘ project L i b m e

theorem projectTime_preserves (hd : (∫ x in 0..L, d (x : AddCircle L)) = L) :
    MeasurePreserving (projectTime L d i b m e hl h) (tilt L d ι)
      (nativeUpperCellTimeChangedTrajectoryLaw L d hl h b m e) := by
  have xi :
    @MeasurePreserving (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L))
      Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L))
      (upperCellTimeChangedTrajectory L d hl h) (upperCellClockSourceLaw L d b m e)
      (nativeUpperCellTimeChangedTrajectoryLaw L d hl h b m e) :=
    @MeasurePreserving.mk _ _ Prod.instMeasurableSpace
      (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) _ _ _
      (measurable_upperCellTimeChangedTrajectory L d hl h) rfl
  exact
    @MeasurePreserving.comp _ (UpperCellTrajectory L)
      (TorusLiftedTrajectory (upperCellPeriod L)) _ Prod.instMeasurableSpace
      (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) _ _ _ _ _ xi
      (project_tilt L d i b m e (fun x => hl.le.trans (h x)) hd)

end C201.AppendixB.Selector.Common
