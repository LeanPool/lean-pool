/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.CostReindex
import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Basic.Plane

/-! # Every integer period has the period-zero mean

The exact cost covariance
uses every occurrence, and input stationarity includes the private field.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}

theorem ae_signedPeriod_covariance (h : Plane →L[ℝ] ℝ)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) (z : ℤ × ℤ)
    (hz : toPlane z = (n : ℝ) • ((i : ℝ) • d)) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      signedPeriod h R q i = signedPeriod h R (inputShift U z q) 0 := by
  let := U.sampleMeasurable
  filter_upwards [R.covariance] with q hq
  obtain ⟨k, hv, hc⟩ := hq i z hz
  have hv' : ∀ j : ℤ, (R.rule q).val.1 (j+k) =
      (R.rule (inputShift U z q)).val.1 j + z := by
    simpa only [inputShift, privateShift, Shape.shift_apply] using hv
  have hc' : ∀ t : ℝ, (R.rule q).val.2 (t+k) =
      (R.rule (inputShift U z q)).val.2 t + i := by
    simpa only [inputShift, privateShift, Shape.shift_apply] using hc
  have hcost := roadPeriodCost_reindex q.1 k z i hv' hc' i
  rw [sub_self, show (i : ℝ)+1-i = 1 by ring] at hcost
  have hp0 := cutPoint_translate k i z hv' hc' 0
  have hp1 := cutPoint_translate k i z hv' hc' 1
  simp only [zero_add] at hp0
  rw [add_comm 1] at hp1
  unfold signedPeriod roadCut
  rw [hcost, hp0, hp1]
  simp only [Int.cast_zero, zero_add, add_sub_add_right_eq_sub, inputShift]
  simp only [roadPeriodCost, Int.cast_zero, zero_add]
  rfl

theorem integral_signedPeriod_eq_zeroPeriod {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (h : Plane →L[ℝ] ℝ)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    (∫ q, signedPeriod h R q i ∂(P.prod (Measure.infinitePi U.law))) =
      ∫ q, signedPeriod h R q 0 ∂(P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  obtain ⟨z₀, hz₀⟩ := R.period_lattice
  let z := i • z₀
  have hz : toPlane z = (n : ℝ) • ((i : ℝ) • d) := by
    rw [R418.toPlane_zsmul, hz₀, smul_smul, smul_smul, mul_comm (i : ℝ)]
  calc
    _ = ∫ q, signedPeriod h R (inputShift U z q) 0 ∂(P.prod (Measure.infinitePi U.law)) :=
      integral_congr_ae (ae_signedPeriod_covariance h R i z hz)
    _ = _ := integral_comp_eq (measurePreserving_inputShift hPF U z)
      (integrable_signedPeriod h R 0).aestronglyMeasurable

theorem integral_periodDefect_eq_zeroPeriod {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    (∫ q, periodDefect B R q i ∂(P.prod (Measure.infinitePi U.law))) =
      ∫ q, signedPeriod h R q 0 ∂(P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  rw [← integral_signedPeriod_eq_defect hPF hB R i,
    integral_signedPeriod_eq_zeroPeriod hPF h R i]

/-- Sum of the road's period defects from index `-1` through `200`. -/
def sidePeriodDefect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (R : AdmissibleRoad P n frame d r U) (q : Config × (U.Index → U.Sample)) : ℝ :=
  ∑ k ∈ Finset.Icc (-1) 200, periodDefect B R q k

theorem integrable_sidePeriodDefect {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) :
    letI := U.sampleMeasurable
    Integrable (sidePeriodDefect B R) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  exact integrable_finsetSum _ (fun k _ => integrable_periodDefect hB R k)

theorem integral_sidePeriodDefect {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) :
    letI := U.sampleMeasurable
    (∫ q, sidePeriodDefect B R q ∂(P.prod (Measure.infinitePi U.law))) =
      202 * ∫ q, signedPeriod h R q 0 ∂(P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  unfold sidePeriodDefect
  rw [integral_finsetSum _ (fun k _ => integrable_periodDefect hB R k)]
  simp_rw [integral_periodDefect_eq_zeroPeriod hPF hB R]
  norm_num

end AhlbergHoffman.Strict.Roads
