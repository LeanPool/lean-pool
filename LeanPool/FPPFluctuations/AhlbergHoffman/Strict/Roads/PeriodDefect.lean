/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.PeriodMean

/-! # Expected road defect and signed period mean

The correction between
these two integrable quantities has mean zero, and defects are nonnegative.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}

/-- Road cost over one period minus the supporting functional of the period displacement. -/
def signedPeriod (h : Plane →L[ℝ] ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample)) (i : ℤ) : ℝ :=
  roadPeriodCost q.1 (R.rule q) i - h (roadCut R q (i + 1) - roadCut R q i)

/-- Road cost over one period minus the corresponding potential increment. -/
def periodDefect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (R : AdmissibleRoad P n frame d r U) (q : Config × (U.Index → U.Sample)) (i : ℤ) : ℝ :=
  roadPeriodCost q.1 (R.rule q) i -
    (occurrencePotential B q.1 (R.rule q) (cutParameter (R.rule q) (i + 1)) -
      occurrencePotential B q.1 (R.rule q) (cutParameter (R.rule q) i))

theorem signedPeriod_eq_defect_add_correction (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample)) (i : ℤ) :
    signedPeriod h R q i = periodDefect B R q i +
      (centeredCutPotential h B R q (i + 1) - centeredCutPotential h B R q i) := by
  simp only [signedPeriod, periodDefect, centeredCutPotential, map_sub]
  ring

theorem integrable_signedPeriod (h : Plane →L[ℝ] ℝ)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    Integrable (fun q => signedPeriod h R q i) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  have hh := (integrable_linear_cut R h (i + 1)).sub' (integrable_linear_cut R h i)
  simp_rw [← map_sub] at hh
  exact (R.finite_period_mean i).sub' hh

theorem integrable_periodDefect {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    Integrable (fun q => periodDefect B R q i) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  exact (R.finite_period_mean i).sub'
    ((integrable_cutPotential hB R (i + 1)).sub' (integrable_cutPotential hB R i))

theorem ae_periodDefect_nonneg {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ i : ℤ, 0 ≤ periodDefect B R q i := by
  let := U.sampleMeasurable
  filter_upwards [ae_period_calibration_le_cost hB R] with q hq
  exact fun i => sub_nonneg.2 (hq i)

theorem integral_signedPeriod_eq_defect {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    (∫ q, signedPeriod h R q i ∂(P.prod (Measure.infinitePi U.law))) =
      ∫ q, periodDefect B R q i ∂(P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  simp_rw [signedPeriod_eq_defect_add_correction h B]
  rw [integral_add (integrable_periodDefect hB R i)
    ((integrable_centeredCutPotential hB R (i + 1)).sub'
      (integrable_centeredCutPotential hB R i)),
    integral_centeredCut_sub_eq_zero hPF hB R i, add_zero]

theorem integral_signedPeriod_nonneg {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    0 ≤ ∫ q, signedPeriod h R q i ∂(P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  rw [integral_signedPeriod_eq_defect hPF hB R i]
  exact integral_nonneg_of_ae (by
    filter_upwards [ae_periodDefect_nonneg hB R] with q hq using hq i)

end AhlbergHoffman.Strict.Roads
