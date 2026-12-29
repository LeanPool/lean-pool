/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.CutIntegrals
import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Basic.Plane

/-! # The random-cut period identity

The cut correction is
integrable and has constant mean along every integer road period.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
variable {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}

theorem ae_centeredCut_covariance (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) (z : ℤ × ℤ)
    (hz : toPlane z = (n : ℝ) • ((i : ℝ) • d)) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      centeredCutPotential h B R q i = B q.1 0 z - h (toPlane z) +
        centeredCutPotential h B R (inputShift U z q) 0 := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (j : U.Index) := U.probability j
  have hmp : MeasurePreserving Prod.fst (P.prod (Measure.infinitePi U.law)) P :=
    measurePreserving_fst
  filter_upwards [R.covariance, hmp.quasiMeasurePreserving.ae hB.identities] with q hq hω
  have hh := hq i z hz
  have hh' : ∃ k : ℤ,
      (∀ j : ℤ, (R.rule q).val.1 (j + k) = (R.rule (inputShift U z q)).val.1 j + z) ∧
      ∀ t : ℝ, (R.rule q).val.2 (t + k) = (R.rule (inputShift U z q)).val.2 t + i := by
    simpa only [inputShift, privateShift, Shape.shift_apply] using hh
  obtain ⟨k, hv, hc⟩ := hh'
  have hcut := cutParameter_translate k i hc 0
  simp only [zero_add] at hcut
  have hpot := occurrencePotential_reindex hω.1 hω.2.2 k z hv
    (cutParameter (R.rule (inputShift U z q)) 0)
  rw [← hcut] at hpot
  have hpoint := cutPoint_translate k i z hv hc 0
  simp only [zero_add] at hpoint
  unfold centeredCutPotential roadCut
  rw [hpot, hpoint, map_add]
  change _ = _ + (occurrencePotential B (Shape.shift z q.1) _ _ - _)
  ring

theorem integral_centeredCut_eq_zeroCut {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    (∫ q, centeredCutPotential h B R q i ∂(P.prod (Measure.infinitePi U.law))) =
      ∫ q, centeredCutPotential h B R q 0 ∂(P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (j : U.Index) := U.probability j
  obtain ⟨z₀, hz₀⟩ := R.period_lattice
  let z := i • z₀
  have hz : toPlane z = (n : ℝ) • ((i : ℝ) • d) := by
    rw [R418.toPlane_zsmul, hz₀, smul_smul, smul_smul, mul_comm (i : ℝ)]
  have hmp : MeasurePreserving Prod.fst (P.prod (Measure.infinitePi U.law)) P :=
    measurePreserving_fst
  have hmps := measurePreserving_inputShift hPF U z
  have hi0 := integrable_centeredCutPotential hB R 0
  have his : Integrable (fun q => centeredCutPotential h B R (inputShift U z q) 0)
      (P.prod (Measure.infinitePi U.law)) := hmps.integrable_comp_of_integrable hi0
  have hib0 : Integrable (fun q : Config × (U.Index → U.Sample) => B q.1 0 z)
      (P.prod (Measure.infinitePi U.law)) := hmp.integrable_comp_of_integrable (hB.integrable 0 z)
  have hib := hib0.sub' (integrable_const (h (toPlane z)))
  have hbase : (∫ q : Config × (U.Index → U.Sample), B q.1 0 z - h (toPlane z)
      ∂(P.prod (Measure.infinitePi U.law))) = 0 := by
    rw [integral_sub hib0 (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have he := integral_map (μ := P.prod (Measure.infinitePi U.law))
      hmp.measurable.aemeasurable (hB.measurable 0 z).aestronglyMeasurable
    rw [hmp.map_eq, hB.mean, sub_zero] at he
    rw [← he, sub_self]
  calc
    _ = ∫ q, B q.1 0 z - h (toPlane z) + centeredCutPotential h B R (inputShift U z q) 0
        ∂(P.prod (Measure.infinitePi U.law)) :=
      integral_congr_ae (ae_centeredCut_covariance hB R i z hz)
    _ = (∫ q, B q.1 0 z - h (toPlane z) ∂(P.prod (Measure.infinitePi U.law))) +
        ∫ q, centeredCutPotential h B R (inputShift U z q) 0
          ∂(P.prod (Measure.infinitePi U.law)) := integral_add hib his
    _ = _ := by
      rw [hbase, zero_add]
      exact integral_comp_eq hmps hi0.aestronglyMeasurable

theorem integral_centeredCut_sub_eq_zero {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (i : ℤ) :
    letI := U.sampleMeasurable
    (∫ q, centeredCutPotential h B R q (i + 1) - centeredCutPotential h B R q i
      ∂(P.prod (Measure.infinitePi U.law))) = 0 := by
  let := U.sampleMeasurable
  have hi1 := integral_centeredCut_eq_zeroCut hPF hB R (i + 1)
  simp only [Int.cast_add, Int.cast_one] at hi1
  rw [integral_sub (integrable_centeredCutPotential hB R (i + 1))
    (integrable_centeredCutPotential hB R i), hi1,
    integral_centeredCut_eq_zeroCut hPF hB R i, sub_self]

end AhlbergHoffman.Strict.Roads
