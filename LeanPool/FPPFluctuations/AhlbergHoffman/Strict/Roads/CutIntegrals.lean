/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Potential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Tracking

/-! # Integrability at random road cuts

The finite set of incident vertices
dominates the random interpolated calibration. A single edge mean is not used.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

/-- Borel measurable structure on the Euclidean plane. -/
local instance : MeasurableSpace Plane := borel Plane
local instance : BorelSpace Plane := ⟨rfl⟩

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}

theorem integrable_cutPotential {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (t : ℝ) :
    letI := U.sampleMeasurable
    Integrable (fun q => occurrencePotential B q.1 (R.rule q) (cutParameter (R.rule q) t))
      (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  obtain ⟨N, hN⟩ := exists_ae_cut_vertices_mem_box R t
  have hmp : MeasurePreserving Prod.fst (P.prod (Measure.infinitePi U.law)) P :=
    measurePreserving_fst
  have hi : Integrable (fun q : Config × (U.Index → U.Sample) =>
      ∑ z ∈ Calibration.vertexBox N, |B q.1 0 z|) (P.prod (Measure.infinitePi U.law)) :=
    integrable_finsetSum _ fun z _ =>
      (hmp.integrable_comp_of_integrable (hB.integrable 0 z)).abs
  apply hi.mono' (measurable_occurrencePotential hB measurable_fst R.measurable_rule
    (measurable_cutParameter R.measurable_rule t)).aestronglyMeasurable
  filter_upwards [hN] with q hq
  let θ := cutParameter (R.rule q) t - (⌊cutParameter (R.rule q) t⌋ : ℤ)
  let S := ∑ z ∈ Calibration.vertexBox N, |B q.1 0 z|
  have hθ0 : 0 ≤ θ := occurrenceFraction_nonneg _
  have hθ1 : θ ≤ 1 := occurrenceFraction_le_one _
  have h0 : |B q.1 0 ((R.rule q).val.1 ⌊cutParameter (R.rule q) t⌋)| ≤ S :=
    Finset.single_le_sum (fun z _ => abs_nonneg (B q.1 0 z)) hq.1
  have h1 : |B q.1 0 ((R.rule q).val.1 (⌊cutParameter (R.rule q) t⌋ + 1))| ≤ S :=
    Finset.single_le_sum (fun z _ => abs_nonneg (B q.1 0 z)) hq.2
  rw [Real.norm_eq_abs]
  change |(1 - θ) * B q.1 0 ((R.rule q).val.1 ⌊cutParameter (R.rule q) t⌋) +
    θ * B q.1 0 ((R.rule q).val.1 (⌊cutParameter (R.rule q) t⌋ + 1))| ≤ S
  calc
    _ ≤ |(1 - θ) * B q.1 0 ((R.rule q).val.1 ⌊cutParameter (R.rule q) t⌋)| +
        |θ * B q.1 0 ((R.rule q).val.1 (⌊cutParameter (R.rule q) t⌋ + 1))| := abs_add_le _ _
    _ = (1 - θ) * |B q.1 0 ((R.rule q).val.1 ⌊cutParameter (R.rule q) t⌋)| +
        θ * |B q.1 0 ((R.rule q).val.1 (⌊cutParameter (R.rule q) t⌋ + 1))| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ1), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * S + θ * S := add_le_add
      (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hθ1)) (mul_le_mul_of_nonneg_left h1 hθ0)
    _ = _ := by ring

theorem integrable_linear_cut (R : AdmissibleRoad P n frame d r U)
    (h : Plane →L[ℝ] ℝ) (t : ℝ) :
    letI := U.sampleMeasurable
    Integrable (fun q => h (roadCut R q t)) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  have hm := h.continuous.measurable.comp (measurable_roadCut R t)
  apply (integrable_const (‖h‖ * ((n : ℝ) *
    (‖frame.symm.toContinuousLinearMap‖ * |r| + |t| * ‖d‖)))).mono' hm.aestronglyMeasurable
  filter_upwards [ae_roadCut_tracking R] with q hq
  exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_le_of_tracking frame d r t (hq t)) (norm_nonneg _))

/-- Potential at the selected road cut after centering by the supporting functional. -/
def centeredCutPotential (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (R : AdmissibleRoad P n frame d r U) (q : Config × (U.Index → U.Sample)) (t : ℝ) : ℝ :=
  occurrencePotential B q.1 (R.rule q) (cutParameter (R.rule q) t) - h (roadCut R q t)

theorem integrable_centeredCutPotential {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    (R : AdmissibleRoad P n frame d r U) (t : ℝ) :
    letI := U.sampleMeasurable
    Integrable (fun q => centeredCutPotential h B R q t) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  exact (integrable_cutPotential hB R t).sub' (integrable_linear_cut R h t)

end AhlbergHoffman.Strict.Roads
