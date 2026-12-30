/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationTails
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.CorSavings.Trials
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationScale
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements

/-! Mean cost and the closing displacement in the concatenation at pl:563–565. -/

public section

open MeasureTheory Set CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem tilt_meanTime_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (z : Vertex 1) :
    meanTime P z ≤ (2 * weightMean F) * ‖point z‖ := by
  obtain ⟨b, hb, hi⟩ := hexp
  have hd : (l1Dist 0 z : ℝ) ≤ 2 * ‖point z‖ := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using l1Dist_zero_le_norm_point z
  exact (IsIIDWeights.integral_passageTime_le hP (integrable_coe_of_exp hb hi) 0 z).trans
    ((mul_le_mul_of_nonneg_right hd (weightMean_nonneg F)).trans_eq (by ring))

/-- The time constant is bounded at lattice displacements by the mean cost of a coordinate path. -/
theorem tilt_timeConstant_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (z : Vertex 1) :
    μ.val (point z) ≤ (2 * weightMean F) * ‖point z‖ :=
  (le_meanTime (IsIIDWeights.measurePreserving_translate hP)
    (integrable_passageTime_of_exp F hexp P hP) hμ z).trans (tilt_meanTime_le F hexp P hP z)

private theorem tilt_half_of_norm_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (q : Vertex 1) {r : ℝ} (hr : 0 < r) (hq : ‖point q‖ ≤ r) :
    (2 : ℝ≥0∞)⁻¹ ≤ P (corFreeEvent 0 q (r * (4 * weightMean F + 1))) := by
  let L : ℝ := 4 * weightMean F + 1
  have hm := weightMean_nonneg F
  have ht : 0 < r * L := mul_pos hr (by dsimp only [L]; linarith only [hm])
  apply corSavings_measure_half_of_compl (corFreeEvent_measurable 0 q _)
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) (by norm_num)).mp
  rw [ENNReal.toReal_inv]
  norm_num
  apply le_of_mul_le_mul_left _ ht
  change r * L * (P (corFreeEvent 0 q (r * L))ᶜ).toReal ≤ r * L * (1 / 2)
  have hsub : (corFreeEvent 0 q (r * L))ᶜ ⊆ {ω | r * L ≤ (passageTime ω 0 q : ℝ)} :=
    by
      intro ω h
      change ¬ (passageTime ω 0 q : ℝ) ≤ r * L at h
      exact (lt_of_not_ge h).le
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P (fun ω => NNReal.coe_nonneg (passageTime ω 0 q)))
    (integrable_passageTime_of_exp F hexp P hP 0 q) (r * L)
  calc
    _ ≤ r * L * (P {ω | r * L ≤ (passageTime ω 0 q : ℝ)}).toReal :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)) ht.le
    _ ≤ meanTime P q := hmark
    _ ≤ (2 * weightMean F) * r :=
      (tilt_meanTime_le F hexp P hP q).trans (mul_le_mul_of_nonneg_left hq (mul_nonneg (by
        norm_num) (weightMean_nonneg F)))
    _ ≤ _ := by dsimp only [L]; linarith only [hr]

/-- A nearby lattice block has a controlled time constant and a cheap closing displacement. -/
theorem tilt_cost_and_close (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (d w : Vertex 1) (n r : ℕ) (hr : 0 < r)
    (hnear : ‖point w - ((n : ℝ) / r) • point d‖ ≤ 1) :
    μ.val (point w) ≤ (n : ℝ) / r * μ.val (point d) + 2 * weightMean F ∧
      (2 : ℝ≥0∞)⁻¹ ≤ P (corFreeEvent 0 (n • d - r • w) ((r : ℝ) * (4 * weightMean F + 1))) := by
  let q := n • d - r • w
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have he : point q = (n : ℝ) • point d - (r : ℝ) • point w := by
    simp only [q, point_sub, point_nsmul]
  have hq : ‖point q‖ ≤ (r : ℝ) := by
    rw [he, show (n : ℝ) • point d - (r : ℝ) • point w =
        (r : ℝ) • (((n : ℝ) / r) • point d - point w) by
      rw [smul_sub, smul_smul, show (r : ℝ) * (n / r) = n by field_simp],
      norm_smul, Real.norm_natCast, norm_sub_rev]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnear hr'.le
  refine ⟨?_, tilt_half_of_norm_le F hexp P hP q hr' hq⟩
  have hμq := (tilt_timeConstant_le F hexp P hP μ hμ q).trans
    (mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) (weightMean_nonneg F)))
  have hdiff := μ.val.norm_sub_map_le_sub ((n : ℝ) • point d) ((r : ℝ) • point w)
  rw [← he, map_smul_eq_mul, map_smul_eq_mul, Real.norm_natCast, Real.norm_natCast] at hdiff
  apply le_of_mul_le_mul_left _ hr'
  rw [mul_add, ← mul_assoc, show (r : ℝ) * (n / r) = n by field_simp]
  linarith only [(neg_le_abs _).trans (hdiff.trans hμq)]

end FPPCurvature
