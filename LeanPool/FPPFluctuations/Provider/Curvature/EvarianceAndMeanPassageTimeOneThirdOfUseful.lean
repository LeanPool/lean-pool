/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Holder
import LeanPool.FPPFluctuations.Curvature.Brownian.Third.Scale
import LeanPool.FPPFluctuations.Curvature.Brownian.Third.Chart
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.MeanExcess.Finw09
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Finw12

/-! Passage-time variance and mean excess on all nonzero lattice displacements (pl:127–131). -/

public section

namespace FPPCurvature.Provider

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- Assembly for `main:size`, conditional on the published A-P3 curvature theorem. -/
theorem evariance_and_mean_passageTime_oneThird_of_useful_of_inputs
    (h_contDiff_two_slopeCost_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
      (minWeight F = 0 → F {0} < 1 / 2) →
      (0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb) →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
      ContDiff ℝ 2 (slopeCost μ) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧ iteratedDeriv 2 (slopeCost μ) t ≤
          C) ∧
        ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
      Integrable (fun ω => (passageTime ω 0 z : ℝ)) P ∧
      ENNReal.ofReal ((c * ‖point z‖ ^ ((1 : ℝ) / 3)) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 3)) ^ 2) ∧
      c * ‖point z‖ ^ ((1 : ℝ) / 3) ≤ (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ∧
      (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ≤ C * ‖point z‖ ^ ((1 : ℝ) / 3) := by
  have hU := UsefulLaw.mk' hexp huse₀ huse
  obtain ⟨cR, CR, hcR, hCR, hthird⟩ :=
    scaleR_oneThird_of_useful_of_inputs h_contDiff_two_slopeCost_of_useful F hU P hP μ hμ
  obtain ⟨cV, CV, hcV, hCV, hvar⟩ := evariance_passageTime_scaleR_bounds F hU P hP μ hμ 1 le_rfl
  obtain ⟨cM, CM, hcM, hCM, hmean⟩ := meanExcess_asymp_sd_passageTime_of_useful F hU P hP μ hμ
  let d := (Real.sqrt 2) ^ ((1 : ℝ) / 3)
  have hd : 0 < d := by dsimp [d]; positivity
  let a := (cV * cR) / d
  let b := CV * CR
  have ha : 0 < a := div_pos (mul_pos hcV hcR) hd
  have hb : 0 < b := mul_pos hCV hCR
  let c := min a (cM * a)
  let C := max b (CM * b)
  have hc : 0 < c := lt_min ha (mul_pos hcM ha)
  have hC : 0 < C := hb.trans_le (le_max_left _ _)
  refine ⟨c, C, hc, hC, fun z hz => ?_⟩
  obtain ⟨n, y, hn, _, hnorm₁, hnorm₂, ht, hround, _, _, hlaw⟩ :=
    chart_endpoint_of_ne_zero F P hP μ hμ hz
  let t := (y : ℝ) / n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hRlo, hRhi⟩ := hthird t ht n hn'
  have hchart := hvar t ht n hn
  rw [hround] at hchart
  obtain ⟨hLp, hVlo, hVhi⟩ := hchart
  have hLpZ := hlaw.memLp_iff.mpr hLp
  let q := ‖point z‖ ^ ((1 : ℝ) / 3)
  let r := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hq : 0 ≤ q := Real.rpow_nonneg (norm_nonneg _) _
  have hrq : r ≤ q := Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm₁ (by norm_num)
  have hqd : q ≤ d * r := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm₂ (by norm_num)
  have hlo : a * q ≤ cV * scaleR μ n t := by
    calc
      a * q ≤ a * (d * r) := mul_le_mul_of_nonneg_left hqd ha.le
      _ = cV * (cR * r) := by
        dsimp only [a]
        rw [← mul_assoc, div_mul_cancel₀ _ hd.ne', mul_assoc]
      _ ≤ cV * scaleR μ n t := mul_le_mul_of_nonneg_left hRlo hcV.le
  have hR : 0 ≤ scaleR μ n t :=
    (mul_nonneg hcR.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hRlo
  have hhi : CV * scaleR μ n t ≤ b * q := by
    calc
      _ ≤ CV * (CR * r) := mul_le_mul_of_nonneg_left hRhi hCV.le
      _ = b * r := (mul_assoc _ _ _).symm
      _ ≤ b * q := mul_le_mul_of_nonneg_left hrq hb.le
  have hvlo : ENNReal.ofReal ((a * q) ^ 2) ≤ evariance (fun ω => (passageTime ω 0 z : ℝ)) P := by
    rw [hlaw.evariance_eq]
    exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg ha.le hq) hlo 2)).trans hVlo
  have hvhi : evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤ ENNReal.ofReal ((b * q) ^ 2) := by
    rw [hlaw.evariance_eq]
    exact hVhi.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_nonneg hCV.le hR) hhi 2))
  obtain ⟨_, hpos, hmlo, hmhi⟩ := hmean z hz
  refine ⟨hLpZ.integrable (by norm_num), ?_, ?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hc.le hq)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hq) 2)).trans hvlo
  · exact hvhi.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hb.le hq)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hq) 2))
  · rw [← hLpZ.ofReal_variance_eq] at hvlo
    have hsd := Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff hpos.le).mp hvlo)
    rw [Real.sqrt_sq (mul_nonneg ha.le hq)] at hsd
    calc
      c * q ≤ (cM * a) * q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq
      _ = cM * (a * q) := mul_assoc _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsd hcM.le).trans hmlo
  · rw [← hLpZ.ofReal_variance_eq] at hvhi
    have hsd := Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg (b * q))).mp hvhi)
    rw [Real.sqrt_sq (mul_nonneg hb.le hq)] at hsd
    calc
      _ ≤ CM * Real.sqrt (variance (fun ω => (passageTime ω 0 z : ℝ)) P) := hmhi
      _ ≤ CM * (b * q) := mul_le_mul_of_nonneg_left hsd hCM.le
      _ = (CM * b) * q := (mul_assoc _ _ _).symm
      _ ≤ C * q := mul_le_mul_of_nonneg_right (le_max_right _ _) hq

/-- **A-P1** (`main:size`). -/
theorem evariance_and_mean_passageTime_oneThird_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
      Integrable (fun ω => (passageTime ω 0 z : ℝ)) P ∧
      ENNReal.ofReal ((c * ‖point z‖ ^ ((1 : ℝ) / 3)) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
      evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 3)) ^ 2) ∧
      c * ‖point z‖ ^ ((1 : ℝ) / 3) ≤ (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ∧
      (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ≤ C * ‖point z‖ ^ ((1 : ℝ) / 3) := by
  refine evariance_and_mean_passageTime_oneThird_of_useful_of_inputs ?_ F hexp huse₀ huse P hP μ hμ
  intro F _ hexp huse₀ huse P _ hP μ hμ
  obtain ⟨hg, _, hbounds⟩ :=
    slopeCost_contDiff_two_of_useful F ⟨hexp, huse₀, huse⟩ P hP μ hμ
  exact ⟨hg, hbounds⟩

end FPPCurvature.Provider
