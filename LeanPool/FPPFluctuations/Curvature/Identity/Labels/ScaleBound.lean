/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! The polylogarithmic bound for the deterministic cut estimate. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- (CG-LABELS) The polylog bound of i:det, given the growth bounds of w:growth. -/
theorem one_add_lagWindow_sq_div_le_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ B₀ : ℝ, 0 ≤ B₀ →
      1 + 4 * lagWindow μ t B₀ (k ^ 20) ((k ^ 19)) ^ 2 / respShift μ k t ≤
        9 * Real.log ((k : ℝ) ^ 20) ^ (2 * B₀) := by
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max 1 (max (Real.exp 1) ((2 / c) ^ 4)))
  refine ⟨k₀, ?_⟩
  intro k hk t ht B₀ hB₀
  have hkR : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hlarge := hk₀.trans hkR
  have hk1 := (le_max_left _ _).trans hlarge
  have hkexp := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hkpow := (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have hkL : (k : ℝ) ≤ (k : ℝ) ^ 19 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk1 (show 1 ≤ 19 by decide))
  have hkN : (k : ℝ) ≤ (k : ℝ) ^ 20 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk1 (show 1 ≤ 20 by decide))
  have hlog : 1 ≤ Real.log ((k : ℝ) ^ 20) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hkexp.trans hkN)
  have hQ : 2 ≤ scaleR μ ((k : ℝ) ^ 19) t := by
    have hbase : 0 ≤ (2 / c) ^ 4 := by positivity
    have hr := Real.rpow_le_rpow hbase
      (hkpow.trans hkL) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 / c)] at hr
    norm_num at hr
    calc
      2 = c * (2 / c) := by field_simp
      _ ≤ c * (((k : ℝ) ^ 19) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hr hc.le
      _ ≤ _ := (hg t ht 1 _ le_rfl (hk1.trans hkL)).2.2
  have hW : 2 ≤ scaleW μ ((k : ℝ) ^ 19) t := by
    unfold scaleW
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ 2]
  have hfloor := Nat.lt_floor_add_one (scaleW μ ((k : ℝ) ^ 19) t)
  have hd : 0 < (respShift μ k t : ℝ) := by
    unfold respShift
    linarith only [hW, hfloor]
  have hWd : scaleW μ ((k : ℝ) ^ 19) t ≤ 2 * (respShift μ k t : ℝ) := by
    unfold respShift
    linarith only [hW, hfloor]
  have hlogpow : 1 ≤ Real.log ((k : ℝ) ^ 20) ^ (2 * B₀) :=
    Real.one_le_rpow hlog (by positivity)
  have hsq :
      (Real.log ((k : ℝ) ^ 20) ^ B₀) ^ 2 = Real.log ((k : ℝ) ^ 20) ^ (2 * B₀) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hlog)]
    norm_num [mul_comm B₀]
  have hlag :
      lagWindow μ t B₀ (k ^ 20) (k ^ 19) ^ 2 =
        Real.log ((k : ℝ) ^ 20) ^ (2 * B₀) * scaleW μ ((k : ℝ) ^ 19) t := by
    rw [lagWindow, Nat.cast_pow, Nat.cast_pow, mul_pow, hsq, scaleW]
  have hratio : 4 * lagWindow μ t B₀ (k ^ 20) (k ^ 19) ^ 2 / respShift μ k t ≤
      8 * Real.log ((k : ℝ) ^ 20) ^ (2 * B₀) := by
    rw [div_le_iff₀ hd, hlag]
    calc
      _ ≤ 4 * (Real.log ((k : ℝ) ^ 20) ^ (2 * B₀) * (2 * (respShift μ k t : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWd (by positivity)) (by norm_num)
      _ = _ := by ring
  linarith only [hratio, hlogpow]

end FPPCurvature
