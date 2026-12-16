/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Contact.Iter.Step
import LeanPool.FPPFluctuations.Curvature.Contact.Defs.API

/-! Rate flatness implies the quantitative contact bound (pl:636–638). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem contactIter_majorant_le_normalized {a h : ℝ} (ha : 0 < a) (hh : 2 ≤ h) :
    contactIterMajorant a 8 h ≤ Real.exp ((2 : ℝ) ^ a * 8 * h / Real.log (2 + h) ^ a) := by
  have hh₀ : 0 < h := by linarith
  have hl : 0 < Real.log h := Real.log_pos (by linarith)
  have hl' : 0 < Real.log (2 + h) := Real.log_pos (by linarith)
  have hsq : 2 + h ≤ h ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ h - 2 by linarith) (show 0 ≤ h + 1 by linarith)]
  have hlog : Real.log (2 + h) / 2 ≤ Real.log h := by
    have H := Real.log_le_log (show 0 < 2 + h by positivity) hsq
    rw [Real.log_pow] at H
    push_cast at H
    linarith
  have hpow : contactIterB a h ≤ (2 : ℝ) ^ a / Real.log (2 + h) ^ a := by
    calc
      _ ≤ (Real.log (2 + h) / 2) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlog (by linarith)
      _ = _ := by
        rw [Real.div_rpow hl'.le (by norm_num), Real.rpow_neg hl'.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, div_eq_inv_mul]
  unfold contactIterMajorant
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 8 * (((2 : ℝ) ^ a / Real.log (2 + h) ^ a) * h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hh₀.le) (by norm_num)
    _ = _ := by ring

/-- `d:imp` (pl:636–638): `R_K` implies `cts_a` for each `0 < a < K`. -/
theorem contactBound_of_rateFlat (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K a : ℝ) (ha : 0 < a) (haK : a < K) (hR : RateFlat P μ K) :
    ContactBound P μ a := by
  intro κ hκ
  obtain ⟨h₀, hh₀, hmajor⟩ :=
    contactMass_le_two_majorant F hU P hP μ hμ K a ha haK hR κ hκ
  let C := max (2 + 2 * contactIterMajorant a 8 h₀) ((2 : ℝ) ^ a * 8)
  have hCsmall : 2 + 2 * contactIterMajorant a 8 h₀ ≤ C := le_max_left _ _
  have hClarge : (2 : ℝ) ^ a * 8 ≤ C := le_max_right _ _
  have hCtwo : 2 ≤ C :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.exp_nonneg _))).trans hCsmall
  have hC : 0 < C := by linarith
  refine ⟨C, hC, fun k N hk hN S T G H f hST hf h hh => ?_⟩
  have hmass := hmajor k N hk hN S T G H f hST hf
  have hhpos := zero_lt_one.trans_le hh
  have hden : 0 < Real.log (2 + h) ^ a := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  by_cases hlarge : h₀ ≤ h
  · apply (hmass h hlarge).trans
    rw [contactIterW, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hW := contactIter_majorant_le_normalized ha (h := h) (by linarith only [hh₀, hlarge])
    have hExp : Real.exp ((2 : ℝ) ^ a * 8 * h / Real.log (2 + h) ^ a) ≤
        Real.exp (C * h / Real.log (2 + h) ^ a) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hClarge hhpos.le) hden.le)
    exact mul_le_mul hCtwo (hW.trans hExp) (Real.exp_nonneg _) hC.le
  · have hm := FPPCurvature.corContactMass_mono P k N S T G H f (le_of_not_ge hlarge)
    apply (hm.trans (hmass h₀ le_rfl)).trans
    rw [contactIterW, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C := (le_add_of_nonneg_left (by norm_num)).trans hCsmall
      _ ≤ _ := le_mul_of_one_le_right hC.le (Real.one_le_exp (by positivity))

end FPPCurvature
