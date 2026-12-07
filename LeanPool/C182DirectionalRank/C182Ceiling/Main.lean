/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Budget.Main
public import LeanPool.C182DirectionalRank.C182LargeR.Normalized
public import LeanPool.C182DirectionalRank.C182Infinite.DiagonalTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Main -/

@[expose] public section
noncomputable section

open MeasureTheory ContinuousLinearMap Set
open scoped Interval InnerProductSpace CStarAlgebra ENNReal

namespace C182Ceiling

open C182Infinite C182TriadOp C182Budget C182LargeR U22V

private theorem logReg_le_of_half {x : ℝ} (hx : 1 / 2 ≤ x) : logReg x ≤ 2 := by
  have hden (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1/2 ≤ 1+t*(x-1) := by
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hx),ht.2]
  have hc : ContinuousOn (fun t : ℝ => t/(1+t*(x-1))) (Icc 0 1) := by
    apply continuous_id.continuousOn.div (by fun_prop)
    intro t ht
    exact (lt_of_lt_of_le (by norm_num) (hden t ht)).ne'
  unfold logReg
  calc
    _ ≤ ∫ _ : ℝ in (0:ℝ)..1, (2:ℝ) := by
      refine intervalIntegral.integral_mono_on (μ:=volume) (by norm_num)
        (ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) (by norm_num) hc)
        intervalIntegrable_const ?_
      intro t ht
      apply (div_le_iff₀ ((show (0:ℝ) < 1/2 by norm_num).trans_le (hden t ht))).mpr
      linarith only [ht.2,hden t ht]
    _ = 2 := by norm_num

/-- The continuous quotient of t−1−log t by (t−1)² uses only logarithmic
growth in the lower spectral endpoint. No upper spectral endpoint is needed. -/
theorem logReg_le_log_floor {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hbx : b ≤ x) :
    logReg x ≤ 4 * (1-Real.log b) := by
  have hx : 0<x := hb.trans_le hbx
  have hlog := Real.log_nonpos hb.le hb1
  by_cases hhalf : 1/2 ≤ x
  · exact (logReg_le_of_half hhalf).trans (by linarith)
  push Not at hhalf
  have hval := logReg_mul_square hx
  have hcomp := (Real.log_le_log_iff hb hx).mpr hbx
  have hsq : 1/4 ≤ (x-1)^2 := by nlinarith only [hhalf, sq_nonneg (x-1/2)]
  have hw := mul_le_mul_of_nonneg_left hsq (logReg_nonneg hx)
  nlinarith only [hw,hval,hcomp,hhalf]

section Operator
variable {H I : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- CFC attaches the scalar logarithmic loss to the actual fixed-radius
trace, retaining the quadratic Hilbert–Schmidt budget. -/
theorem regularizedTrace_log_floor (e : HilbertBasis I ℂ H) (B : End H)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hf : ∀ x ∈ spectrum ℝ B, b ≤ x)
    (hA : hsEnergy e (B - 1) ≠ ⊤) :
    regularizedTrace e B ≤ 4*(1-Real.log b) * (hsEnergy e (B-1)).toReal := by
  let c := 4*(1-Real.log b)
  have hc : 0≤c := by dsimp [c]; linarith [Real.log_nonpos hb.le hb1]
  let Q : End H := cfc (fun x => Real.sqrt (logReg x)) B
  have hQ : ‖Q‖ ≤ Real.sqrt c := by
    apply norm_cfc_le (Real.sqrt_nonneg _)
    intro x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (logReg_le_log_floor hb hb1 (hf x hx))
  have hQsq : ‖Q‖^2 ≤ c := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hQ 2
    rwa [Real.sq_sqrt hc] at h
  have hh : hsEnergy e (logWeight B) ≤ ENNReal.ofReal (‖Q‖^2)*hsEnergy e (B-1) :=
    hsEnergy_comp_left e Q (B-1)
  have hn : ENNReal.ofReal (‖Q‖^2)*hsEnergy e (B-1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  have hw := logWeight_finite e B hA
  unfold regularizedTrace
  calc
    _ ≤ (ENNReal.ofReal (‖Q‖^2)*hsEnergy e (B-1)).toReal :=
      (ENNReal.toReal_le_toReal hw hn).mpr hh
    _ = ‖Q‖^2 * (hsEnergy e (B-1)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    _ ≤ c*(hsEnergy e (B-1)).toReal := mul_le_mul_of_nonneg_right hQsq ENNReal.toReal_nonneg

end Operator

end C182Ceiling
