/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Scalar Log -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Function Set intervalIntegral
open scoped Topology Interval

namespace C182Infinite

/-- Continuous second-order regularization of t−1−log t on the positive axis.
Unlike the quotient expression, this definition agrees at t=1 by inspection. -/
def logReg (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, t / (1 + t*(x-1))

private theorem denominator_floor {a t x : ℝ} (ha : a ≤ 1) (hx : a ≤ x)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : a ≤ 1 + t*(x-1) := by
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hx),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha)]

private theorem denominator_pos {t x : ℝ} (hx : 0 < x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1+t*(x-1) :=
  (lt_min (by norm_num : (0:ℝ) < 1) hx).trans_le
    (denominator_floor (min_le_left _ _) (min_le_right _ _) ht)

theorem logReg_one : logReg 1 = (1/2 : ℝ) := by
  norm_num [logReg,integral_id]

theorem logReg_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ logReg x := by
  unfold logReg
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact div_nonneg ht.1.le (denominator_pos hx ⟨ht.1.le,ht.2⟩).le

theorem logReg_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt logReg x := by
  unfold logReg
  let c := min 1 (x/2)
  have hcp : 0 < c := lt_min (by norm_num) (by linarith)
  have hcx : c ≤ x/2 := min_le_right _ _
  have hc1 : c ≤ 1 := min_le_left _ _
  apply intervalIntegral.continuousAt_of_dominated_interval (μ:=volume) (bound := fun _ => c⁻¹)
  · exact Eventually.of_forall fun y =>
      (show Measurable (fun t : ℝ => t / (1+t*(y-1))) by fun_prop).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show x/2 < x by linarith)] with y hy
    exact Eventually.of_forall fun t ht => by
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      have hden := denominator_floor hc1 (hcx.trans hy.le) (t:=t) ⟨ht.1.le,ht.2⟩
      rw [Real.norm_of_nonneg (div_nonneg ht.1.le (hcp.trans_le hden).le),← one_div]
      apply (div_le_div_iff₀ (hcp.trans_le hden) hcp).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hcp.le]
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht => by
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      exact continuousAt_const.div (by fun_prop)
        (denominator_pos hx ⟨ht.1.le,ht.2⟩).ne'

/-- Exact scalar factorization, including the continuous value at unity. -/
theorem logReg_mul_square {x : ℝ} (hx : 0 < x) :
    logReg x * (x-1)^2 = x-1-Real.log x := by
  let s := x-1
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) : 0 < 1+t*s := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact denominator_pos hx ht
  have hc : ContinuousOn (fun t : ℝ => s/(1+t*s)) (Set.uIcc (0:ℝ) 1) :=
    continuousOn_const.div (by fun_prop) fun t ht => (hd t ht).ne'
  have hFTC :
      (∫ t in (0:ℝ)..1, s/(1+t*s)) = Real.log x := by
    have hDiff (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun r : ℝ => Real.log (1+r*s)) (s/(1+t*s)) t := by
      have h := (((hasDerivAt_id t).mul_const s).const_add (1:ℝ))
      have h' := (Real.hasDerivAt_log (hd t ht).ne').comp t h
      simpa only [Function.comp_def,id_eq,one_mul,div_eq_mul_inv,mul_comm] using h'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff hc.intervalIntegrable]
    simp only [one_mul,zero_mul,add_zero,Real.log_one,sub_zero]
    rw [show 1+s = x by dsimp [s]; ring]
  change (∫ t in (0:ℝ)..1, t/(1+t*s)) * s^2 = s-Real.log x
  calc
    _ = ∫ t in (0:ℝ)..1, s^2 * (t/(1+t*s)) := by
      rw [intervalIntegral.integral_const_mul,mul_comm]
    _ = ∫ t in (0:ℝ)..1, s - s/(1+t*s) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hn : 1+s*t ≠ 0 := by simpa only [mul_comm s t] using (hd t ht).ne'
      change s^2 * (t/(1+t*s)) = s-s/(1+t*s)
      rw [mul_comm t s]
      field_simp [hn]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hc.intervalIntegrable,hFTC]
      simp

theorem logReg_eq_quotient {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) :
    logReg x = (x-1-Real.log x)/(x-1)^2 :=
  (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr h1))).mpr (logReg_mul_square hx)

end C182Infinite
