/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row-wise Jensen bound for the logarithm of the determinant -/

public section

namespace Lieb.Frame
open Finset Set MeasureTheory

/-- The average scalar resolvent over interpolation parameters from zero to one. -/
@[expose] noncomputable def averageResolvent (m : ℝ) := ∫ u in (0:ℝ)..1, (1+u*m)⁻¹

theorem resolvent_integrable {m : ℝ} (hm : 0 ≤ m) :
    IntervalIntegrable (fun u => (1+u*m)⁻¹) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.inv₀ (by fun_prop) ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact fun u hu => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.1 hm)).ne'

theorem log_averageResolvent {m : ℝ} (hm : 0 ≤ m) :
    Real.log (1+m) = m * averageResolvent m := by
  have hd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => Real.log (1+t*m)) (m * (1+u*m)⁻¹) u := by
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h : 0 < 1+u*m := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.1 hm)
    simpa [div_eq_mul_inv] using (((hasDerivAt_id' u).mul_const m).const_add 1).log h.ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((resolvent_integrable hm).const_mul m)
  simpa [averageResolvent, intervalIntegral.integral_const_mul] using he.symm

theorem resolvent_tangent {u m x : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    (1+u*m)⁻¹ - (u/(1+u*m)^2)*(x-m) ≤ (1+u*x)⁻¹ := by
  field_simp
  nlinarith [sq_nonneg (u*x-u*m)]

theorem resolvent_jensen {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, w i = 1) :
    averageResolvent (∑ i, w i * x i) ≤ ∑ i, w i * averageResolvent (x i) := by
  let m := ∑ i, w i * x i
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun u => w i * (1+u*x i)⁻¹) volume 0 1 :=
    (resolvent_integrable (hx i)).const_mul _
  unfold averageResolvent
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hi]
  apply intervalIntegral.integral_mono_on zero_le_one (resolvent_integrable hm)
    (by convert IntervalIntegrable.sum _ hi using 1; ext; simp [Finset.sum_apply])
  intro u hu
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (resolvent_tangent hu.1 hm (hx i)) (hw i))
  have he : (∑ i, w i * (x i - m)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, m, sub_self]
  rw [show (∑ i, w i * ((1+u*m)⁻¹ - (u/(1+u*m)^2)*(x i-m))) =
    (∑ i, w i) * (1+u*m)⁻¹ - (u/(1+u*m)^2) * (∑ i, w i * (x i-m)) by
      rw [sum_mul]
      conv_rhs => rhs; rw [mul_sum]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring, he, hs]
  simp [m]

end Lieb.Frame
