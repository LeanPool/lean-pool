/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Gaussian

/-! # Gaussian time derivatives and a uniform bound on compact time windows -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

/-- The time derivative of the Gaussian at a fixed squared distance. -/
def rate (d : ℕ) (t D : ℝ) :=
  gaussian d t D * (-dim d / (2*t) + D / (4*t^2))

theorem gauss_deriv (d : ℕ) (h : 0 < t) (D : ℝ) :
    HasDerivAt (fun s => gaussian d s D) (rate d t D) t := by
  have a := (hasDerivAt_id' t).const_mul (4*π)
  have b := (a.log (by positivity)).const_mul (-dim d/2)
  have c := (hasDerivAt_const t (-D)).div ((hasDerivAt_id' t).const_mul 4) (by positivity)
  have e (s : ℝ) (i : 0 < s) : gaussian d s D =
      exp (-dim d/2 * log (4*π*s) + -D/(4*s)) := by
    rw [gaussian,Real.exp_add,Real.rpow_def_of_pos (by positivity),mul_comm (log _)]
  refine ((b.add c).exp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h] with s i
    exact e s i
  rw [rate,e t h]
  simp only [Pi.add_apply,Pi.div_apply]
  congr 1
  have := Real.pi_pos
  field_simp
  ring

theorem dim_pos (d : ℕ) : 0 < dim d := by unfold dim;positivity

theorem rate_bound (d : ℕ) (h : 0 < t) (b : 0 ≤ D) :
    |rate d t D| ≤ ((dim d/2+2)/t * scaleCost d 2) * gaussian d (2*t) D := by
  have p := dim_pos d
  have q := scale_pos d (by norm_num : (0:ℝ) < 2)
  have j := gauss_pos d h D
  have a := gauss_pos d (by positivity : 0 < 2*t) D
  have z : gaussian d t D ≤ scaleCost d 2 * gaussian d (2*t) D := by
    rw [gauss_double d h]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  rw [rate,abs_mul,abs_of_pos j]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) j.le)
  rw [neg_div,abs_neg,abs_of_pos (by positivity : 0 < dim d / (2*t)),
    abs_of_nonneg (by positivity : 0 ≤ D / (4*t^2))]
  convert add_le_add (mul_le_mul_of_nonneg_right z
    (by positivity : 0 ≤ dim d/(2*t)))
    (div_le_div_of_nonneg_right (displacement d h D) (by positivity : 0 ≤ 4*t^2)) using 1
  · ring
  field_simp
  ring

theorem window (d : ℕ) (h : 0 < t) (a : t / 2 < s) (b : s < 2 * t) (i : 0 ≤ D) :
    gaussian d (2*s) D ≤ scaleCost d 4 * gaussian d (4*t) D := by
  have p := dim_pos d
  have q : 0 < s := by linarith
  have z : (4*π*t)^(-dim d/2) = scaleCost d 4 * (4*π*(4*t))^(-dim d/2) := by
    rw [scaleCost,show 4*π*(4*t) = 4*(4*π*t) by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4)
      (by positivity),← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 4),
      show dim d/2 + -dim d/2 = 0 by ring,Real.rpow_zero,one_mul]
  rw [gaussian,gaussian,← mul_assoc (scaleCost d 4),← z]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left i (by positivity) (by linarith)

end
end LiYau.Book
