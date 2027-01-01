/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.LiYau.Book.Kernel

/-! # Bounds and logarithmic derivative of the reflection factor -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}

/-- The logarithmic correction on the matching-page branch and zero on other pages. -/
def adjust (N : ℕ) (same : Bool) (v : ℝ) := if same then q N v else 0

theorem q_zero (p : 2 ≤ N) : q N 0 = ((N:ℝ)-2)/2 := by
  have i : 0 < (N:ℝ) := by linarith [pages p]
  simp only [q,reflect,exp_zero,sub_sub_cancel]
  field_simp

theorem q_bounds (p : 2 ≤ N) (b : 0 ≤ v) : 0 ≤ q N v ∧ q N v ≤ ((N:ℝ)-2)/2 := by
  rw [← q_zero p]
  exact ⟨div_nonneg (reflect_bounds p).1 (positive p b).le,
    div_le_div_of_nonneg_left (reflect_bounds p).1 (positive p le_rfl)
      (sub_le_sub_right (Real.exp_le_exp.mpr b) _)⟩

theorem q_mul (p : 2 ≤ N) (b : 0 ≤ v) : q N v * v ≤ 1 := by
  rw [q,div_mul_eq_mul_div,div_le_one (positive p b)]
  linarith [Real.add_one_le_exp v,mul_le_of_le_one_left b (reflect_bounds p).2.le,
    (reflect_bounds p).2]

theorem q_square (p : 2 ≤ N) (b : 0 ≤ v) :
    4*q N v*(1+q N v) ≤ threshold N - 1 := by
  obtain ⟨a,c⟩ := q_bounds p b
  unfold threshold
  nlinarith [pages p]

theorem log_factor (p : 2 ≤ N) (b : 0 ≤ v) (same : Bool) :
    HasDerivAt (fun u => log (factor N same u)) (adjust N same v) v := by
  cases same
  · exact hasDerivAt_const v (log (2/(N:ℝ)))
  have j := ((((hasDerivAt_id' v).neg.exp).const_mul (reflect N)).const_sub 1).log
    (factor_pos p b true).ne'
  apply j.congr_deriv
  apply (div_eq_div_iff (factor_pos p b true).ne' (positive p b).ne').mpr
  simp only [factor,ite_true,Pi.neg_apply,exp_neg]
  have l := exp_pos v
  field_simp

end
end LiYau.Book
