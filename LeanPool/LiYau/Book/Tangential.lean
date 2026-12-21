/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LeanPool.LiYau.Book.Derivatives

/-! # The tangential log gradient on each page -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
variable {x y : Page d}

theorem tangential (same : Bool) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) (b : 0 ≤ y.2) :
    HasFDerivAt (fun w : Base d => log (page N same t x (w,y.2)))
      ((-1 / (2*t)) • innerSL ℝ (y.1-x.1)) y.1 := by
  have e : (fun w : Base d => log (page N same t x (w,y.2))) =
      fun w => -dim d/2 * log (4*π*t) +
        ((-1/(4*t)) • (‖w-x.1‖^2 + gap same x.2 y.2 ^ 2)) +
          log (factor N same (x.2*y.2/t)) := by
    ext w
    rw [page,log_value d h (factor_pos p (div_nonneg (mul_nonneg a b) h.le) same),smul_eq_mul]
    ring
  rw [e]
  have z := (((((hasFDerivAt_id (𝕜 := ℝ) y.1).sub_const x.1).norm_sq.add_const
    (gap same x.2 y.2 ^ 2)).const_smul (-1/(4*t))).const_add
      (-dim d/2 * log (4*π*t))).add_const (log (factor N same (x.2*y.2/t)))
  convert! z using 1
  ext w
  simp
  ring

theorem tangential_sq (same : Bool) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) (b : 0 ≤ y.2) :
    ‖fderiv ℝ (fun w : Base d => log (page N same t x (w,y.2))) y.1‖^2 =
      ‖y.1-x.1‖^2/(4*t^2) := by
  rw [(tangential same p h a b).fderiv,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

end
end LiYau.Book
