/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Hermite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three-term recurrences of NQR's `ψ_n` and `bar(ψ)_n`

From `He_{n+2}(z) = z He_{n+1}(z) − (n+1) He_n(z)`.
-/

public section

open Polynomial Real

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

private theorem kl_hermite_zero : rbmHermiteReal 0 = 1 := by
  refine Polynomial.funext fun z => ?_
  rw [← aeval_hermite_eq]
  simp

private theorem kl_derivative_hermite (n : ℕ) :
    derivative (rbmHermiteReal (n + 1)) = C ((n : ℝ) + 1) * rbmHermiteReal n := by
  induction n with
  | zero => rw [rbmHermiteReal_succ, kl_hermite_zero]; simp
  | succ n ih =>
    rw [rbmHermiteReal_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih,
      derivative_C_mul]
    conv_rhs => rw [rbmHermiteReal_succ n]
    rw [rbmHermiteReal_succ n]
    simp only [C_add, C_1, Nat.cast_add, Nat.cast_one]
    ring

private theorem kl_eval_hermite (n : ℕ) (z : ℝ) :
    (rbmHermiteReal (n + 2)).eval z =
      z * (rbmHermiteReal (n + 1)).eval z - ((n : ℝ) + 1) * (rbmHermiteReal n).eval z := by
  rw [eval_rbmHermiteReal_succ, kl_derivative_hermite, eval_mul, eval_C]

theorem rbmHermitePsi_zero (t w : ℝ) : rbmHermitePsi t 0 w = rbmHeat t w := by
  simp [rbmHermitePsi]

theorem rbmHermitePsi_one {t : ℝ} (ht : 0 < t) (w : ℝ) :
    t * rbmHermitePsi t 1 w = w * rbmHermitePsi t 0 w := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [rbmHermitePsi, hermite_one, aeval_X, hermite_zero, pow_zero, pow_one, one_mul]
  simp only [map_one, mul_one]
  field_simp
  rw [h2]

theorem rbmHermitePsi_succ_succ {t : ℝ} (ht : 0 < t) (n : ℕ) (w : ℝ) :
    t * rbmHermitePsi t (n + 2) w =
      w * rbmHermitePsi t (n + 1) w - ((n : ℝ) + 1) * rbmHermitePsi t n w := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [rbmHermitePsi, aeval_hermite_eq]
  rw [kl_eval_hermite]
  set e₁ := (rbmHermiteReal (n + 1)).eval (w / Real.sqrt t)
  set e₀ := (rbmHermiteReal n).eval (w / Real.sqrt t)
  set s := Real.sqrt t
  have hp : t * s⁻¹ ^ (n + 2) = s⁻¹ ^ n := by
    rw [← h2, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hs, one_pow, mul_one]
  have hp1 : s⁻¹ ^ (n + 1) * s = s⁻¹ ^ n := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  have hw : w / s * s = w := div_mul_cancel₀ _ hs
  linear_combination (rbmHeat t w * (w / s * e₁ - ((n : ℝ) + 1) * e₀)) * hp -
    (rbmHeat t w * (w / s) * e₁) * hp1 + (s⁻¹ ^ (n + 1) * rbmHeat t w * e₁) * hw

theorem rbmHermitePsiBar_zero (t w : ℝ) : rbmHermitePsiBar t 0 w = 1 := by
  simp [rbmHermitePsiBar]

theorem rbmHermitePsiBar_one {t : ℝ} (ht : 0 < t) (w : ℝ) : rbmHermitePsiBar t 1 w = w := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  simp only [rbmHermitePsiBar, hermite_one, aeval_X, pow_one, Nat.factorial_one, Nat.cast_one]
  field_simp

theorem rbmHermitePsiBar_succ_succ {t : ℝ} (ht : 0 < t) (n : ℕ) (w : ℝ) :
    ((n : ℝ) + 2) * rbmHermitePsiBar t (n + 2) w =
      w * rbmHermitePsiBar t (n + 1) w - t * rbmHermitePsiBar t n w := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [rbmHermitePsiBar, aeval_hermite_eq, Nat.factorial_succ]
  rw [kl_eval_hermite]
  set e₁ := (rbmHermiteReal (n + 1)).eval (w / Real.sqrt t)
  set e₀ := (rbmHermiteReal n).eval (w / Real.sqrt t)
  set s := Real.sqrt t
  rw [← h2]
  push_cast
  field_simp
  ring

theorem continuous_rbmHermitePsi (t : ℝ) (n : ℕ) : Continuous (rbmHermitePsi t n) := by
  unfold rbmHermitePsi rbmHeat
  fun_prop

theorem continuous_rbmHermitePsiBar (t : ℝ) (n : ℕ) : Continuous (rbmHermitePsiBar t n) := by
  unfold rbmHermitePsiBar
  fun_prop

end KPZIdentification.RBM.KernelLimit

end
