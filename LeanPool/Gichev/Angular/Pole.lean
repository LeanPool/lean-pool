/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Determinant

/-! Derivatives along two orthonormal great circles through the north pole. -/

@[expose] public section
noncomputable section
open Real Polynomial Finset
namespace ForgetDB.Harmonics.Angular

variable {n : ℕ}

/-- A signed geodesic coordinate. For a negative signed radius move the
azimuth by π so the same point has the conventional nonnegative radius. -/
def along (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  f (cos s) (if 0 ≤ sin s then t else t + π)

/-- Jacobian in the X and Y unit tangent directions. -/
def J (f g : ℝ → ℝ → ℝ) : ℝ :=
  deriv (along f 0) 0 * deriv (along g (π / 2)) 0 -
  deriv (along f (π / 2)) 0 * deriv (along g 0) 0

/-- The determinant moment divided by the Jacobian in tangent coordinates at the pole. -/
def weight (A B : Fin n → Coeff) : ℝ := moment A B / J (harmonic A) (harmonic B)

/-- The pole weight scaled by half the degree-n Laplace eigenvalue `n * (n + 1)`. -/
def normalized (A B : Fin n → Coeff) : ℝ := lambda n / 2 * weight A B

theorem mode_shift (a : Coeff) (k : ℕ) (t : ℝ) :
    mode a k (t + π) = (-1 : ℝ) ^ k * mode a k t := by
  unfold mode
  rw [mul_add, cos_add, sin_add, cos_nat_mul_pi, sin_nat_mul_pi]
  ring

theorem signed_path (A : Fin n → Coeff) (t : ℝ) : along (harmonic A) t =
    fun s => wave A 1 (radialPart 1 (sin s) (cos s)) t := by
  funext s
  have hr : radius (cos s) = |sin s| := by
    rw [radius, ← eq_sub_iff_add_eq.mpr (sin_sq_add_cos_sq s), sqrt_sq_eq_abs]
  unfold along harmonic wave
  refine sum_congr rfl fun i _ => ?_
  unfold amplitude radialPart
  rw [hr]
  by_cases hs : 0 ≤ sin s
  · rw [ite_eq_left hs, abs_of_nonneg hs]
  · rw [ite_eq_right hs, abs_of_neg (not_le.mp hs), mode_shift, neg_pow]
    have h : (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ (i.val + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      _ = ((-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ (i.val + 1)) *
          (sin s ^ (i.val + 1) * (q i).eval (cos s) * mode (A i) (i.val + 1) t) := by ring
      _ = _ := by rw [h, one_mul]

variable [NeZero n]

theorem term_derivative (i : Fin n) :
    HasDerivAt (fun s => radialPart 1 (sin s) (cos s) i)
      (if i = 0 then (q i).eval 1 else 0) 0 := by
  have hp := ((hasDerivAt_sin 0).pow (i.val + 1)).mul
    (((q i).hasDerivAt (cos 0)).comp 0 (hasDerivAt_cos 0))
  unfold radialPart
  convert hp using 1
  · rfl
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, zero_pow (Fin.val_ne_zero_iff.mpr hi)]

theorem directional_derivative (A : Fin n → Coeff) (t : ℝ) :
    HasDerivAt (along (harmonic A) t) ((q (0 : Fin n)).eval 1 * mode (A 0) 1 t) 0 := by
  rw [signed_path]
  have h := HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) (fun i _ =>
    (term_derivative i).mul_const (mode (A i) (i.val + 1) t))
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, Fin.val_zero, zero_add] at h
  exact h

theorem first_square (n : ℕ) [NeZero n] :
    ((q (0 : Fin n)).eval 1) ^ 2 = N n * (lambda n / 2) := by
  let d := n - 1
  have hn : (d : ℝ) + 1 = n := by
    have := NeZero.ne n
    exact_mod_cast (show d + 1 = n by unfold d; omega)
  have parity : ((base d 1).eval (-1)) ^ 2 = ((base d 1).eval 1) ^ 2 := by
    rw [base_parity, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have he := (base_orthogonal d 0).endpoint parity (base_norm d 1)
  change ((base d 1).eval 1) ^ 2 = _
  rw [he, N, lambda, ← hn]
  ring

theorem jacobian_formula (A B : Fin n → Coeff) :
    J (harmonic A) (harmonic B) = N n * (lambda n / 2) * det (A 0) (B 0) := by
  unfold J
  rw [(directional_derivative A _).deriv, (directional_derivative B _).deriv,
    (directional_derivative A _).deriv, (directional_derivative B _).deriv, ← first_square]
  simp only [mode, Nat.cast_one, one_mul, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, det]
  ring

theorem normalized_formula (A B : Fin n → Coeff) (hs : J (harmonic A) (harmonic B) ≠ 0) :
    normalized A B = T A B / det (A 0) (B 0) := by
  rw [jacobian_formula] at hs
  have hdet := right_ne_zero_of_mul hs
  have hn : N n ≠ 0 := by unfold N; positivity
  have hl : lambda n ≠ 0 := by unfold lambda; have := NeZero.ne n; positivity
  rw [normalized, weight, moment_formula, jacobian_formula]
  field_simp

end ForgetDB.Harmonics.Angular
