/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Radial

/-!
The common first derivative factor at the pole. Apply the radial identity a
second time to the derivative of the order-one polynomial. This only uses
the same weighted orthogonality.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace ForgetDB.Harmonics.Angular

/-- The polynomial left after differentiating `v^2 * r` and removing one factor of `v`. -/
def raise (r : ℝ[X]) : ℝ[X] := v * r.derivative - 4 * X * r

theorem Below.raise {d : ℕ} {r : ℝ[X]} (hr : Below d r) :
    Below (d + 1) (Angular.raise r) := by
  have he : Angular.raise r = r.derivative - X * euler r - C 4 * (X * r) := by
    unfold Angular.raise euler v
    rw [map_ofNat]
    ring
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    rw [he, coeff_sub, coeff_sub, coeff_derivative, coeff_X_mul, coeff_euler, coeff_C_mul,
      coeff_X_mul, hr j (by omega), hr (j + 1 + 1) (by omega)]
    ring

theorem below_second {d : ℕ} {q : ℝ[X]} (h : Below (d + 1) q) :
    Below d q.derivative.derivative := by
  intro j hj
  rw [coeff_derivative, coeff_derivative, h (j + 1 + 1) (by omega)]
  ring

theorem energy_remainder {d : ℕ} {q : ℝ[X]} (h : Below (d + 1) q) :
    Below d (raise q.derivative + C ((d : ℝ) * (d + 3)) * q) := by
  have he : raise q.derivative =
      q.derivative.derivative - euler (euler q) - C 3 * euler q := by
    unfold raise euler v
    rw [derivative_mul, derivative_X, map_ofNat]
    ring
  intro j hj
  rw [he, coeff_add, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
    coeff_euler, coeff_euler, (below_second h) j hj]
  rcases hj.eq_or_lt with rfl | hj'
  · ring
  · rw [h j hj']; ring

theorem parts (q r : ℝ[X]) :
    I (v ^ 2 * q.derivative * r) + I (v * q * raise r) = 0 := by
  have he : (v * (v * q * r)).derivative = v ^ 2 * q.derivative * r + v * q * raise r := by
    rw [derivative_mul, derivative_mul, derivative_mul, derivative_v]
    unfold raise
    ring
  rw [← I_add, ← he, I_boundary]

variable {q : ℝ[X]} {d : ℕ}

theorem Orthogonal.derive (h : Orthogonal d 0 q) : Orthogonal (d - 1) 1 q.derivative := by
  constructor
  · intro j hj
    rw [coeff_derivative, h.degree (j + 1) (by omega), zero_mul]
  · intro r hr
    by_cases hd : d = 0
    · have hzero : r = 0 := by
        ext j
        rw [hr j (by omega), coeff_zero]
      simp [hzero, I]
    · have hh := h.lower _ (show Below d (raise r) from
        fun j hj => hr.raise j (by omega))
      rw [pow_one] at hh
      have hp := parts q r
      rw [hh, add_zero] at hp
      exact hp

theorem Orthogonal.energy (h : Orthogonal d 0 q) :
    radial 2 q.derivative = (d : ℝ) * (d + 3) * radial 1 q := by
  have he := h.lower _ (energy_remainder h.degree)
  have hp := parts q q.derivative
  have expand : v * q * (raise q.derivative + C ((d : ℝ) * (d + 3)) * q) =
      v * q * raise q.derivative + C ((d : ℝ) * (d + 3)) * (v * q ^ 2) := by ring
  rw [pow_one, expand, I_add, I_const] at he
  unfold radial
  rw [mul_assoc (v ^ 2) q.derivative, ← sq] at hp
  rw [pow_one]
  linarith

theorem Orthogonal.boundary_norm (h : Orthogonal d 0 q)
    (parity : (q.eval (-1)) ^ 2 = (q.eval 1) ^ 2) :
    2 * (q.eval 1) ^ 2 = radial 0 q + radial 1 q.derivative := by
  have he : (X * q ^ 2).derivative + (v * (q * q.derivative)).derivative =
      q ^ 2 + v * q.derivative ^ 2 + v * q * q.derivative.derivative := by
    rw [derivative_mul, derivative_mul, derivative_mul, derivative_X, derivative_v]
    rw [sq q, derivative_mul]
    ring
  have hi := congrArg I he
  have hh := h.lower _ (below_second h.degree)
  rw [pow_one] at hh
  rw [I_add, I_boundary, I_derivative, I_add, I_add, hh] at hi
  simp only [eval_mul, eval_X, eval_pow, parity] at hi
  unfold radial
  rw [pow_zero, one_mul, pow_one]
  linarith

/-- Order one has d+1 = n. Its first derivative squared is (2n+1)n(n+1)/2. -/
theorem Orthogonal.endpoint (h : Orthogonal d 0 q)
    (parity : (q.eval (-1)) ^ 2 = (q.eval 1) ^ 2) (norm : radial 1 q = 4) :
    (q.eval 1) ^ 2 = (2 * ((d : ℝ) + 1) + 1) * ((d : ℝ) + 1) * ((d : ℝ) + 2) / 2 := by
  have h₀ := h.integral
  have h₁ := h.derive.integral
  have h₂ := h.energy
  have hb := h.boundary_norm parity
  rw [norm] at h₀ h₂
  rw [h₂] at h₁
  cases d with
  | zero => norm_num at h₀ h₁ hb ⊢; linarith
  | succ d =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, Nat.cast_zero] at h₀ h₁ ⊢
    linarith

end ForgetDB.Harmonics.Angular
