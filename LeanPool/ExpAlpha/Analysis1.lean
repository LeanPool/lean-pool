/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Elementary inequalities for the asymptotic part.
-/

@[expose] public section

namespace ExpAlpha

/-- `X^T ≤ (X^t)^H` when `T ≤ t H`, `X ≥ 1` -/
theorem pow_le_const_pow (X : ℝ) (hX : 1 ≤ X) (t : ℝ) (T H : ℕ) (hT : (T : ℝ) ≤ t * H) :
    X ^ T ≤ (X ^ t) ^ H := by
  have h1 : X ^ T = X ^ ((T : ℝ)) := (Real.rpow_natCast X T).symm
  have h2 : (X ^ t) ^ H = X ^ (t * (H : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  rw [h1, h2]
  exact Real.rpow_le_rpow_of_exponent_le hX hT

/-- `J^J ≤ e^J J!` -/
theorem pow_self_le_exp_mul_factorial (J : ℕ) :
    (J : ℝ) ^ J ≤ Real.exp J * (J.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg J) J
  have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
  have e : (J : ℝ) ^ J = (J : ℝ) ^ J / (J.factorial : ℝ) * (J.factorial : ℝ) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h hf.le

theorem pow_pow_comm_rpow (H : ℕ) (δ : ℝ) : (((H : ℝ) ^ δ) ^ H) = ((H : ℝ) ^ H) ^ δ := by
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h1 : (((H : ℝ) ^ δ) ^ H) = (H : ℝ) ^ (δ * (H : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0]
  have h2 : ((H : ℝ) ^ H) ^ δ = (H : ℝ) ^ ((H : ℝ) * δ) := by
    rw [← Real.rpow_natCast (H : ℝ) H, ← Real.rpow_mul hH0]
  rw [h1, h2, mul_comm]

/-- `C^H ≤ (H^H)^δ` for `H` large -/
theorem const_pow_le (C δ : ℝ) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H → C ^ H ≤ ((H : ℝ) ^ H) ^ δ := by
  refine ⟨⌈C ^ (1 / δ)⌉₊, ?_⟩
  intro H hH
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hH' : C ^ (1 / δ) ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hH)
  have e : (C ^ (1 / δ)) ^ δ = C := by
    rw [← Real.rpow_mul hC0, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have h1 : C ≤ (H : ℝ) ^ δ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC0 _) hH' hδ.le
    rw [e] at h
    exact h
  have h2 : C ^ H ≤ ((H : ℝ) ^ δ) ^ H := pow_le_pow_left₀ hC0 h1 H
  rw [pow_pow_comm_rpow] at h2
  exact h2

/-- `(k+1)^(k+1) ≤ (k^k)^(1+δ)` for `k` large -/
theorem self_pow_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ H2 : ℕ, ∀ k : ℕ, H2 ≤ k → (((k + 1 : ℕ)) : ℝ) ^ (k + 1) ≤ ((k : ℝ) ^ k) ^ (1 + δ) := by
  refine ⟨⌈2 / δ⌉₊ + 4, ?_⟩
  intro k hk
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
    have h : 4 ≤ k := by omega
    exact_mod_cast h
  have hkc : 2 / δ ≤ (k : ℝ) := by
    have h : ⌈2 / δ⌉₊ ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hkδ : (2 : ℝ) ≤ (k : ℝ) * δ := by
    have h := mul_le_mul_of_nonneg_right hkc hδ.le
    have e : 2 / δ * δ = 2 := by field_simp
    rw [e] at h
    exact h
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h] at hk4
    norm_num at hk4
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have e0 : ((k : ℝ) + 1) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h2a : (1 + 1 / (k : ℝ)) ≤ Real.exp (1 / (k : ℝ)) := by
    have := Real.add_one_le_exp (1 / (k : ℝ))
    linarith
  have h2b : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) h2a k
  have h2c : Real.exp (1 / (k : ℝ)) ^ k = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h2d : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h8 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    rw [h2c] at h2b
    exact h2b.trans h2d
  have hpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hkpos k
  have e3 : ((k : ℝ) ^ k) ^ (1 + δ) = (k : ℝ) ^ k * ((k : ℝ) ^ k) ^ δ := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  have e4 : ((k : ℝ) ^ k) ^ δ = (k : ℝ) ^ ((k : ℝ) * δ) := by
    rw [← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg k)]
  have h5 : (k : ℝ) ^ (2 : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) * δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hkδ
  have e6 : (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    norm_num
  have h7 : 3 * ((k : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by nlinarith [hk4]
  have h9 : 3 * ((k : ℝ) + 1) ≤ ((k : ℝ) ^ k) ^ δ := by
    rw [e4]
    rw [e6] at h5
    exact h7.trans h5
  have e1 : (((k + 1 : ℕ)) : ℝ) ^ (k + 1) = ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1) := by
    push_cast
    rw [pow_succ]
  calc (((k + 1 : ℕ)) : ℝ) ^ (k + 1) = ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1) := e1
    _ = (k : ℝ) ^ k * ((1 + 1 / (k : ℝ)) ^ k * ((k : ℝ) + 1)) := by
        rw [e0]
        ring
    _ ≤ (k : ℝ) ^ k * (3 * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (by linarith)) hpos.le
    _ ≤ (k : ℝ) ^ k * ((k : ℝ) ^ k) ^ δ := mul_le_mul_of_nonneg_left h9 hpos.le
    _ = ((k : ℝ) ^ k) ^ (1 + δ) := e3.symm

theorem succ_le_two_pow (H : ℕ) : ((H : ℝ) + 1) ≤ 2 ^ H := by
  have h : H + 1 ≤ 2 ^ H := Nat.lt_two_pow_self
  exact_mod_cast h

theorem factorial_le_self_pow (H : ℕ) : (H.factorial : ℝ) ≤ (H : ℝ) ^ H := by
  exact_mod_cast Nat.factorial_le_pow H

end ExpAlpha
