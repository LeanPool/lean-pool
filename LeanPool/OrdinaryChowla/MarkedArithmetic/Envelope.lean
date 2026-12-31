/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Envelope -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- An envelope for the arithmetic parameters, so that the whole conclusion
can be used via log-size comparisons with the test parameter p. -/
def perSlot (T i : ℕ) (U H L : ℝ) :=
  H * (1 + U + (↑(T * i : ℕ) : ℝ) + (T : ℝ) ^ 2 * (2 * L))

/-- Simultaneous scale and interval bounds for the arithmetic moment estimate. -/
structure Envelope (T i n : ℕ) (P U H N L p : ℝ) : Prop where
  PP : 1 ≤ P
  UU : 0 ≤ U
  HH : 1 ≤ H
  NN : 1 ≤ N
  LL : 0 ≤ L
  interval : P * (H * N) ^ (T * i) ≤ n
  small : (perSlot T i U H L) ^ i ≤ exp (p / 128)
  big : 64 ≤ p

variable {T i n : ℕ} {P U H N L p : ℝ}

lemma Envelope.nonneg (e : Envelope T i n P U H N L p) :
    1 ≤ perSlot T i U H L := by
  have h₁ : 0 ≤ (T : ℝ) ^ 2 * (2 * L) := by have := e.LL; positivity
  exact one_le_mul_of_one_le_of_one_le e.HH
    (by linarith only [h₁, e.UU, Nat.cast_nonneg (T * i) (α:=ℝ)])

lemma Envelope.raw (e : Envelope T i n P U H N L p) {R : ℕ} (hR : R ≤ T)
    {l d : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) (hd : P⁻¹ ≤ d) :
    budget R (R * i) n U H N l d ≤ 2 * n * d * exp ((p / 128) * R) := by
  have hH := zero_le_one.trans e.HH
  have hN := zero_le_one.trans e.NN
  have hP : 0 < P := zero_lt_one.trans_le e.PP
  have hU := e.UU
  have hd0 := (inv_nonneg.mpr hP.le).trans hd
  have h₁ : H ^ (R * i) * N ^ (R * i) ≤ n * d := by
    rw [← mul_pow]
    have he := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le e.HH e.NN)
      (Nat.mul_le_mul_right i hR)
    have hx := (le_inv_mul_iff₀ hP).mpr e.interval
    exact he.trans (hx.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd (by positivity)))
  have h₂ : H ^ (R * i) * (1 + U + (↑(R * i : ℕ) : ℝ) + (R : ℝ) ^ 2 * (2 * l)) ^ (R * i) ≤
    exp ((p / 128) * R) := by
    rw [← mul_pow, mul_comm (p / 128), exp_natCast_mul]
    have he : H * (1 + U + (↑(R * i : ℕ) : ℝ) + (R : ℝ) ^ 2 * (2 * l)) ≤ perSlot T i U H L := by
      unfold perSlot
      have hr : (R : ℝ) ≤ T := Nat.cast_le.mpr hR
      have hri : (↑(R * i : ℕ) : ℝ) ≤ (↑(T * i : ℕ) : ℝ) := Nat.cast_le.mpr
        (Nat.mul_le_mul_right i hR)
      apply mul_le_mul_of_nonneg_left _ hH
      exact add_le_add (add_le_add le_rfl hri)
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) (by linarith only [hlL])
          (by positivity) (by positivity))
    apply (pow_le_pow_left₀ (by positivity) he (R * i)).trans
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans e.nonneg) _) e.small _
  have h₃ : 1 ≤ exp ((p / 128) * R) := one_le_exp_iff.mpr (by
    have hp : 0 ≤ p := by linarith only [e.big]
    positivity)
  have h₄ := h₁.trans (le_mul_of_one_le_right (show (0 : ℝ) ≤ n * d by positivity) h₃)
  unfold budget
  linarith only [h₄, mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ n * d by positivity)]

lemma Envelope.input (e : Envelope T i n P U H N L p) {R : ℕ}
    (hR : R ≤ T) (hr : 2 ≤ R) :
    budget R (R * i) n U H N 0 1 + n ≤ n * exp (p * R / 32) := by
  have h := e.raw hR (le_refl 0) e.LL (inv_le_one_of_one_le₀ e.PP)
  have hp : 0 ≤ p := by linarith only [e.big]
  have hr' : (2 : ℝ) ≤ R := by exact_mod_cast hr
  have he : 3 ≤ exp (p * R / 32 - (p / 128) * R) := by
    linarith only [add_one_le_exp (p * R / 32 - (p / 128) * R), mul_le_mul e.big hr'
      (show (0 : ℝ) ≤ 2 by norm_num) hp]
  have he' : 3 * exp ((p / 128) * R) ≤ exp (p * R / 32) := by
    rw [exp_sub] at he
    exact (le_div_iff₀ (exp_pos _)).mp he
  have h1 : 1 ≤ exp ((p / 128) * R) := one_le_exp_iff.mpr (by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)]

lemma Envelope.second (e : Envelope T i n P U H N L p) (hT : 2 ≤ T) :
    budget 2 (2 * i) n U H N 0 1 + n ≤ n * exp (p / 16) := by
  have h := e.input hT le_rfl
  rw [Nat.cast_ofNat, show p * 2 / 32=p / 16 by ring] at h
  exact h

lemma Envelope.high (e : Envelope T i n P U H N L p)
    {R k : ℕ} (hR : R + k ≤ T) (hr : 2 ≤ R) (hk : R ≤ k) :
    budget (R + k) ((R + k) * i) n U H N 0 1 + n ≤ n * exp (p * k / 8) := by
  have hp : 0 ≤ p := by linarith only [e.big]
  apply (e.input hR (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (show (↑(R + k : ℕ) : ℝ) ≤ 4 * k by
    exact_mod_cast (show R + k ≤ 4 * k by omega)) hp]

private lemma exp_step {R : ℕ} (hr : 1 ≤ R) (hp : 64 ≤ p) {q : ℝ} (hpq : p ≤ q) :
    2 ^ R * 2 * (1 + (R : ℝ) ^ 2) * exp (p / 128 * R) ≤ exp ((R : ℝ) * q) := by
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  have h1 : (2 : ℝ) ^ R ≤ exp R := by
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) R
    rw [← exp_natCast_mul, mul_one] at he
    exact he
  have h2 : 2 ≤ exp R := by linarith only [hr', add_one_le_exp R]
  have h3 : 1 + (R : ℝ) ^ 2 ≤ exp R * exp R := by
    have he := add_one_le_exp R
    linarith only [hr', mul_le_mul he he (by positivity) (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)
      h3 (by positivity) (by positivity)) (exp_pos (p / 128 * R)).le).trans
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg R)]

lemma Envelope.cube (e : Envelope T i n P U H N L p) {R D : ℕ}
    (hR : R ≤ T) (hr : 1 ≤ R) {q : ℝ} (hpq : p ≤ q)
    (hP : exp (5 * R * q) ≤ P) (hD : P ≤ D) :
    2 ^ R * budget R (R * i) n U H N L P⁻¹ +
      ((R : ℝ) * (R * (D : ℝ)⁻¹)) * (2 ^ R * budget R (R * i) n U H N L 1)
      ≤ n * exp (-4 * R * q) := by
  have hl : 0 < P := zero_lt_one.trans_le e.PP
  have h₁ := e.raw hR e.LL le_rfl (le_refl P⁻¹)
  have h₂ := e.raw hR e.LL le_rfl (inv_le_one_of_one_le₀ e.PP)
  have h3 : (D : ℝ)⁻¹ ≤ P⁻¹ := inv_anti₀ hl hD
  have h4 := exp_step hr e.big hpq
  calc
    _ ≤ 2 ^ R * (2 * n * P⁻¹ * exp ((p / 128) * R)) +
        ((R : ℝ) * (R * (D : ℝ)⁻¹)) * (2 ^ R * (2 * n * 1 * exp ((p / 128) * R))) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity))
    _ ≤ 2 ^ R * (2 * n * P⁻¹ * exp ((p / 128) * R)) +
        ((R : ℝ) * (R * P⁻¹)) * (2 ^ R * (2 * n * 1 * exp ((p / 128) * R))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity))
        (by positivity))
    _ = n * ((2 ^ R * 2 * (1 + (R : ℝ) ^ 2) * exp (p / 128 * R)) * P⁻¹) := by ring
    _ ≤ n * (exp ((R : ℝ) * q) * (exp (5 * R * q))⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul h4 (inv_anti₀ (exp_pos _) hP) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← exp_neg, ← exp_add, show (R : ℝ) * q + -(5 * R * q) = -4 * R * q by ring]

end Chowla.MarkedArithmetic
