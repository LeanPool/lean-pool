/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scales -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- A high moment can absorb the detector loss before taking any limit.
Here r is the number of cube vertices and q bounds the log detector cost. -/
structure Scales (M D r k : ℕ) (p q : ℝ) : Prop where
  pbig : 8 ≤ p
  qbig : p ≤ q
  vertex : 1 ≤ r
  moment : 4 * (r : ℝ) * q ≤ p * k
  group : 0 < D
  ratio : (D : ℝ) ≤ M * exp q

variable {M D r k : ℕ} {p q : ℝ}

lemma Scales.p_pos (h : Scales M D r k p q) : 0 < p := by linarith only [h.pbig]
lemma Scales.q_pos (h : Scales M D r k p q) : 0 < q := h.p_pos.trans_le h.qbig
lemma Scales.pq (h : Scales M D r k p q) : p ≤ (r : ℝ) * q :=
  h.qbig.trans (le_mul_of_one_le_left h.q_pos.le (by exact_mod_cast h.vertex))

lemma Scales.low (h : Scales M D r k p q) :
    exp (p / 2) * exp (-p) + (exp (-q)) ^ r ≤ 2 * exp (-p / 16) := by
  rw [← exp_add, ← exp_natCast_mul, two_mul]
  exact add_le_add (exp_le_exp.mpr (by linarith only [h.p_pos]))
    (exp_le_exp.mpr (by linarith only [h.pq, h.p_pos]))

lemma Scales.tail (h : Scales M D r k p q) :
    exp (p * k / 4) ≤ (exp (-q)) ^ r * (exp (p / 2)) ^ k := by
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_exp]
  linarith only [h.moment]

lemma Scales.detector (h : Scales M D r k p q) :
    exp (-2 * q) ≤ ((M : ℝ) / D) * (exp (p / 2) * exp (-q) - 2 * exp (-q)) := by
  have hD := h.group
  have hA : 3 ≤ exp (p / 2) := by linarith only [h.pbig, add_one_le_exp (p / 2)]
  have hM : exp (-q) ≤ (M : ℝ) / D := by
    rw [exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm]
    exact h.ratio
  rw [show -2 * q = -q + -q by ring, exp_add]
  apply mul_le_mul hM _ (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hA (exp_pos (-q)).le]

lemma Scales.rpos (h : Scales M D r k p q) :
    0 < ((M : ℝ) / D) * (exp (p / 2) * exp (-q) - 2 * exp (-q)) := (exp_pos _).trans_le h.detector

lemma Scales.recombine (h : Scales M D r k p q) {n W Y G : ℝ} (hn : 0 ≤ n)
    (hw : W ≤ n * exp (p / 16)) (hy : Y ≤ n * exp (p * k / 8))
    (hg : G ≤ n * exp (-4 * r * q)) :
    n * (exp (p / 2) * exp (-p) + (exp (-q)) ^ r) + exp (-p / 8) * W +
      (exp (-p / 8))⁻¹ * (((exp (-q)) ^ r * (exp (p / 2)) ^ k)⁻¹ * Y +
      ((((M : ℝ) / D) * (exp (p / 2) * exp (-q) - 2 * exp (-q))) ^ r)⁻¹ * G) ≤
      5 * n * exp (-p / 16) := by
  have h₁ := mul_le_mul_of_nonneg_left h.low hn
  have h₂ : exp (-p / 8) * W ≤ n * exp (-p / 16) := by
    apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans
    rw [mul_left_comm, ← exp_add, show -p / 8 + p / 16 = -p / 16 by ring]
  have h₃ : (exp (-p / 8))⁻¹ * (((exp (-q)) ^ r * (exp (p / 2)) ^ k)⁻¹ * Y) ≤
    n * exp (-p / 16) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
      (show 0 ≤ ((exp (-q)) ^ r * (exp (p / 2)) ^ k)⁻¹ by positivity))
      (show 0 ≤ (exp (-p / 8))⁻¹ by positivity)).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (exp_pos _) h.tail)
        (show 0 ≤ n * exp (p * k / 8) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n, mul_left_comm _ n, ← exp_neg, ← exp_neg, ← exp_add, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.moment, h.pq, h.p_pos])) hn
  have h₄ : (exp (-p / 8))⁻¹ *
      (((((M : ℝ) / D) * (exp (p / 2) * exp (-q) - 2 * exp (-q))) ^ r)⁻¹ * G) ≤
        n * exp (-p / 16) := by
    have hp := h.rpos
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (show 0 ≤ ((((M : ℝ) / D) * (exp (p / 2) * exp (-q) - 2 * exp (-q))) ^ r)⁻¹ by positivity))
      (show 0 ≤ (exp (-p / 8))⁻¹ by positivity)).trans
    have hstep := pow_le_pow_left₀ (exp_pos _).le h.detector r
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hstep)
        (show 0 ≤ n * exp (-4 * r * q) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n, mul_left_comm _ n, ← exp_natCast_mul, ← exp_neg, ← exp_neg,
      ← exp_add, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.pq, h.p_pos])) hn
  rw [mul_add (exp (-p / 8))⁻¹]
  linarith only [h₁, h₂, h₃, h₄]

end Chowla.MarkedArithmetic
