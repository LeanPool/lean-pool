/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Extraction
import Mathlib.Tactic.FieldSimp

/-! # From two product bounds to a geometric support cost -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Tableau Bands Finset Real

variable {l r n k : ℕ} {β d p q N G D : ℝ}

/-- All cycle counts on this support can use the same line of the
permanent lower bound. -/
@[expose] def Paid (μ : Nat.Partition n) (hl : l ≤ n) (β d : ℝ) : Prop :=
  ∀ k, charCoeff μ hl k (15/4) (matchCap n k) ≤
    (30/31:ℝ)^l * exp (-(d*n)) * β^k

theorem support_nonneg (μ : Nat.Partition n) (hl : l ≤ n) :
    0 ≤ supportMass μ hl := by
  rw [← energy_charNorm]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private theorem geometric (l n : ℕ) (d : ℝ) :
    exp (-(l/15 + 2*d*n)) ≤ ((30/31:ℝ)^l * exp (-(d*n)))^2 := by
  have he : exp (-(1/30)) ≤ 30/31 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (1/30)]
  rw [show -(l/15 + 2*d*n) = (↑(2:ℕ):ℝ) * ((l:ℝ)*(-(1/30)) + -(d*n)) by norm_num; ring,
    exp_natCast_mul, exp_add, exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le he _) (exp_pos _).le) _

theorem paid_of_product (μ : Nat.Partition n) (hl : l ≤ n) (hn : 2 ≤ n)
    (hβ : 0 < β) (hr : 0 < r) (hD : 0 < D) {M : ℝ} (hM : 0 ≤ M)
    (hs : (supportMass μ hl * n ^ l) ^ r * D ^ l ≤ exp (G * l * r))
    (hm : ∀ k, (tilted n l k β) ^ r ≤ M ^ l)
    (he : M * exp ((G + 1 / 15) * r + 2 * d * n * r / l) ≤ D)
    (hl' : 0 < l) : Paid μ hl β d := by
  intro k
  have hp := support_nonneg μ hl
  have ht := tilted_nonneg n l k β
  have h₁ : (supportMass μ hl * n^l) * tilted n l k β ≤ exp (-(l/15 + 2*d*n)) := by
    apply le_of_pow_le_pow_left₀ hr.ne' (exp_pos _).le
    rw [mul_pow]
    apply le_of_mul_le_mul_right _ (pow_pos hD l)
    rw [mul_right_comm]
    apply (mul_le_mul hs (hm k) (by positivity) (exp_pos _).le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he l)
      (pow_nonneg (exp_pos _).le r))
    rw [mul_pow M, ← exp_natCast_mul, ← exp_natCast_mul, mul_left_comm _ (M^l),
      ← exp_add, mul_comm _ (M^l)]
    apply le_of_eq
    congr 1
    congr 1
    field_simp
    ring
  apply le_of_sq_le_sq _ (by positivity)
  apply (charCoeff_sq_le_tilted μ hl hn hβ k).trans
  rw [mul_pow _ (β^k)]
  exact mul_le_mul_of_nonneg_right (h₁.trans (geometric _ _ _)) (sq_nonneg _)

theorem paid_of_interval (μ : Nat.Partition n) (hl : l ≤ n) (hl' : 0 < l)
    (hn : 961 ≤ n) (hN : 0 < N) (hNn : N ≤ n)
    (hp : 0 < p) (hpl : p * n ≤ l) (hq : (l : ℝ) ≤ q * n)
    (hr : 0 < r) (hβ : 0 < β) (hd : 0 ≤ d)
    (F : ℕ → ℝ) (hf : ∀ j < r, 0 ≤ F j)
    (hstep : ∀ j < r, linearRate N * F j + pairRate β N q r j ≤ (F j) ^ 2)
    (hD : 0 < D) (hs : (supportMass μ hl * n ^ l) ^ r * D ^ l ≤ exp (G * l * r))
    (he : (∏ j ∈ range r, F j) * exp ((G + 1 / 15 + 2 * d / p) * r) ≤ D) :
    Paid μ hl β d := by
  have hM : 0 ≤ ∏ j ∈ range r, F j := prod_nonneg fun j hj => hf j (mem_range.mp hj)
  apply paid_of_product μ hl (by omega) hβ hr hD hM hs
    (tilted_product hn hN hNn hq hr hβ F hf hstep) _ hl'
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hM
  have hl₀ : (0:ℝ) < l := Nat.cast_pos.mpr hl'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hpl (by positivity : 0 ≤ 2*d)]

end LiebAll.Cycles.Mesh
