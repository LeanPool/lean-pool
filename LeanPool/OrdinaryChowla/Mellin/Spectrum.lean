/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multiplication of prime and cofactor estimates on the finite grid -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {U Q Y t a b : ℝ}

/-- The prime main term is small outside the range of the cofactor estimate. -/
private theorem pointwise_split (hQ : 0 < Q) (hU : 0 < U) (hY : 0 < Y)
    (hb : 0 ≤ b)
    (hp : a ≤ 10 ^ 7 * Q * (1 / (1 + |t|) + 1 / U ^ 2))
    (hl : |t| ≤ U ^ 2 → b ≤ 4 * Y / U) :
    a * b ≤ 10 ^ 8 * (Q * Y / U / (1+|t|) + Q / U ^ 2 * b) := by
  have h₁ : 0 ≤ Q * Y / U / (1+|t|) := by positivity
  have h₂ : 0 ≤ Q / U ^ 2 * b := by positivity
  refine (mul_le_mul_of_nonneg_right hp hb).trans ?_
  have he : 10 ^ 7 * Q * (1 / (1+|t|) + 1 / U ^ 2) * b =
      10 ^ 7 * (Q / (1+|t|) * b + Q / U ^ 2 * b) := by ring
  rw [he]
  by_cases ht : |t| ≤ U ^ 2
  · have hl' : Q / (1+|t|) * b ≤ 4 * (Q * Y / U / (1+|t|)) :=
      (mul_le_mul_of_nonneg_left (hl ht) (by positivity : 0 ≤ Q / (1+|t|))).trans
        (le_of_eq (by ring))
    linarith only [hl', h₁, h₂]
  have hh' : Q / (1+|t|) * b ≤ Q / U ^ 2 * b :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hQ.le (by positivity)
      (by linarith)) hb
  linarith only [hh', h₁, h₂]

theorem spectrum_bound {m : ℕ} (hQ : 0 < Q) (hU : 0 < U) (hY : 0 < Y)
    (hm : (m : ℝ) ≤ 2 * Y) (τ : ℝ) (a b : ℝ → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hp : ∀ z ∈ grid m, a (τ + time z) ≤
      10 ^ 7 * Q * (1 / (1 + |τ + time z|) + 1 / U ^ 2))
    (hl : ∀ t, |t| ≤ U ^ 2 → b t ≤ 4 * Y / U)
    (he : ∑ z ∈ grid m, (b (τ + time z)) ^ 2 ≤ 10 ^ 9 * (m : ℝ) ^ 2 * (Y * U ^ 2)) :
    ∑ z ∈ grid m, (a (τ + time z) * b (τ + time z)) ^ 2 ≤
      m * (10 ^ 16 * (Q * Y) / U) ^ 2 := by
  have h₁ : 0 ≤ 10 ^ 17 * (Q * Y / U) ^ 2 := by positivity
  have h₂ : 0 ≤ 10 ^ 17 * (Q / U ^ 2) ^ 2 := by positivity
  calc
    _ ≤ ∑ z ∈ grid m, (10 ^ 17 * (Q * Y / U) ^ 2 * tailWeight (τ + time z) +
        10 ^ 17 * (Q / U ^ 2) ^ 2 * (b (τ + time z)) ^ 2) := by
      refine sum_le_sum fun z hz => ?_
      let s := τ + time z
      have h := pointwise_split hQ hU hY (hb s) (hp z hz) (hl s)
      refine (pow_le_pow_left₀ (mul_nonneg (ha s) (hb s)) h 2).trans ?_
      have heq : 10 ^ 17 * (Q * Y / U) ^ 2 * tailWeight s + 10 ^ 17 * (Q / U ^ 2) ^ 2 * (b s) ^ 2 =
          10 ^ 17 * ((Q * Y / U / (1+|s|)) ^ 2 + (Q / U ^ 2 * b s) ^ 2) := by
        rw [tailWeight, div_pow (Q * Y / U) (1+|s|)]; ring
      rw [heq]
      generalize Q * Y / U / (1+|s|) = x
      generalize Q / U ^ 2 * b s = y
      nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
    _ ≤ 10 ^ 17 * (Q * Y / U) ^ 2 * (131072 * m) +
        10 ^ 17 * (Q / U ^ 2) ^ 2 * (10 ^ 9 * (m : ℝ) ^ 2 * (Y * U ^ 2)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (shifted_grid_tail m τ) h₁)
        (mul_le_mul_of_nonneg_left he h₂)
    _ ≤ _ := by
      by_cases h : m = 0
      · simp [h]
      have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      field_simp
      linarith

end Chowla.Mellin
