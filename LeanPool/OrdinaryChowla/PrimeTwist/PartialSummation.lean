/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Bound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ext

/-!
# Partial summation at a sharp cutoff

The total variation of a nonnegative nonincreasing weight telescopes.
This lets us remove the factor `log p` from all dyadic prime sums.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open Finset

theorem norm_sum_Icc_antitone (c : ℕ → ℂ) (f : ℕ → ℝ) {a b : ℕ} {B : ℝ}
    (hab : a ≤ b) (hf : 0 ≤ f b) (hmono : ∀ n, a ≤ n → n < b → f (n + 1) ≤ f n)
    (hS : ∀ n, a ≤ n → n ≤ b → ‖∑ k ∈ Icc a n, c k‖ ≤ B) :
    ‖∑ k ∈ Icc a b, (f k : ℂ) * c k‖ ≤ f a * B := by
  have herr : ∀ n, a ≤ n → n ≤ b →
      ‖(∑ k ∈ Icc a n, (f k : ℂ) * c k) - (f n : ℂ) * ∑ k ∈ Icc a n, c k‖ ≤
        (f a - f n) * B := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => simp
    | succ n han ih =>
      intro hnb
      have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hmono n han hnb)
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
      calc
        _ = ‖((∑ k ∈ Icc a n, (f k : ℂ) * c k) - (f n : ℂ) * ∑ k ∈ Icc a n, c k) +
              ((f n - f (n + 1) : ℝ) : ℂ) * ∑ k ∈ Icc a n, c k‖ := by
              rw [ofReal_sub]
              congr 1
              ring
        _ ≤ (f a - f n) * B + (f n - f (n + 1)) * B := by
              refine (norm_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
              exact mul_le_mul_of_nonneg_left (hS n han (by omega)) hdiff
        _ = _ := by ring
  calc
    _ ≤ (f a - f b) * B + f b * B := by
        refine (norm_le_norm_sub_add _ _).trans (add_le_add (herr b hab le_rfl) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hf]
        exact mul_le_mul_of_nonneg_left (hS b hab le_rfl) hf
    _ = _ := by ring

/-- Remove logarithmic weights on any interval with left endpoint at least two. -/
theorem norm_prime_sum_of_log (c : ℕ → ℂ) {a b : ℕ} {B : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hS : ∀ n, a ≤ n → n ≤ b →
      ‖∑ k ∈ Icc a n with k.Prime, c k * (Real.log k : ℂ)‖ ≤ B) :
    ‖∑ k ∈ Icc a b with k.Prime, c k‖ ≤ B / Real.log a := by
  have hp : ∀ n : ℕ, a ≤ n → 0 < Real.log n := by
    intro n hn
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let d := fun k : ℕ => if k.Prime then c k * (Real.log k : ℂ) else 0
  have hmono : ∀ n : ℕ, a ≤ n → n < b → 1 / Real.log (n + 1 : ℕ) ≤ 1 / Real.log n := by
    intro n han _
    exact one_div_le_one_div_of_le (hp n han)
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast Nat.le_succ n))
  have h := norm_sum_Icc_antitone d (fun n => 1 / Real.log n) (B := B) hab
    (one_div_nonneg.mpr (hp b hab).le) hmono (fun n hn hn' => by
      simpa only [sum_filter, d] using hS n hn hn')
  rw [sum_filter, div_eq_inv_mul]
  rw [one_div] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl (fun k hk => ?_)
  dsimp only [d]
  split_ifs with hpr
  · have hk0 : (Real.log k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp k (mem_Icc.mp hk).1).ne'
    rw [ofReal_div, ofReal_one]
    field_simp
  · simp

/-- A uniform prefix bound gives at most twice as much on every subinterval. -/
theorem norm_prime_sum_interval (f : ℕ → ℂ) {a b : ℕ} {B : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hS : ∀ n, 1 ≤ n → n ≤ b → ‖∑ k ∈ Icc 1 n with k.Prime, f k‖ ≤ B) :
    ‖∑ k ∈ Icc a b with k.Prime, f k‖ ≤ 2 * B := by
  let g := fun k : ℕ => if k.Prime then f k else 0
  have hSplit : (∑ k ∈ Icc 1 (a - 1), g k) + (∑ k ∈ Icc a b, g k) = ∑ k ∈ Icc 1 b, g k := by
    rw [show Icc 1 (a - 1) = Ioc 0 (a - 1) by rfl,
      show Icc a b = Ioc (a - 1) b by ext; simp; omega,
      show Icc 1 b = Ioc 0 b by rfl]
    exact sum_Ioc_consecutive g (Nat.zero_le _) (by omega)
  simp only [sum_filter] at hS ⊢
  change ‖∑ k ∈ Icc a b, g k‖ ≤ _
  rw [eq_sub_of_add_eq' hSplit, two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (hS b (by omega) le_rfl) (hS (a - 1) (by omega) (by omega)))

end Chowla.PrimeTwist
