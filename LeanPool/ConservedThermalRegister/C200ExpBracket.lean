/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GaussianResource
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Ring

/-! # The actual rational Gaussian Taylor endpoints enclose the real exponential
This connects the previously metered coefficient recurrence to an analytic bound.
No opaque scalar exponential oracle is used. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset Filter
open scoped Topology
private theorem cast_term (x : ℚ) (n : ℕ) : (expTerm x n : ℝ) = (x : ℝ) ^ n / n.factorial := by
  induction n with
  | zero => simp [expTerm]
  | succ n ih => simp only [expTerm, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, ih, pow_succ,
    Nat.factorial_succ, Nat.cast_mul]
                 ring
private theorem cast_partial (x : ℚ) (n : ℕ) : (expPartial x n : ℝ) =
    ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * (expTerm x i : ℝ) := by
  induction n with
  | zero => simp [expPartial, expTerm]
  | succ n ih =>
    rw [expPartial, sum_range_succ]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, Rat.cast_sub, ih]
      obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp (Nat.even_iff.mpr h)
      simp [pow_succ]; ring
    · rw [ite_eq_right h, Rat.cast_add, ih]
      have odd : Odd n := Nat.not_even_iff_odd.mp (fun ev => h (Nat.even_iff.mp ev))
      obtain ⟨s, rfl⟩ := odd
      simp [pow_succ]
/-- For each actual odd/even pair of rational partial sums used by expneg, the exact
real exp(-x) lies between them; their width is precisely one metered coefficient. -/
theorem actual_paired_exp_enclosure {x : ℚ} (hx : 0 ≤ x) (ux : x ≤ 1 / 2) (k : ℕ) :
    (expPartial x (2 * k + 1) : ℝ) ≤ Real.exp (-(x : ℝ)) ∧
    Real.exp (-(x : ℝ)) ≤ (expPartial x (2 * k + 2) : ℝ) ∧
    expPartial x (2 * k + 2) - expPartial x (2 * k + 1) = expTerm x (2 * k + 2) := by
  let f := fun n : ℕ => (expTerm x n : ℝ)
  have anti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    change (expTerm x (n + 1) : ℝ) ≤ _
    apply Rat.cast_le.mpr
    rw [expTerm]
    have hn : x / ((n + 1 : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith [show (0 : ℚ) ≤ n by
        exact_mod_cast Nat.zero_le n]
    exact mul_le_of_le_one_right (expTerm_small hx ux n).1 hn
  have series : HasSum (fun n => (-1 : ℝ) ^ n * f n) (Real.exp (-(x : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    convert NormedSpace.expSeries_div_hasSum_exp (-(x : ℝ)) using 1
    funext n
    rw [show f n = (x : ℝ) ^ n / n.factorial from cast_term ..]
    rw [show -(x : ℝ) = (-1) * (x : ℝ) by ring, mul_pow]; ring
  obtain ⟨A, B⟩ := And.intro (anti.alternating_series_le_tendsto series.tendsto_sum_nat (k + 1))
    (anti.tendsto_le_alternating_series series.tendsto_sum_nat (k + 1))
  constructor
  · rw [cast_partial]; simpa only [f, Nat.mul_add, Nat.mul_one, show ∀ n : ℕ,
    n + 1 + 1 = n + 2 from fun _ => rfl] using A
  constructor
  · rw [cast_partial]; simpa only [f, Nat.mul_add, Nat.mul_one] using B
  · change expPartial x ((2 * k + 1) + 1) - _ = _
    rw [expPartial, ite_eq_right (by omega : ¬(2 * k + 1) % 2 = 0)]
    ring
end C200.Coding.Resource
