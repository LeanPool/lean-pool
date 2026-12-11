/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Right-sided Taylor bounds for finite exponential weights -/

@[expose] public section

open Set Finset
open scoped Nat

namespace C173

/-- The real exponential's exact Taylor remainder is bounded using only
the largest argument on the segment from zero. -/
theorem exp_taylor_segment_bound (n : ℕ) (z : ℝ) :
    |Real.exp z - ∑ k ∈ range (n+1), z^k / (k ! : ℝ)| ≤
      Real.exp (max z 0) * |z|^(n+1) / ((n+1)! : ℝ) := by
  by_cases hz : z = 0
  · subst z
    have hp (n : ℕ) : (∑ k ∈ range (n+1), (0:ℝ)^k / (k ! : ℝ)) = 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp
    simp [hp]
  have hne : (0:ℝ) ≠ z := Ne.symm hz
  have hder (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hTaylor (k : ℕ) :
      taylorWithinEval Real.exp k (uIcc 0 z) 0 z =
        ∑ j ∈ range (k+1), z^j / (j ! : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hwithin : iteratedDerivWithin (k+1) Real.exp (uIcc 0 z) 0 = 1 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
          Real.contDiff_exp.contDiffAt left_mem_uIcc, hder, Real.exp_zero]
      rw [taylorWithinEval_succ, ih, hwithin,
        Finset.sum_range_succ (fun j : ℕ ↦ z^j / (j ! : ℝ)) (k+1)]
      simp only [sub_zero, smul_eq_mul, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, div_eq_mul_inv, add_right_inj]
      ring
  obtain ⟨s, hs, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    (Real.contDiff_exp.contDiffOn (s := uIcc 0 z) (n := (n+1 : ℕ)))
  rw [hTaylor, hder, sub_zero] at he
  rw [he, abs_div, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ((n+1)! : ℝ))]
  have hs' : s ≤ max z 0 := by
    have hz' : s < max (0:ℝ) z := hs.2
    simpa only [max_comm] using hz'.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs') (by positivity)) (by positivity)

/-- For the actual one-sided quartic action `-u*a-u²*b`, a lower bound
on a and nonnegativity of b suffice for a polynomial majorant. -/
theorem physical_right_exp_taylor_bound (n : ℕ) {C a b u : ℝ}
    (hC : 0 ≤ C) (ha : -C ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.exp (-u*a-u^2*b) - ∑ k ∈ range (n+1), (-u*a-u^2*b)^k / (k ! : ℝ)| ≤
      Real.exp C * (u*(|a|+b))^(n+1) / ((n+1)! : ℝ) := by
  refine (exp_taylor_segment_bound n _).trans ?_
  have h1 : -u*a-u^2*b ≤ C := by
    have he : u*(-a) ≤ u*C := mul_le_mul_of_nonneg_left (neg_le.mpr ha) hu
    have hh : u*C ≤ C := mul_le_of_le_one_left hC hu1
    linarith only [he, hh, mul_nonneg (sq_nonneg u) hb]
  have h2 : |-u*a-u^2*b| ≤ u*(|a|+b) := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_neg, abs_of_nonneg hu, abs_of_nonneg (mul_nonneg (sq_nonneg u) hb), mul_add]
    have hsq : u*u ≤ u*1 := mul_le_mul_of_nonneg_left hu1 hu
    have hsq' : u^2*b ≤ u*b := by rw [sq]; exact mul_le_mul_of_nonneg_right (by simpa using hsq) hb
    exact add_le_add (le_refl (u*|a|)) hsq'
  exact div_le_div_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.mpr (max_le h1 hC)) (pow_le_pow_left₀ (abs_nonneg _) h2 _)
      (by positivity) (Real.exp_nonneg _)) (by positivity)

end C173
