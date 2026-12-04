/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tail of the exponential series:  |exp z - ∑_{m<r} z^m/m!| ≤ |z|^r/r! · exp|z|.
-/

@[expose] public section

namespace ExpAlpha

theorem real_exp_tail (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Real.exp t - ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)
      ≤ t ^ n / (n.factorial : ℝ) * Real.exp t := by
  have h1 : HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h2 : HasSum (fun k : ℕ => t ^ (k + n) / ((k + n).factorial : ℝ))
      (Real.exp t - ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)) :=
    (hasSum_nat_add_iff' n).mpr h1
  have h3 : HasSum (fun k : ℕ => t ^ n / (n.factorial : ℝ) * (t ^ k / (k.factorial : ℝ)))
      (t ^ n / (n.factorial : ℝ) * Real.exp t) := h1.mul_left _
  refine hasSum_le ?_ h2 h3
  intro k
  have hf : (n.factorial : ℝ) * (k.factorial : ℝ) ≤ ((k + n).factorial : ℝ) := by
    have hd : n.factorial * (k + n - n).factorial ∣ (k + n).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_left n k)
    rw [Nat.add_sub_cancel] at hd
    have h := Nat.le_of_dvd (Nat.factorial_pos _) hd
    exact_mod_cast h
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  change t ^ (k + n) / ((k + n).factorial : ℝ) ≤
    t ^ n / (n.factorial : ℝ) * (t ^ k / (k.factorial : ℝ))
  have e : t ^ n / (n.factorial : ℝ) * (t ^ k / (k.factorial : ℝ))
      = t ^ (k + n) / ((n.factorial : ℝ) * (k.factorial : ℝ)) := by
    rw [div_mul_div_comm, ← pow_add, add_comm n k]
  rw [e]
  exact div_le_div_of_nonneg_left (pow_nonneg ht _) (mul_pos hn hk) hf

theorem complex_exp_tail (z : ℂ) (r : ℕ) :
    ‖Complex.exp z - ∑ m ∈ Finset.range r, z ^ m / (m.factorial : ℂ)‖
      ≤ ‖z‖ ^ r / (r.factorial : ℝ) * Real.exp ‖z‖ :=
  (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z r).trans (real_exp_tail ‖z‖ (norm_nonneg z) r)

end ExpAlpha
