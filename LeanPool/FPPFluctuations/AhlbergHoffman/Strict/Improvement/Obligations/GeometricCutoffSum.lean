/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The sum over the dyadic cutoffs (Part V, Section 9.4)

Source: Part V, Section 9.4 ("For `M_h = 2^h T, 0 ≤ h < J`, sum `M_h 1{x > M_h}` over `h` to obtain
at most `2 x⁺`"). Generic and deterministic: for `T > 0`, every `x` and every `J`,
`∑_{h < J} 2^h T · 1{2^h T < x} ≤ 2 max(x, 0)`. Proof: if `x ≤ T` every term vanishes; otherwise the
terms are `T, 2T, …, 2^{h*} T` with `h*` the largest `h < J` with `2^h T < x`, and the geometric sum
is
`(2^{h*+1} - 1) T < 2 · 2^{h*} T < 2 x`. No dependencies.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The dyadic cutoff sum `∑_h M_h 1{M_h < x}` is at most `2 x⁺` (Part V, Section 9.4). -/
theorem geometricCutoffSum (x T : ℝ) (hT : 0 < T) (J : ℕ) :
    ∑ h ∈ Finset.range J, (2 ^ h * T) * (if 2 ^ h * T < x then (1 : ℝ) else 0) ≤ 2 * max x 0 := by
  have hfull : ∀ n : ℕ,
      ∑ h ∈ Finset.range n,
        (2 ^ h * T) * (if 2 ^ h * T < x then (1 : ℝ) else 0) ≤
          2 ^ n * T - T := by
    intro n
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, sub_self, le_refl]
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hterm : (2 ^ n * T) * (if 2 ^ n * T < x then (1 : ℝ) else 0) ≤
          2 ^ n * T := by
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]
          exact mul_nonneg (pow_nonneg (by norm_num) _) hT.le
      linarith only [ih, hterm]
  induction J with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (le_max_right x 0)
  | succ J ih =>
      by_cases hlast : 2 ^ J * T < x
      · have hbound := hfull (J + 1)
        rw [pow_succ] at hbound
        have hx := le_max_left x 0
        linarith only [hbound, hlast, hx, hT]
      · rw [Finset.sum_range_succ, ite_eq_right hlast, mul_zero, add_zero]
        exact ih

end AhlbergHoffman.Strict.Improvement
