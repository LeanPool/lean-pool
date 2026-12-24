/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Exact forced pulse, with a uniform post-core tail
The forcing is integral, not a free choice of real phases. No continued-fraction or
characteristic-function hypothesis is hidden in the tail estimate. -/

@[expose] public section

namespace C200.Entropy.Pulse

/-- The upper-half-plane root with cos κ = 1/4 for the open-register recurrence. -/
noncomputable def root : ℂ := ⟨1 / 4, Real.sqrt 15 / 4⟩

/-- The squared characteristic equation for 2x[j+1] - x[j] + 2x[j-1]. -/
theorem root_poly : 2 * root ^ 2 - root + 2 = 0 := by
  apply Complex.ext <;>
    simp [root, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

/-- The free dynamics is on the unit circle, not contracting. -/
theorem root_norm : ‖root‖ = 1 := by
  have h : ‖root‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; unfold root
    dsimp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  nlinarith [norm_nonneg root]

/-- The imaginary part is nonzero and in fact positive. -/
theorem root_im_pos : 0 < root.im := by
  change 0 < Real.sqrt 15 / 4
  positivity

/-- Zero-started causal response to polynomial coefficients f, with site one
receiving f[0]/2. All equations are in the actual real coordinates. -/
noncomputable def phase (f : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | 1 => (f 0 : ℝ) / 2
  | n + 2 => ((f (n + 1) : ℝ) + phase f (n + 1) - 2 * phase f n) / 2

/-- The recurrence has exactly the required integral right hand side. -/
theorem forcing (f : ℕ → ℤ) (n : ℕ) :
    2 * phase f (n + 2) - phase f (n + 1) + 2 * phase f n = f (n + 1) := by
  rw [phase]
  ring

/-- The first emitted phase is one half when the constant coefficient is one. -/
theorem pivot (f : ℕ → ℤ) (hf : f 0 = 1) : phase f 1 = 1 / 2 := by simp [phase, hf]

/-- Evaluate the truncated forcing polynomial at the actual unit-circle root. -/
noncomputable def forceEval (f : ℕ → ℤ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (f j : ℂ) * root ^ j

/-- Complex amplitude identity for the full response, before and after forcing stops. -/
theorem evaluated_response (f : ℕ → ℤ) (n : ℕ) :
    2 * root ^ n * ((phase f (n + 1) : ℂ) - root * (phase f n : ℂ)) = forceEval f n := by
  induction n with
  | zero => simp [phase, forceEval]; ring
  | succ n ih =>
    have hj : 2 * (phase f (n + 2) : ℂ) - (phase f (n + 1) : ℂ) + 2 * (phase f n : ℂ) =
        (f (n + 1) : ℂ) := by exact_mod_cast forcing f n
    have hlocal : 2 * root * ((phase f (n + 2) : ℂ) - root * (phase f (n + 1) : ℂ)) =
        2 * ((phase f (n + 1) : ℂ) - root * (phase f n : ℂ)) + (f (n + 1) : ℂ) * root := by
      linear_combination root * hj - (phase f (n + 1) : ℂ) * root_poly
    calc
      _ = root ^ n * (2 * root * ((phase f (n + 2) : ℂ) - root * (phase f (n + 1) : ℂ))) := by
        rw [pow_succ]; ring
      _ = 2 * root ^ n * ((phase f (n + 1) : ℂ) - root * (phase f n : ℂ)) + (f (n + 1) : ℂ) * root
        ^ (n + 1) := by
        rw [hlocal, pow_succ]; ring
      _ = _ := by rw [ih]; simp [forceEval, Finset.sum_range_succ]

/-- Once all coefficients above k vanish, later partial evaluations are the same. -/
theorem forceEval_frozen (f : ℕ → ℤ) (k : ℕ) (hf : ∀ i > k, f i = 0) {n : ℕ}
    (hk : k ≤ n) : forceEval f n = forceEval f k := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have : f (j + 1) = 0 := hf _ (by omega)
    calc
      _ = forceEval f j := by simp [forceEval, Finset.sum_range_succ, this]
      _ = _ := ih

/-- Absolute post-core tail controlled by the polynomial value, uniformly over
the whole remaining open register (the tail is not assumed to vanish). -/
theorem open_register_tail (f : ℕ → ℤ) (k : ℕ) (hf : ∀ i > k, f i = 0) {n : ℕ}
    (hk : k ≤ n) :
    2 * root.im * |phase f n| ≤ ‖forceEval f k‖ := by
  have he := congrArg norm (evaluated_response f n)
  rw [forceEval_frozen f k hf hk] at he
  simp only [Complex.norm_mul, Complex.norm_pow, root_norm, one_pow, mul_one] at he
  have h := Complex.abs_im_le_norm ((phase f (n + 1) : ℂ) - root * (phase f n : ℂ))
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    mul_zero, zero_add, zero_sub, abs_neg, abs_mul, abs_of_pos root_im_pos] at h
  norm_num at he
  linarith

end C200.Entropy.Pulse
