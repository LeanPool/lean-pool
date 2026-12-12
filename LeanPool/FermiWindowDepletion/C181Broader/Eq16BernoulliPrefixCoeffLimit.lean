/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16BernoulliPrefixStructure
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq16 Bernoulli Prefix Coeff Limit -/

public section
noncomputable section
open Polynomial Filter
open scoped Topology

namespace C181Broader

/-- Each coefficient of the true finite prefix is at most its total mass 1. -/
theorem eq16_bernoulli_prefix_coeff_le_one (p : ℕ → ℝ) (n k : ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) :
    (eq16BernoulliPrefix p n).coeff k ≤ 1 := by
  let P := eq16BernoulliPrefix p n
  have hnn := (eq16_bernoulli_prefix_structure p n hp₀ hp₁).1
  have hEval : P.eval 1 = 1 := by
    change (eq16BernoulliPrefix p n).eval 1 = 1
    simp only [eq16BernoulliPrefix, Polynomial.eval_prod, eval_add, eval_C, eval_mul,
      eval_X, mul_one, sub_add_cancel, Finset.prod_const_one]
  by_cases hk : k ≤ P.natDegree
  · have hs := Finset.single_le_sum
      (s := Finset.range (P.natDegree + 1)) (f := P.coeff)
      (fun i _ => hnn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [eval_eq_sum_range] at hEval
    simp only [one_pow, mul_one] at hEval
    exact hs.trans hEval.le
  · rw [show (eq16BernoulliPrefix p n).coeff k = 0 from
      coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk)]
    exact zero_le_one

theorem eq16_bernoulli_prefix_coeff_dist (p : ℕ → ℝ) (n k : ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) :
    dist ((eq16BernoulliPrefix p n).coeff k) ((eq16BernoulliPrefix p (n + 1)).coeff k) ≤ p n := by
  let P := eq16BernoulliPrefix p n
  let b := p n
  have hP : eq16BernoulliPrefix p (n + 1) = (C (1 - b) + C b * X) * P := by
    simp only [eq16BernoulliPrefix, Finset.prod_range_succ_comm, P, b]
  have nn := (eq16_bernoulli_prefix_structure p n hp₀ hp₁).1
  have le1 (i : ℕ) : P.coeff i ≤ 1 := eq16_bernoulli_prefix_coeff_le_one p n i hp₀ hp₁
  change dist (P.coeff k) ((eq16BernoulliPrefix p (n + 1)).coeff k) ≤ b
  rw [hP, Real.dist_eq]
  cases k with
  | zero =>
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]
    rw [show P.coeff 0 - (1 - b) * P.coeff 0 = b * P.coeff 0 by ring,
      abs_of_nonneg (mul_nonneg (hp₀ n) (nn 0))]
    exact mul_le_of_le_one_right (hp₀ n) (le1 0)
  | succ k =>
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
    rw [show P.coeff (k + 1) - ((1-b) * P.coeff (k + 1) + b * P.coeff k) =
      b * (P.coeff (k + 1)-P.coeff k) by ring,
      abs_mul, abs_of_nonneg (hp₀ n)]
    have hAbs : |P.coeff (k + 1)-P.coeff k| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [nn (k + 1), le1 k], by linarith only [nn k, le1 (k + 1)]⟩
    exact mul_le_of_le_one_right (hp₀ n) hAbs

/-- Direct compatibility of summable spectral truncations with every integer
coefficient. Includes the pointwise log-concavity inequalities but not yet
the no-gap property of the limiting support or measured law readback. -/
theorem eq16_bernoulli_prefix_coeff_limit (p : ℕ → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (hp : Summable p) :
    ∃ q : ℕ → ℝ, (∀ k, Tendsto (fun n : ℕ => (eq16BernoulliPrefix p n).coeff k) atTop (𝓝 (q k))) ∧
      (∀ k, 0 ≤ q k ∧ q k ≤ 1) ∧
      ∀ k, q k * q (k + 2) ≤ q (k + 1)^2 := by
  have hs (k : ℕ) : ∃ a : ℝ,
      Tendsto (fun n : ℕ => (eq16BernoulliPrefix p n).coeff k) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable p
      (fun n => eq16_bernoulli_prefix_coeff_dist p n k hp₀ hp₁) hp)
  choose q hq using hs
  refine ⟨q, hq, ?_, ?_⟩
  · intro k
    exact ⟨ge_of_tendsto (hq k) (Eventually.of_forall (fun n =>
      (eq16_bernoulli_prefix_structure p n hp₀ hp₁).1 k)),
      le_of_tendsto (hq k) (Eventually.of_forall (fun n =>
        eq16_bernoulli_prefix_coeff_le_one p n k hp₀ hp₁))⟩
  · intro k
    rw [pow_two]
    exact le_of_tendsto_of_tendsto ((hq k).mul (hq (k + 2))) ((hq (k + 1)).mul (hq (k + 1)))
      (Eventually.of_forall fun n => by
        simpa only [pow_two] using (eq16_bernoulli_prefix_structure p n hp₀ hp₁).2.2 k)

end C181Broader
