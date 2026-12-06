/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second-order Taylor bound for the additive-noise argument in C173. -/

@[expose] public section

namespace C173

open MvPolynomial
open Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Directional differentiation of a polynomial on a finite coordinate space. -/
noncomputable def directionalPartial (d : ι → ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ := ∑ i, pderiv i p * C (d i)

private theorem eval_directionalPartial (x d : ι → ℝ) (p : MvPolynomial ι ℝ) :
    eval x (directionalPartial d p) = ∑ i, eval x (pderiv i p) * d i := by
  simp [directionalPartial]

private theorem hasDerivAt_eval_line (p : MvPolynomial ι ℝ) (x d : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ eval (fun i ↦ x i + z * d i) p)
      (eval (fun i ↦ x i + t * d i) (directionalPartial d p)) t := by
  classical
  simp only [eval_directionalPartial]
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext z; rw [Pi.add_apply, map_add]
    · simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hi : HasDerivAt (fun z : ℝ ↦ x i + z * d i) (d i) t := by
      simpa using ((hasDerivAt_id t).mul_const (d i)).const_add (x i)
    have hδ : ∀ j : ι, pderiv j (X i : MvPolynomial ι ℝ) = if j = i then 1 else 0 := by
      intro j
      by_cases h : j = i
      · subst j
        simp
      · rw [ite_eq_right h, pderiv_X_of_ne (Ne.symm h)]
    convert hp.mul hi using 1
    · funext z; rw [Pi.mul_apply, map_mul, eval_X]
    · simp_rw [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, hδ]
      rw [Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · simp only [apply_ite (eval _), map_one, map_zero, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype ι] in
private theorem contDiff_eval_line (p : MvPolynomial ι ℝ) (x d : ι → ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ eval (fun i ↦ x i + t * d i) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ n (fun _ : ℝ ↦ a))
  | add p q hp hq =>
    simpa only [map_add] using ContDiff.add hp hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X] using ContDiff.mul hp (contDiff_const.add
      (contDiff_id.mul contDiff_const) : ContDiff ℝ n (fun t : ℝ ↦ x i + t * d i))

private theorem iteratedDeriv_eval_line (p : MvPolynomial ι ℝ) (x d : ι → ℝ) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ eval (fun i ↦ x i + t * d i) p) =
      fun t ↦ eval (fun i ↦ x i + t * d i) ((directionalPartial d)^[m] p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Function.iterate_succ_apply']
    exact (hasDerivAt_eval_line _ x d t).deriv

omit [Fintype ι] in
private theorem eval_growth (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (y : ι → ℝ) (R : ℝ),
      1 ≤ R → (∀ i, |y i| ≤ R) → |eval y p| ≤ C * R ^ k := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|, abs_nonneg _, 0, ?_⟩
    intro y R _ _
    simp
  | add p q hp hq =>
    obtain ⟨Cp, hCp, m, hp⟩ := hp
    obtain ⟨Cq, hCq, n, hq⟩ := hq
    refine ⟨Cp + Cq, add_nonneg hCp hCq, max m n, ?_⟩
    intro y R hR hy
    rw [map_add, add_mul]
    apply (abs_add_le ..).trans (add_le_add _ _)
    · exact (hp y R hR hy).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (le_max_left _ _)) hCp)
    · exact (hq y R hR hy).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (le_max_right _ _)) hCq)
  | mul_X p i hp =>
    obtain ⟨C, hC, k, hp⟩ := hp
    refine ⟨C, hC, k + 1, ?_⟩
    intro y R hR hy
    rw [map_mul, eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp y R hR hy) (hy i) (abs_nonneg _) (by positivity)

omit [Fintype ι] in
private theorem eval_growth_fin_family {α : Type*} [Fintype α]
    (p : α → MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (y : ι → ℝ) (R : ℝ),
      1 ≤ R → (∀ i, |y i| ≤ R) → ∑ a, |eval y (p a)| ≤ C * R ^ k := by
  classical
  choose c hc k hk using fun a ↦ eval_growth (p a)
  refine ⟨∑ a, c a, Finset.sum_nonneg (fun a _ ↦ hc a), Finset.univ.sup k, ?_⟩
  intro y R hR hy
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha ↦ (hk a y R hR hy).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Finset.le_sup ha)) (hc a)

private theorem eval_directionalPartial_two (x d : ι → ℝ) (p : MvPolynomial ι ℝ) :
    eval x ((directionalPartial d)^[2] p) =
      ∑ i, ∑ j, eval x (pderiv i (pderiv j p)) * d i * d j := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, directionalPartial,
    map_sum, pderiv_mul, pderiv_C, mul_zero, add_zero, map_mul, eval_C,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem eval_directionalPartial_three (x d : ι → ℝ) (p : MvPolynomial ι ℝ) :
    eval x ((directionalPartial d)^[3] p) =
      ∑ a : ι × ι × ι,
        eval x (pderiv a.1 (pderiv a.2.1 (pderiv a.2.2 p))) * d a.1 * d a.2.1 * d a.2.2 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, directionalPartial,
    map_sum, pderiv_mul, pderiv_C, mul_zero, add_zero, map_mul, eval_C,
    Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem thirdDirectional_bound (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (y d : ι → ℝ) (R : ℝ),
      1 ≤ R → (∀ i, |y i| ≤ R) →
        |eval y ((directionalPartial d)^[3] p)| ≤ C * R ^ k * ‖d‖ ^ 3 := by
  obtain ⟨C, hC, k, hbound⟩ := eval_growth_fin_family
    (fun a : ι × ι × ι ↦ pderiv a.1 (pderiv a.2.1 (pderiv a.2.2 p)))
  refine ⟨C, hC, k, ?_⟩
  intro y d R hR hy
  rw [eval_directionalPartial_three]
  have hd (i : ι) : |d i| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a : ι × ι × ι, |eval y (pderiv a.1 (pderiv a.2.1 (pderiv a.2.2 p)))| *
        ‖d‖ ^ 3 := by
      apply Finset.sum_le_sum
      intro a _
      simp only [abs_mul]
      rw [pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hd a.1) (abs_nonneg _))
        (hd a.2.1) (abs_nonneg _) (by positivity)) (hd a.2.2) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hbound y R hR hy) (by positivity)

/-- Uniform cubic Taylor remainder for a real polynomial and its literal first and
second coordinate derivatives. The norm on the finite coordinate space is the sup norm. -/
theorem polynomial_taylor_two_bound (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x d : ι → ℝ,
      |eval (x + d) p - eval x p - (∑ i, eval x (pderiv i p) * d i) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, eval x (pderiv i (pderiv j p)) * d i * d j)| ≤
        C * (1 + ‖x‖ + ‖d‖) ^ k * ‖d‖ ^ 3 := by
  obtain ⟨C, hC, k, hbound⟩ := thirdDirectional_bound p
  refine ⟨C, hC, k, ?_⟩
  intro x d
  let f (t : ℝ) := eval (fun i ↦ x i + t * d i) p
  have hf (n : ℕ) : ContDiff ℝ n f := contDiff_eval_line p x d n
  have h01 : (0 : ℝ) < 1 := by norm_num
  have h0 : (0 : ℝ) ∈ uIcc 0 1 := left_mem_uIcc
  have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc h01.ne
  have hwithin (n : ℕ) : iteratedDerivWithin n f (uIcc 0 1) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf n).contDiffAt h0
  have hf0 : f 0 = eval x p := by simp [f]
  have hf1 : f 1 = eval (x + d) p := by
    have heval : (fun i ↦ x i + 1 * d i) = x + d := by
      funext i
      rw [Pi.add_apply, one_mul]
    exact congrArg (fun y ↦ eval y p) heval
  have hfirst : iteratedDeriv 1 f 0 = ∑ i, eval x (pderiv i p) * d i := by
    rw [iteratedDeriv_eval_line p x d 1]
    simp [eval_directionalPartial]
  have hsecond : iteratedDeriv 2 f 0 =
      ∑ i, ∑ j, eval x (pderiv i (pderiv j p)) * d i * d j := by
    rw [iteratedDeriv_eval_line p x d 2]
    simpa only [zero_mul, add_zero] using eval_directionalPartial_two x d p
  have htaylor : taylorWithinEval f 2 (uIcc 0 1) 0 1 = eval x p +
      (∑ i, eval x (pderiv i p) * d i) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, eval x (pderiv i (pderiv j p)) * d i * d j) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      hwithin, hwithin, hf0, hfirst, hsecond]
    norm_num [Nat.factorial, smul_eq_mul]
  obtain ⟨t, ht, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    h01.ne (hf 3).contDiffOn
  rw [uIoo_of_le h01.le] at ht
  rw [hf1, htaylor, iteratedDeriv_eval_line p x d 3] at hEq
  norm_num [Nat.factorial] at hEq
  have hcoord (i : ι) : |x i + t * d i| ≤ 1 + ‖x‖ + ‖d‖ := by
    have hx : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hd : |d i| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
    have ht' : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
    calc
      _ ≤ |x i| + |t| * |d i| := by simpa only [abs_mul] using abs_add_le (x i) (t * d i)
      _ ≤ ‖x‖ + 1 * ‖d‖ := add_le_add hx (mul_le_mul ht' hd (abs_nonneg _) zero_le_one)
      _ ≤ _ := by linarith
  have hR : 1 ≤ 1 + ‖x‖ + ‖d‖ := by linarith [norm_nonneg x, norm_nonneg d]
  have hthird := hbound (fun i ↦ x i + t * d i) d _ hR hcoord
  have hrewrite : eval (x + d) p - eval x p - (∑ i, eval x (pderiv i p) * d i) -
      (1 / 2 : ℝ) * (∑ i, ∑ j, eval x (pderiv i (pderiv j p)) * d i * d j) =
      eval (fun i ↦ x i + t * d i) ((directionalPartial d)^[3] p) / 6 := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, sub_add_eq_sub_sub]
      using hEq
  rw [hrewrite, abs_div]
  norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hthird

end C173
