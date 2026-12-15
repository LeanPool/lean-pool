/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ForceDifference
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic quadratic Taylor terms for the C173 short-time expansion. -/

@[expose] public section

namespace C173

open MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The full quadratic Taylor term, with both orders of each mixed pair. -/
noncomputable def quadraticTaylor (p : MvPolynomial ι ℝ) (x d : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, eval x (pderiv i (pderiv j p)) * d i * d j

/-- Adding a drift increment to the noise leaves two mixed terms and one drift-square term. -/
theorem quadraticTaylor_add_sub (p : MvPolynomial ι ℝ) (x z r : ι → ℝ) :
    quadraticTaylor p x (z + r) - quadraticTaylor p x z =
      (1 / 2 : ℝ) * ∑ i, ∑ j, eval x (pderiv i (pderiv j p)) *
        (z i * r j + r i * z j + r i * r j) := by
  simp only [quadraticTaylor, Pi.add_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem polynomial_eval_growth (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
      ∀ x : ι → ℝ, |eval x p| ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨A, hA, k, hp⟩ := polynomial_eval_sub_bound p
  refine ⟨A + |eval (0 : ι → ℝ) p|, add_nonneg hA (abs_nonneg _), k + 1, ?_⟩
  intro x
  let R := 1 + ‖x‖
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hx : ‖x‖ ≤ R := by dsimp [R]; linarith
  have hstep : |eval x p - eval (0 : ι → ℝ) p| ≤ A * R ^ k * ‖x‖ := by
    simpa only [norm_zero, add_zero, sub_zero, R] using hp x 0
  calc
    _ = |(eval x p - eval (0 : ι → ℝ) p) + eval (0 : ι → ℝ) p| := by rw [sub_add_cancel]
    _ ≤ |eval x p - eval (0 : ι → ℝ) p| + |eval (0 : ι → ℝ) p| := abs_add_le _ _
    _ ≤ A * R ^ k * ‖x‖ + |eval (0 : ι → ℝ) p| := add_le_add hstep le_rfl
    _ ≤ A * R ^ (k + 1) + |eval (0 : ι → ℝ) p| * R ^ (k + 1) := by
      apply add_le_add
      · rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hx (mul_nonneg hA (pow_nonneg hR0 _))
      · exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR)
    _ = _ := by rw [add_mul]

private theorem sum_hessian_abs_bound (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x : ι → ℝ,
      (∑ a : ι × ι, |eval x (pderiv a.1 (pderiv a.2 p))|) ≤ C * (1 + ‖x‖) ^ k := by
  classical
  choose c hc k hk using fun a : ι × ι ↦ polynomial_eval_growth (pderiv a.1 (pderiv a.2 p))
  refine ⟨∑ a, c a, Finset.sum_nonneg (fun a _ ↦ hc a), Finset.univ.sup k, ?_⟩
  intro x
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha ↦ (hk a x).trans ?_
  have hR : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Finset.le_sup ha)) (hc a)

private theorem abs_pair_sub_bound (d z : ι → ℝ) (i j : ι) :
    |d i * d j - z i * z j| ≤ (‖d‖ + ‖z‖) * ‖d - z‖ := by
  have ha (w : ι → ℝ) (k : ι) : |w k| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm w k
  have hs (k : ι) : |d k - z k| ≤ ‖d - z‖ := by simpa only [Pi.sub_apply] using ha (d - z) k
  rw [show d i * d j - z i * z j = (d i - z i) * d j + z i * (d j - z j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ ‖d - z‖ * ‖d‖ + ‖z‖ * ‖d - z‖ := add_le_add
      (mul_le_mul (hs i) (ha d j) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (ha z i) (hs j) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The quadratic Taylor term is uniformly Lipschitz in its increment with the natural
linear growth factor in the two increments and a polynomial factor in the base point. -/
theorem quadraticTaylor_sub_bound (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x d z : ι → ℝ,
      |quadraticTaylor p x d - quadraticTaylor p x z| ≤
        C * (1 + ‖x‖) ^ k * (‖d‖ + ‖z‖) * ‖d - z‖ := by
  obtain ⟨C, hC, k, hp⟩ := sum_hessian_abs_bound p
  refine ⟨|(1 / 2 : ℝ)| * C, mul_nonneg (abs_nonneg _) hC, k, ?_⟩
  intro x d z
  have hquad (w : ι → ℝ) : quadraticTaylor p x w =
      (1 / 2 : ℝ) * ∑ a : ι × ι, eval x (pderiv a.1 (pderiv a.2 p)) * (w a.1 * w a.2) := by
    simp only [quadraticTaylor, Fintype.sum_prod_type, mul_assoc]
  have hdif : quadraticTaylor p x d - quadraticTaylor p x z =
      (1 / 2 : ℝ) * ∑ a : ι × ι, eval x (pderiv a.1 (pderiv a.2 p)) *
        (d a.1 * d a.2 - z a.1 * z a.2) := by
    rw [hquad d, hquad z, ← mul_sub, ← Finset.sum_sub_distrib]
    apply congrArg ((1 / 2 : ℝ) * ·)
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_sub]
  let D := (‖d‖ + ‖z‖) * ‖d - z‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : |∑ a : ι × ι, eval x (pderiv a.1 (pderiv a.2 p)) *
        (d a.1 * d a.2 - z a.1 * z a.2)| ≤ (C * (1 + ‖x‖) ^ k) * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ a : ι × ι, |eval x (pderiv a.1 (pderiv a.2 p))| * D := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_pair_sub_bound d z a.1 a.2) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hp x) hD
  rw [hdif, abs_mul]
  calc
    _ ≤ |(1 / 2 : ℝ)| * ((C * (1 + ‖x‖) ^ k) * D) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := by dsimp [D]; ring

/-- In the noise-plus-drift case the increment separation is exactly the drift norm. -/
theorem quadraticTaylor_add_sub_bound (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x z r : ι → ℝ,
      |quadraticTaylor p x (z + r) - quadraticTaylor p x z| ≤
        C * (1 + ‖x‖) ^ k * (‖z + r‖ + ‖z‖) * ‖r‖ := by
  obtain ⟨C, hC, k, hp⟩ := quadraticTaylor_sub_bound p
  refine ⟨C, hC, k, fun x z r ↦ ?_⟩
  simpa only [add_comm z r, add_sub_cancel_right] using hp x (z + r) z

end C173
