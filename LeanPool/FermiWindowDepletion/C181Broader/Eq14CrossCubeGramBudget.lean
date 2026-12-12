/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14WidePhysicalTorusGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Eq14 Cross Cube Gram Budget -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace C181Broader

private theorem eq14_pairwise_orthogonal_sum_norm_sq {I E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Finset I) (r : I → E)
    (hO : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → inner ℂ (r i) (r j) = 0) :
    ‖∑ i ∈ J, r i‖ ^ 2 = ∑ i ∈ J, ‖r i‖^2 := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum]
  change (∑ j ∈ J, ∑ i ∈ J, inner ℂ (r i) (r j)).re = _
  rw [← Complex.reCLM_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hn => hO j hj i hi hn)]
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
  change ((Complex.ofReal ‖r i‖)^2).re = ‖r i‖^2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact coherent error accumulation across finitely many physical cubes.
No orthogonality is assumed for the discarded tails. -/
theorem eq14_finite_coherent_leakage_budget {I E : Type*}
    [NormedAddCommGroup E] (J : Finset I) (e : I → E) :
    ‖∑ i ∈ J, e i‖^2 ≤ (J.card : ℝ) * ∑ i ∈ J, ‖e i‖^2 := by
  have hN : ‖∑ i ∈ J, e i‖ ≤ ∑ i ∈ J, ‖e i‖ := norm_sum_le _ _
  have hC : (∑ i ∈ J, ‖e i‖)^2 ≤ (J.card : ℝ) * ∑ i ∈ J, ‖e i‖^2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun i => ‖e i‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans hC

/-- Whole-trial-space physical cross-cube Gram lower bound: the retained
pieces are orthogonal, while the discarded pieces consume the full
coherent Cauchy--Schwarz budget. -/
theorem eq14_cross_cube_gram_lower {I E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : Finset I)
    (r e : I → E) {S α ε : ℝ} (hS : 0 ≤ S) (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hO : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → inner ℂ (r i) (r j) = 0)
    (hCore : α ^ 2 * S ≤ ∑ i ∈ J, ‖r i‖ ^ 2)
    (hTail : (∑ i ∈ J, ‖e i‖ ^ 2) ≤ ε * S) :
    (α - Real.sqrt ((J.card : ℝ) * ε)) * Real.sqrt S ≤ ‖∑ i ∈ J, (r i + e i)‖ := by
  have hR : α * Real.sqrt S ≤ ‖∑ i ∈ J, r i‖ := by
    apply (sq_le_sq₀ (mul_nonneg hα (Real.sqrt_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hS, eq14_pairwise_orthogonal_sum_norm_sq J r hO]
    exact hCore
  have hE : ‖∑ i ∈ J, e i‖ ≤ Real.sqrt ((J.card : ℝ) * ε) * Real.sqrt S := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg J.card) hε), Real.sq_sqrt hS, mul_assoc]
    exact (eq14_finite_coherent_leakage_budget J e).trans
      (mul_le_mul_of_nonneg_left hTail (Nat.cast_nonneg J.card))
  have hTri := norm_le_norm_add_norm_sub (∑ i ∈ J, (r i + e i)) (∑ i ∈ J, r i)
  have hh : (∑ i ∈ J, (r i + e i)) - (∑ i ∈ J, r i) = ∑ i ∈ J, e i := by
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
  rw [hh] at hTri
  rw [sub_mul]
  linarith only [hR, hE, hTri]

end C181Broader
