/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! # C1Finite Sum Pullback -/

@[expose] public section

namespace Hilbert16

open scoped BigOperators

/-- Finite weighted sums preserve a common value/derivative error bound under
pullback, with the chain-rule factor `1+M`. Source: the finite summation in §3.3,
lines 350–355; the estimate itself is elementary calculus. Proof: differentiate
both finite sums by the sum and chain rules. Bound each summand by its absolute
coefficient times δ, use the triangle inequality, and multiply the derivative
bound by |χ'|≤M. The factor 1+M bounds both resulting errors, including M=0. -/
theorem c1_finite_sum_pullback_bound (k : ℕ) (a : ℕ → ℝ)
    (f g : ℕ → ℝ → ℝ) (χ : ℝ → ℝ) (x δ M : ℝ)
    (hχ : DifferentiableAt ℝ χ x) (hM : 0 ≤ M) (hχM : |deriv χ x| ≤ M)
    (hf : ∀ i < k, DifferentiableAt ℝ (f i) (χ x))
    (hg : ∀ i < k, DifferentiableAt ℝ (g i) (χ x))
    (hb : ∀ i < k, |f i (χ x) - g i (χ x)| ≤ δ ∧
      |deriv (f i) (χ x) - deriv (g i) (χ x)| ≤ δ) (hδ : 0 ≤ δ) :
    let F := fun y ↦ ∑ i ∈ Finset.range k, a i * f i (χ y)
    let G := fun y ↦ ∑ i ∈ Finset.range k, a i * g i (χ y)
    |F x - G x| ≤ (1 + M) * (∑ i ∈ Finset.range k, |a i|) * δ ∧
    |deriv F x - deriv G x| ≤ (1 + M) * (∑ i ∈ Finset.range k, |a i|) * δ := by
  intro F G
  have sum_bound (u v : ℕ → ℝ) (huv : ∀ i < k, |u i - v i| ≤ δ) :
      |(∑ i ∈ Finset.range k, a i * u i) - ∑ i ∈ Finset.range k, a i * v i| ≤
        (∑ i ∈ Finset.range k, |a i|) * δ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ Finset.range k, |a i * u i - a i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun i hi ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (huv i (Finset.mem_range.mp hi)) (abs_nonneg _))
  have hsum : 0 ≤ (∑ i ∈ Finset.range k, |a i|) * δ :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) hδ
  have hF : deriv F x = (∑ i ∈ Finset.range k, a i * deriv (f i) (χ x)) * deriv χ x := by
    have hd := HasDerivAt.fun_sum (u := Finset.range k) (fun i hi ↦
      (((hf i (Finset.mem_range.mp hi)).hasDerivAt.comp x hχ.hasDerivAt).const_mul (a i)))
    simpa only [F, Function.comp_apply, ← mul_assoc, ← Finset.sum_mul] using hd.deriv
  have hG : deriv G x = (∑ i ∈ Finset.range k, a i * deriv (g i) (χ x)) * deriv χ x := by
    have hd := HasDerivAt.fun_sum (u := Finset.range k) (fun i hi ↦
      (((hg i (Finset.mem_range.mp hi)).hasDerivAt.comp x hχ.hasDerivAt).const_mul (a i)))
    simpa only [G, Function.comp_apply, ← mul_assoc, ← Finset.sum_mul] using hd.deriv
  constructor
  · exact (sum_bound (fun i ↦ f i (χ x)) (fun i ↦ g i (χ x))
      (fun i hi ↦ (hb i hi).1)).trans (by nlinarith [mul_nonneg hM hsum])
  · rw [hF, hG, ← sub_mul, abs_mul]
    calc
      _ ≤ ((∑ i ∈ Finset.range k, |a i|) * δ) * M :=
        mul_le_mul (sum_bound _ _ (fun i hi ↦ (hb i hi).2)) hχM (abs_nonneg _) hsum
      _ ≤ _ := by nlinarith

end Hilbert16
