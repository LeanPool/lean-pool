/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Displacement
public import Mathlib.Algebra.Order.Star.Real

/-! # Coeff in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

open Classical in
theorem normalized_dot {v w : ι → ℝ} {a b x y : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (p : normSq v ≤ a ^ 2 * x) (q : normSq w ≤ b ^ 2 * y) :
    |(v ⬝ᵥ w) / ((x + y) / 2)| ≤ a * b := by
  by_cases z : (x + y) / 2 = 0
  · rw [z, div_zero, abs_zero]; positivity
  have pos : 0 < (x + y) / 2 := lt_of_le_of_ne (by positivity) (Ne.symm z)
  rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  calc
    _ ≤ normSq v * normSq w := sum_mul_sq_le_sq_mul_sq univ _ _
    _ ≤ a ^ 2 * x * (b ^ 2 * y) := mul_le_mul p q (normSq_nonneg _) (by positivity)
    _ = (a * b) ^ 2 * (x * y) := by ring
    _ ≤ _ := by
      rw [mul_pow (a * b)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - y)]) (sq_nonneg _)

open Classical in
theorem delta_dot (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (delta σ x) = 2 * (x ⬝ᵥ delta σ x) := by
  have e := Equiv.sum_comp σ.symm (fun i => x i ^ 2)
  calc
    _ = 2 * (x ⬝ᵥ delta σ x) + ((∑ i, x (σ.symm i) ^ 2) - ∑ i, x i ^ 2) := by
      simp only [normSq, dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold delta
      ring
    _ = _ := by rw [e, sub_self, add_zero]

variable [DecidableEq ι]

open Classical in
theorem adjoint_shift (σ : Equiv.Perm ι) (v w : ι → ℝ) :
    v ⬝ᵥ (shift σ *ᵥ w) = (shift σ.symm *ᵥ v) ⬝ᵥ w := by
  unfold dotProduct
  rw [← Equiv.sum_comp σ (fun i => v i * (shift σ *ᵥ w) i)]
  simp [shift_apply]

open Classical in
theorem delta_adjoint_norm (σ : Equiv.Perm ι) (v : ι → ℝ) :
    normSq (v - shift σ.symm *ᵥ v) = normSq (delta σ v) := by
  unfold normSq
  rw [← Equiv.sum_comp σ (fun i => delta σ v i ^ 2)]
  apply sum_congr rfl
  intro i _
  simp [shift_apply, delta, sub_sq_comm]

open Classical in
theorem shift_agree {σ τ : Equiv.Perm ι} {v : ι → ℝ} (eq : ∀ i, v i ≠ 0 → σ i = τ i) :
    shift σ *ᵥ v = shift τ *ᵥ v := by
  have e := delta_congr σ τ v eq
  rw [← delta_apply, ← delta_apply, sub_mulVec, sub_mulVec] at e
  exact sub_right_inj.mp e

open Classical in
theorem shift_compose (σ τ : Equiv.Perm ι) (v : ι → ℝ) :
    shift σ *ᵥ shift τ *ᵥ v = shift (σ * τ) *ᵥ v := by
  funext i
  simp only [shift_apply]
  rfl

end BGT.Local.Paths
