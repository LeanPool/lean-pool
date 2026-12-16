/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Residue
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # Norm in the Residue development -/

@[expose] public section
noncomputable section

open NumberField Module

namespace OAI.NumberTheory.Beal.ModO

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]

/-- Norm loss bound for an integral basis. -/
def repConstant (b : Basis ι ℤ (𝓞 K)) : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖

theorem repConstant_nonneg (b : Basis ι ℤ (𝓞 K)) : 0 ≤ repConstant b := by
  unfold repConstant
  positivity

theorem norm_le (b : Basis ι ℤ (𝓞 K)) (x : 𝓞 K) (σ : K →+* ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, |(b.equivFun x i : ℝ)| ≤ M) :
    ‖σ x‖ ≤ repConstant b * M := by
  trans (∑ i, ‖σ (b i)‖) * M
  · rw [← b.sum_repr x, Finset.sum_mul]
    simp only [map_sum]
    refine norm_sum_le_of_le _ (fun i _ => ?_)
    simp only [zsmul_eq_mul, map_mul, map_intCast, Complex.norm_mul, Complex.norm_intCast]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (b i)‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)) hM

theorem norm_rep_le {n : ℕ} [NeZero n] (b : Basis ι ℤ (𝓞 K))
    (x : ModO K n) (σ : K →+* ℂ) :
    ‖σ (rep b x)‖ ≤ repConstant b * n := by
  refine norm_le _ _ _ (Nat.cast_nonneg _) (fun i => ?_)
  obtain ⟨h₁, h₂⟩ := rep_bound b x i
  rw [abs_of_nonneg (Int.cast_nonneg h₁)]
  exact_mod_cast h₂.le

end OAI.NumberTheory.Beal.ModO
