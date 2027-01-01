/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Ring

/-! The finite Gram calculation in Lemma 3.4(iii). The measure on root
assignments includes their shared degree-deficit factors. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators Matrix

variable {I X : Type*} [Fintype I] [Fintype X]

/-- A matrix of products of extension weights, summed over root assignments. -/
noncomputable def gram (μ : X → ℝ) (extend : I → X → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ x, μ x * (extend i x * extend j x)

theorem gram_quadratic (μ : X → ℝ) (extend : I → X → ℝ) (c : I → ℝ) :
    (∑ i, ∑ j, c i * gram μ extend i j * c j) =
      ∑ x, μ x * (∑ i, c i * extend i x) ^ 2 := by
  let f (x : X) (i : I) := c i * extend i x
  calc
    _ = ∑ i, ∑ j, ∑ x, μ x * (f x i * f x j) := by
      simp only [gram, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => by unfold f; ring
    _ = ∑ i, ∑ x, ∑ j, μ x * (f x i * f x j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ j, μ x * (f x i * f x j) := Finset.sum_comm
    _ = ∑ x, μ x * (∑ i, f x i) ^ 2 := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype I] in
/-- Products of extension weights over a nonnegative root measure form a
positive semidefinite matrix, for every finite list and every real coefficient vector. -/
theorem gram_posSemidef [Finite I] (μ : X → ℝ) (extend : I → X → ℝ) (hμ : ∀ x, 0 ≤ μ x) :
    (gram μ extend).PosSemidef := by
  let _ := Fintype.ofFinite I
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (gram μ extend)ᴴ = gram μ extend
    ext i j
    simp only [gram, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (extend j x) (extend i x)]
  · intro c
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, ← mul_assoc]
    rw [gram_quadratic]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)

end EN.Certificate
