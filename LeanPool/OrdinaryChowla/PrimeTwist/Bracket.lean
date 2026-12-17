/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartObstruction

/-!
# Integral alternating central forms

For a nonzero form the induced horizontal row contains a nonzero
integer column. Its size and the bilinear errors are explicit.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {D K : ℝ}

/-- Integral alternating matrix of a scalar central coordinate. -/
structure Bracket (α : Type*) where
  /-- Integer matrix specifying the bracket in coordinates. -/
  M : α → α → ℤ
  skew : ∀ i j, M i j = - M j i
  nonzero : ∃ i j, M i j ≠ 0

namespace Bracket

/-- Bilinear pairing of two coordinate vectors through the bracket matrix. -/
def apply (B : Bracket α) (x y : α → ℝ) : ℝ :=
  ∑ j, (∑ i, (B.M i j : ℝ) * x i) * y j

/-- Twice the contraction of the first argument against column `j`. -/
def row (B : Bracket α) (x : α → ℝ) (j : α) : ℝ :=
  2 * ∑ i, (B.M i j : ℝ) * x i

/-- Every matrix coefficient has absolute value at most `D`. -/
def Bounded (B : Bracket α) (D : ℝ) : Prop :=
  ∀ i j, |(B.M i j : ℝ)| ≤ D

variable (B : Bracket α)

theorem add_left (x y z : α → ℝ) :
    B.apply (x + y) z = B.apply x z + B.apply y z := by
  simp only [apply, Pi.add_apply, mul_add, sum_add_distrib, add_mul]

theorem add_right (x y z : α → ℝ) :
    B.apply x (y + z) = B.apply x y + B.apply x z := by
  simp only [apply, Pi.add_apply, mul_add, sum_add_distrib]

theorem smul_left (a : ℝ) (x y : α → ℝ) : B.apply (a • x) y = a * B.apply x y := by
  simp only [apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem smul_right (a : ℝ) (x y : α → ℝ) : B.apply x (a • y) = a * B.apply x y := by
  simp only [apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem flip (x y : α → ℝ) : B.apply x y = - B.apply y x := by
  simp only [apply, sum_mul, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [B.skew i j, Int.cast_neg]
  ring

@[simp] theorem self (x : α → ℝ) : B.apply x x = 0 := by linarith [B.flip x x]

theorem row_eval (x y : α → ℝ) : ∑ j, B.row x j * y j = 2 * B.apply x y := by
  rw [apply, mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

variable {B}

omit [Fintype α] in
theorem Bounded.nonneg (h : B.Bounded D) : 0 ≤ D := by
  obtain ⟨i, j, _⟩ := B.nonzero
  exact (abs_nonneg _).trans (h i j)

theorem Bounded.column (h : B.Bounded D) (W : α → ℝ) : HasColumn W (B.row W) (2 * D) := by
  obtain ⟨i, j, hn⟩ := B.nonzero
  refine ⟨j, fun t => 2 * B.M t j, ?_, ?_, ?_⟩
  · intro hm
    have hh : 2 * B.M i j = 0 := congrFun hm i
    exact hn (by omega)
  · intro t
    rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (h t j) (by norm_num)
  · rw [row, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    push_cast
    ring

theorem Bounded.eval (h : B.Bounded D) (hK : 0 ≤ K)
    {x y : α → ℝ} (hx : ∀ i, |x i| ≤ K) (hy : ∀ i, |y i| ≤ K) :
    |B.apply x y| ≤ (Fintype.card α : ℝ) ^ 2 * D * K ^ 2 := by
  have hD := h.nonneg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : α, (∑ _i : α, D * K) * K := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans ?_) (hy j) (abs_nonneg _) (by positivity)
      exact sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (h i j) (hx i) (abs_nonneg _) hD
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Bracket

end Chowla.PrimeTwist.Spectrum
