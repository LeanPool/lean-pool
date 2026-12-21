/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Raw
public import LeanPool.OrdinaryChowla.PrimeTwist.ClearEval

/-! # Removing the integral horizontal transfer

The normalized polynomial is the homogeneous dilation by b followed by
right multiplication by the inverse of the horizontal polynomial R.
-/

@[expose] public section
noncomputable section

/-! ## Coefficients of a central bracket

All sums are truncated at their indicated degrees. Doubling the degree
retains every coefficient of a bracket of two horizontal coordinates.
-/

section

open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

/-- Extend a coefficient list by zero beyond degree `d`. -/
def pad {R : Type*} [Zero R] (d : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  if n ≤ d then a n else 0

/-- Sum the contributions of all pairs of degrees adding up to `n`. -/
def collect {R : Type*} [AddCommMonoid R] (d : ℕ) (w : ℕ → ℕ → R) (n : ℕ) :=
  ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), if i + j = n then w i j else 0

theorem eval_pad (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    coeffEval (2 * d) (pad d a) t = coeffEval d a t := by
  have hs : range (d + 1) ⊆ range (2 * d + 1) := range_mono (by omega)
  unfold coeffEval
  rw [← sum_subset hs (f := fun n => pad d a n * t ^ n) (by
    intro n _ hn
    simp only [mem_range] at hn
    simp [pad, show ¬ n ≤ d by omega])]
  apply sum_congr rfl
  intro n hn
  simp [pad, Nat.le_of_lt_succ (mem_range.mp hn)]

theorem eval_collect (d : ℕ) (w : ℕ → ℕ → ℝ) (t : ℝ) :
    coeffEval (2 * d) (collect d w) t =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), w i j * t ^ (i + j) := by
  simp only [coeffEval, collect, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h : i + j ∈ range (2 * d + 1) := by
    rw [mem_range] at hi hj ⊢
    omega
  simp [ite_mul, h]

theorem eval_form (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℝ) (t : ℝ) :
    coeffEval (2 * d) (collect d (fun i j => B.apply (x i) (y j))) t =
    B.apply (vectorEval d x t) (vectorEval d y t) := by
  rw [eval_collect, B.flip (vectorEval d x t), B.eval_vector, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [B.flip (vectorEval d y t), B.eval_vector, neg_mul, neg_neg, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [pow_add]
  ring

theorem eval_sub (d : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => f n - g n) t = coeffEval d f t - coeffEval d g t := by
  simp only [coeffEval, sub_mul, sum_sub_distrib]

theorem eval_scale (d : ℕ) (b : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => b * f n) t = b * coeffEval d f t := by
  simp only [coeffEval, mul_sum, mul_assoc]

end Chowla.Lift.Poly

end

open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

/-- Horizontal coefficients after rescaling and subtraction of the integer part. -/
def normalVector (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) :
    ℕ → ι → ℝ :=
  fun n i => pad d (fun j => (b : ℝ) * v j i - R j i) n

/-- Central coefficients with the bracket correction for horizontal normalization. -/
def normalCenter [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) : ℕ → ℝ :=
  fun n => pad d (fun j => (b : ℝ) ^ 2 * z j) n -
    collect d (fun j l => B.apply ((b : ℝ) • v j) (fun i => (R l i : ℝ))) n

theorem normalVector_eval (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval (2 * d) (normalVector d b v R) t =
      (b : ℝ) • vectorEval d v t - rightVector d 1 R t := by
  funext i
  simp only [normalVector, vectorEval, rightVector, rightEval, Nat.cast_one, div_one,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [eval_pad, eval_sub, eval_scale]

theorem right_unit_eval (d : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval d (fun l i => (R l i : ℝ)) t = rightVector d 1 R t := by
  funext i
  simp only [vectorEval, rightVector, rightEval, Nat.cast_one, div_one]

theorem normalCenter_eval [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    coeffEval (2 * d) (normalCenter B d b v z R) t =
      (b : ℝ) ^ 2 * coeffEval d z t - B.apply ((b : ℝ) • vectorEval d v t)
        (rightVector d 1 R t) := by
  unfold normalCenter
  rw [eval_sub, eval_pad, eval_scale,
    eval_form B d (fun j => (b : ℝ) • v j) (fun l i => (R l i : ℝ))]
  have hx : vectorEval d (fun j => (b : ℝ) • v j) t = (b : ℝ) • vectorEval d v t := by
    funext i
    simp only [vectorEval, Pi.smul_apply, smul_eq_mul]
    rw [eval_scale]
  rw [hx, right_unit_eval]

end Chowla.Lift.Poly
