/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bipartition.Normal

/-! # The integral right factor after normalization -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} {b₀ b : ℕ}

/-- Coefficients after the change of variable `t ↦ p * t`. -/
def stretch (p : ℕ) (R : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun j i => (p : ℤ) ^ j * R j i

theorem stretch_eval (d p : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (stretch p R) t = rightVector d 1 R (p * t) := by
  funext i
  simp only [rightVector, rightEval, coeffEval, stretch, Nat.cast_one, div_one, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, mul_pow]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem denominator_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b) :
    ((b / b₀ : ℕ) : ℝ) = b / (b₀ : ℝ) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast Nat.div_mul_cancel hd

theorem coefficient_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => ((b / b₀ : ℕ) : ℤ) * D n) t =
      (b : ℝ) * (rightEval d D t / b₀) := by
  simp only [rightEval, Int.cast_mul, Int.cast_natCast, denominator_clear hb₀ hd]
  rw [eval_scale]
  ring

/-- Rescale horizontal coefficients from denominator `b₀` to the common denominator `b`. -/
def clearHorizontal (b b₀ : ℕ) (c : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun n i => ((b / b₀ : ℕ) : ℤ) * c n i

theorem horizontal_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (clearHorizontal b b₀ c) t = (b : ℝ) • rightVector d b₀ c t := by
  funext i
  simp only [rightVector, clearHorizontal, Nat.cast_one, div_one, Pi.smul_apply, smul_eq_mul]
  exact coefficient_clear hb₀ hd d (fun j => c j i) t

theorem right_pad (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    rightEval (2 * d) (pad d a) t = rightEval d a t := by
  have he : (fun n => ((pad d a n : ℤ) : ℝ)) = pad d (fun n => (a n : ℝ)) := by
    ext n
    simp [pad]
  rw [rightEval, he, eval_pad]
  rfl

theorem right_sub (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n - g n) t = rightEval d f t - rightEval d g t := by
  simp only [rightEval, Int.cast_sub, eval_sub]

theorem right_add (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n + g n) t = rightEval d f t + rightEval d g t := by
  simp only [rightEval, coeffEval, Int.cast_add, add_mul, sum_add_distrib]

variable [Fintype ι]

/-- Integer coefficients of the bracket pairing, grouped by total degree. -/
def intForm (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) : ℕ → ℤ :=
  collect d fun a b => ∑ j, (∑ i, B.M i j * x a i) * y b j

theorem intForm_eval (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2 * d) (intForm B d x y) t =
      B.apply (rightVector d 1 x t) (rightVector d 1 y t) := by
  let u (a : ℕ) (i : ι) := (x a i : ℝ)
  let v (a : ℕ) (i : ι) := (y a i : ℝ)
  have he : (fun n => (intForm B d x y n : ℝ)) =
      collect d (fun a b => B.apply (u a) (v b)) := by
    ext n
    simp [intForm, collect, Bracket.apply, u, v]
  rw [rightEval, he, eval_form]
  unfold u v
  rw [right_unit_eval, right_unit_eval]

/-- Central coefficients after clearing denominators and dilating the two endpoints. -/
def clearedCenter (B : Bracket ι) (d b b₀ p q : ℕ)
    (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (Rx Ry : ℕ → ι → ℤ) : ℕ → ℤ :=
  let a := clearHorizontal b b₀ c
  let x := stretch q Rx
  let y := stretch p Ry
  fun n => pad d (fun j => ((b ^ 2 / b₀ : ℕ) : ℤ) * D j) n +
    intForm B d y a n - intForm B d y x n - intForm B d a x n

theorem clearedCenter_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (B : Bracket ι) (d p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ)
    (Rx Ry : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2 * d) (clearedCenter B d b b₀ p q c D Rx Ry) t =
      (b : ℝ) ^ 2 * (rightEval d D t / b₀) +
      B.apply (rightVector d 1 Ry (p * t)) ((b : ℝ) • rightVector d b₀ c t) -
      B.apply (rightVector d 1 Ry (p * t)) (rightVector d 1 Rx (q * t)) -
      B.apply ((b : ℝ) • rightVector d b₀ c t) (rightVector d 1 Rx (q * t)) := by
  have h₂ : b₀ ∣ b ^ 2 := dvd_pow hd (by decide)
  unfold clearedCenter
  simp only [right_sub, right_add, right_pad, intForm_eval, stretch_eval, horizontal_clear hb₀ hd,
    coefficient_clear hb₀ h₂, Nat.cast_pow]

end Chowla.Lift.Poly
