/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperExp

/-! # Nonnegative fractions for integer interval checks -/

public section

namespace Lieb.Scalar
open LiebAll.Cycles Real

/-- A nonnegative fraction with a positive denominator, used for exact scalar certificates. -/
structure Frac where
  /-- The numerator of the nonnegative fraction. -/
  num : ℕ
  /-- The positive denominator of the fraction. -/
  den : ℕ
  pos : 0 < den

namespace Frac

@[expose] def ofNat (n : ℕ) : Frac := ⟨n,1,one_pos⟩
instance (n : ℕ) : OfNat Frac n := ⟨ofNat n⟩
instance : Add Frac := ⟨fun x y =>
  ⟨x.num*y.den + y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Frac := ⟨fun x y =>
  ⟨x.num*y.den - y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩⟩
instance : Mul Frac := ⟨fun x y =>
  ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩⟩
instance : Div Frac := ⟨fun x y =>
  ⟨x.num*y.den,x.den*max y.num 1,Nat.mul_pos x.pos (by omega)⟩⟩
/-- Compares fractions using their cross products. -/
@[expose] def le (x y : Frac) : Bool := decide (x.num*y.den ≤ y.num*x.den)
/-- Chooses the lesser of two nonnegative fractions. -/
@[expose] def min (x y : Frac) := if x.le y then x else y
/-- The fixed-point upper bound on the exponential of a fraction. -/
@[expose] def up (x : Frac) : Frac := ⟨upperExp scale x.num x.den,scale,scale_pos⟩
/-- The fixed-point lower bound on the exponential of a fraction. -/
@[expose] def down (x : Frac) : Frac := ⟨lower x.num x.den,scale,scale_pos⟩
/-- Checks the argument range needed by the repeated-squaring upper bound. -/
@[expose] def valid (x : Frac) : Bool := decide (x.num < x.den*2^30)

/-- The real value of the exact fraction. -/
@[expose] noncomputable def val (x : Frac) := x.num / (x.den:ℝ)

variable {x y : Frac}

theorem den_pos (x : Frac) : 0 < (x.den:ℝ) := Nat.cast_pos.mpr x.pos

theorem nonneg (x : Frac) : 0 ≤ x.val := by unfold val; positivity

theorem val_mk (a b : ℕ) (h : 0 < b) :
    (Frac.mk a b h).val = a / (b:ℝ) := rfl

@[simp] theorem val_nat (n : ℕ) : (ofNat n).val = n := by simp [val, ofNat]

@[simp] theorem val_lit (n : ℕ) : (OfNat.ofNat n : Frac).val = n := val_nat n

@[simp] theorem val_add (x y : Frac) : (x+y).val = x.val + y.val := by
  have hx := den_pos x
  have hy := den_pos y
  change ((x.num*y.den + y.num*x.den : ℕ) : ℝ) / ((x.den*y.den : ℕ) : ℝ) = _
  unfold val
  push_cast
  field_simp

@[simp] theorem val_mul (x y : Frac) : (x*y).val = x.val * y.val := by
  change ((x.num*y.num : ℕ) : ℝ) / ((x.den*y.den : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  rfl

@[simp] theorem le_iff : x.le y = true ↔ x.val ≤ y.val := by
  rw [le, decide_eq_true_eq, val, val, div_le_div_iff₀ (den_pos x) (den_pos y)]
  norm_cast

@[simp] theorem pos_iff : 0 < x.num ↔ 0 < x.val := by
  rw [val, lt_div_iff₀ (den_pos x), zero_mul, Nat.cast_pos]

theorem val_sub (h : y.val ≤ x.val) : (x-y).val = x.val - y.val := by
  have hx := den_pos x
  have hy := den_pos y
  have hh : y.num*x.den ≤ x.num*y.den := of_decide_eq_true (le_iff.mpr h)
  change ((x.num*y.den - y.num*x.den : ℕ) : ℝ) / ((x.den*y.den : ℕ) : ℝ) = _
  rw [Nat.cast_sub hh]
  unfold val
  push_cast
  field_simp

theorem val_div (x : Frac) (h : 0 < y.val) : (x/y).val = x.val / y.val := by
  have hy := pos_iff.mpr h
  change ((x.num*y.den : ℕ) : ℝ) / ((x.den * max y.num 1 : ℕ) : ℝ) = _
  rw [max_eq_left hy, Nat.cast_mul, Nat.cast_mul]
  unfold val
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

@[simp] theorem val_min (x y : Frac) : (x.min y).val = Min.min x.val y.val := by
  simp only [min, le_iff]
  split <;> simp_all [min_def]

theorem exp_up (hx : x.valid = true) : exp x.val ≤ x.up.val := by
  rw [up, val_mk _ scale scale_pos, le_div_iff₀ (Nat.cast_pos.mpr scale_pos), mul_comm]
  exact upperExp_ge scale_pos x.pos (of_decide_eq_true hx)

theorem down_exp (x : Frac) : x.down.val ≤ exp x.val := by
  rw [down, val_mk, div_le_iff₀ (Nat.cast_pos.mpr scale_pos), mul_comm]
  exact lower_le _ _ x.pos

end Frac
end Lieb.Scalar
