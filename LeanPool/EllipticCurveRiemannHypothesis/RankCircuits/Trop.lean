/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Trop.Tactic

/-! # Almost-order and almost-equality relations -/

public section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

theorem AlmostLE.of_le (h : x ≤ y) : x ≤ₐ[g] y := by trop

theorem AlmostLE.refl (x : K) : x ≤ₐ[g] x := .of_le le_rfl

theorem AlmostLE.trans (h : x ≤ₐ[g] y) (j : y ≤ₐ[g] z) : x ≤ₐ[g] z := by trop

theorem AlmostLE.antisymm (h : x ≤ₐ[g] y) (j : y ≤ₐ[g] x) : x =ₐ[g] y := by trop

theorem AlmostEq.refl (x : K) : x =ₐ[g] x :=
  AlmostLE.antisymm (.refl x) (.refl x)

theorem AlmostEq.symm (h : x =ₐ[g] y) : y =ₐ[g] x := by trop

theorem AlmostEq.trans (h : x =ₐ[g] y) (j : y =ₐ[g] z) : x =ₐ[g] z := by trop

theorem AlmostEq.le (h : x =ₐ[g] y) : x ≤ₐ[g] y := by trop

theorem AlmostLE.add (h : x ≤ₐ[g] y) (j : z ≤ₐ[g] w) : x+z ≤ₐ[g] y+w := by trop

theorem AlmostEq.add (h : x =ₐ[g] y) (j : z =ₐ[g] w) : x+z =ₐ[g] y+w := by trop

theorem AlmostLE.mul_right_nonneg (h : x ≤ₐ[g] y) (p : 0 ≤ z) (b : z ≼ₐ[g] 1) :
    x*z ≤ₐ[g] y*z := by trop +ring [(x-y)*z]

theorem AlmostLE.mul_left_nonneg (h : x ≤ₐ[g] y) (p : 0 ≤ z) (b : z ≼ₐ[g] 1) :
    z*x ≤ₐ[g] z*y := by rw [mul_comm z, mul_comm z]; exact h.mul_right_nonneg p b

theorem AlmostEq.mul_right (h : x =ₐ[g] y) (b : z ≼ₐ[g] 1) : x*z =ₐ[g] y*z :=
  by trop +ring [(x-y)*z]

theorem AlmostEq.mul_left (h : x =ₐ[g] y) (b : z ≼ₐ[g] 1) : z*x =ₐ[g] z*y :=
  by rw [mul_comm z, mul_comm z]; exact h.mul_right b

theorem AlmostEq.mul (h : x =ₐ[g] y) (j : z =ₐ[g] w) (a : x ≼ₐ[g] 1) (b : z ≼ₐ[g] 1) :
    x*z =ₐ[g] y*w :=
  (h.mul_right b).trans (j.mul_left (by trop only [a,h]))

theorem AlmostEq.pow (h : x =ₐ[g] y) (a : x ≼ₐ[g] 1) (n : ℕ) :
    x^n =ₐ[g] y^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (by simpa using a.pow n) a

/-- Lets `calc` chain two `Grow g` relations into `Grow g`. -/
scoped instance : Trans (Grow g) (Grow g) (Grow g) := ⟨Grow.trans⟩
/-- Lets `calc` chain `Grow g` followed by `Much g` into `Much g`. -/
scoped instance : Trans (Grow g) (Much g) (Much g) := ⟨Grow.trans_much⟩
/-- Lets `calc` chain `Much g` followed by `Grow g` into `Much g`. -/
scoped instance : Trans (Much g) (Grow g) (Much g) := ⟨Much.trans_grow⟩
/-- Lets `calc` chain two `Much g` relations into `Much g`. -/
scoped instance : Trans (Much g) (Much g) (Much g) := ⟨Much.trans⟩

/-- Lets `calc` chain two `AlmostLE g` relations into `AlmostLE g`. -/
scoped instance : Trans (AlmostLE g) (AlmostLE g) (AlmostLE g) := ⟨AlmostLE.trans⟩
/-- Lets `calc` chain two `AlmostEq g` relations into `AlmostEq g`. -/
scoped instance : Trans (AlmostEq g) (AlmostEq g) (AlmostEq g) := ⟨AlmostEq.trans⟩
/-- Lets `calc` chain `AlmostLE g` followed by `AlmostEq g` into `AlmostLE g`. -/
scoped instance : Trans (AlmostLE g) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => h.trans j.le⟩
/-- Lets `calc` chain `AlmostEq g` followed by `AlmostLE g` into `AlmostLE g`. -/
scoped instance : Trans (AlmostEq g) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => h.le.trans j⟩

/-- Lets `calc` chain `≤` followed by `AlmostLE g` into `AlmostLE g`. -/
scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j⟩
/-- Lets `calc` chain `AlmostLE g` followed by `≤` into `AlmostLE g`. -/
scoped instance : Trans (AlmostLE g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.trans (.of_le j)⟩
/-- Lets `calc` chain `≤` followed by `AlmostEq g` into `AlmostLE g`. -/
scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j.le⟩
/-- Lets `calc` chain `AlmostEq g` followed by `≤` into `AlmostLE g`. -/
scoped instance : Trans (AlmostEq g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.le.trans (.of_le j)⟩

end OAI.NumberTheory.RankCircuits.Growth
