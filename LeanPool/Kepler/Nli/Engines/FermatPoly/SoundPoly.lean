/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.FermatPoly.Core
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sound Poly

Kepler.Nli.Engines.FermatPoly.SoundPoly — Polynomial Ring, `2^48` `SN` Arithmetic,
Total-Degree Invariants & Closed-Form Rounding Error Bounds for `FermatPoly.Core`.

Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.FermatPoly


/-! ## 0. Raw `Nat.*` Bridge Lemmas & `2^48` Scale Constants -/

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl

theorem pS32_pos : (0 : ℝ) < (pS32 : ℝ) := by norm_num [pS32]
theorem pS48_pos : (0 : ℝ) < (pS48N : ℝ) := by norm_num [pS48N]
theorem pS48I_eq : (pS48I : ℝ) = (pS48N : ℝ) := by norm_num [pS48I, pS48N]
theorem pS48_eq_mul : (pS48N : ℝ) = (pS32 : ℝ) * (pSh16I : ℝ) := by norm_num [pS48N, pS32, pSh16I]
theorem pSh16_eq : (pSh16N : ℝ) = (pSh16I : ℝ) := by norm_num [pSh16N, pSh16I]

/-! ## 1. Exact `ZP6` Polynomial Ring Evaluation & Base Identities -/

/-- Evaluate the outer coefficient list by Horner's rule. -/
def evalL {α} (ev : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: ps => ev a + x * evalL ev x ps

/-- Evaluate a 1-variable polynomial with integer coefficients as a real value. -/
def evalZ1 (x6 : ℝ) : ZP1 → ℝ := evalL (fun k : Int => (k : ℝ)) x6
/-- Evaluate a 2-variable polynomial with integer coefficients as a real value. -/
def evalZ2 (x5 x6 : ℝ) : ZP2 → ℝ := evalL (evalZ1 x6) x5
/-- Evaluate a 3-variable polynomial with integer coefficients as a real value. -/
def evalZ3 (x4 x5 x6 : ℝ) : ZP3 → ℝ := evalL (evalZ2 x5 x6) x4
/-- Evaluate a 4-variable polynomial with integer coefficients as a real value. -/
def evalZ4 (x3 x4 x5 x6 : ℝ) : ZP4 → ℝ := evalL (evalZ3 x4 x5 x6) x3
/-- Evaluate a 5-variable polynomial with integer coefficients as a real value. -/
def evalZ5 (x2 x3 x4 x5 x6 : ℝ) : ZP5 → ℝ := evalL (evalZ4 x3 x4 x5 x6) x2
/-- Evaluate a 6-variable polynomial with integer coefficients as a real value. -/
def evalZ6 (x1 x2 x3 x4 x5 x6 : ℝ) : ZP6 → ℝ := evalL (evalZ5 x2 x3 x4 x5 x6) x1

private theorem evalL_addLT {α} (ev : α → ℝ) (isZ : α → Bool) (add : α → α → α)
    (hisZ : ∀ a, isZ a = true → ev a = 0)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (x : ℝ) :
    ∀ xs ys : List α, evalL ev x (addLT isZ add xs ys) = evalL ev x xs + evalL ev x ys
  | [], ys => by simp [addLT, evalL]
  | a :: xs, [] => by simp [addLT, evalL]
  | a :: xs, b :: ys => by
      have ih := evalL_addLT ev isZ add hisZ hadd x xs ys
      unfold addLT; dsimp only
      cases hr : addLT isZ add xs ys with
      | nil =>
          rw [hr] at ih
          split_ifs with hz
          · have h0 := hisZ _ hz; rw [hadd] at h0; simp only [evalL] at ih ⊢; linear_combination -h0
            + x * ih
          · simp only [evalL, hadd] at ih ⊢; linear_combination x * ih
      | cons _ _ =>
          rw [hr] at ih; simp only [evalL, hadd] at ih ⊢; linear_combination x * ih

private theorem evalL_scLT {α} (ev : α → ℝ) (isZ : α → Bool) (sc : α → α) (c : ℝ)
    (hisZ : ∀ a, isZ a = true → ev a = 0)
    (hsc : ∀ a, ev (sc a) = c * ev a) (x : ℝ) :
    ∀ xs : List α, evalL ev x (scLT isZ sc xs) = c * evalL ev x xs
  | [] => by simp [scLT, evalL]
  | a :: xs => by
      have ih := evalL_scLT ev isZ sc c hisZ hsc x xs
      unfold scLT; dsimp only
      cases hr : scLT isZ sc xs with
      | nil =>
          rw [hr] at ih
          split_ifs with hz
          · have h0 := hisZ _ hz; rw [hsc] at h0; simp only [evalL] at ih ⊢; linear_combination -h0
            + x * ih
          · simp only [evalL, hsc] at ih ⊢; linear_combination x * ih
      | cons _ _ =>
          rw [hr] at ih; simp only [evalL, hsc] at ih ⊢; linear_combination x * ih

private theorem evalL_mulLT {α} (ev : α → ℝ) (zero : α) (isZ : α → Bool) (add mul : α → α → α)
    (hzero : ev zero = 0) (hisZ : ∀ a, isZ a = true → ev a = 0)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : ℝ) :
    ∀ xs ys : List α, evalL ev x (mulLT zero isZ add mul xs ys) = evalL ev x xs * evalL ev x ys
  | [], ys => by simp [mulLT, evalL]
  | a :: xs, [] => by simp [mulLT, evalL]
  | a :: xs, b :: ys => by
      have ih := evalL_mulLT ev zero isZ add mul hzero hisZ hadd hmul x xs (b :: ys)
      unfold mulLT; dsimp only
      have hhead : evalL ev x (if isZ a = true then [] else scLT isZ (mul a) (b :: ys)) = ev a *
        evalL ev x (b :: ys) := by
        split_ifs with hz
        · simp [evalL, hisZ _ hz]
        · exact evalL_scLT ev isZ (mul a) (ev a) hisZ (hmul a) x (b :: ys)
      cases ht : mulLT zero isZ add mul xs (b :: ys) with
      | nil =>
          rw [ht] at ih; simp only [evalL] at ih ⊢; rw [hhead]; simp only [evalL];
            linear_combination x * ih
      | cons _ _ =>
          rw [evalL_addLT ev isZ add hisZ hadd x, hhead, ← ht]
          simp only [evalL, hzero, zero_add] at ih ⊢; rw [ih]; ring

private theorem isZInt_ev (k : Int) (h : isZInt k = true) : (k : ℝ) = 0 := by
  have hz : k = 0 := beq_iff_eq.mp h
  simp only [hz, Int.cast_zero]
private theorem isZL_ev {α} (ev : α → ℝ) (x : ℝ) (l : List α) (h : isZL l = true) : evalL ev x l = 0
  := by
  cases l with | nil => rfl | cons _ _ => simp [isZL] at h

private theorem evalZ1_add (x6 : ℝ) (a b : ZP1) :
    evalZ1 x6 (addZ1 a b) = evalZ1 x6 a + evalZ1 x6 b :=
  evalL_addLT _ isZInt Int.add isZInt_ev (fun a b => Int.cast_add a b) x6 a b
private theorem evalZ2_add (x5 x6 : ℝ) (a b : ZP2) : evalZ2 x5 x6 (addZ2 a b) = evalZ2 x5 x6 a +
  evalZ2 x5 x6 b :=
  evalL_addLT _ isZL addZ1 (isZL_ev _ x6) (evalZ1_add x6) x5 a b
private theorem evalZ3_add (x4 x5 x6 : ℝ) (a b : ZP3) : evalZ3 x4 x5 x6 (addZ3 a b) = evalZ3 x4 x5
  x6 a + evalZ3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ2 (isZL_ev _ x5) (evalZ2_add x5 x6) x4 a b
private theorem evalZ4_add (x3 x4 x5 x6 : ℝ) (a b : ZP4) : evalZ4 x3 x4 x5 x6 (addZ4 a b) = evalZ4
  x3 x4 x5 x6 a + evalZ4 x3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ3 (isZL_ev _ x4) (evalZ3_add x4 x5 x6) x3 a b
private theorem evalZ5_add (x2 x3 x4 x5 x6 : ℝ) (a b : ZP5) : evalZ5 x2 x3 x4 x5 x6 (addZ5 a b) =
  evalZ5 x2 x3 x4 x5 x6 a + evalZ5 x2 x3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ4 (isZL_ev _ x3) (evalZ4_add x3 x4 x5 x6) x2 a b
theorem evalZ6_add (x1 x2 x3 x4 x5 x6 : ℝ) (a b : ZP6) : evalZ6 x1 x2 x3 x4 x5 x6 (addZ6 a b) =
  evalZ6 x1 x2 x3 x4 x5 x6 a + evalZ6 x1 x2 x3 x4 x5 x6 b :=
  evalL_addLT _ isZL addZ5 (isZL_ev _ x2) (evalZ5_add x2 x3 x4 x5 x6) x1 a b

private theorem evalZ1_neg (x6 : ℝ) (a : ZP1) : evalZ1 x6 (negZ1 a) = -evalZ1 x6 a := by
  have h := evalL_scLT (fun k : Int => (k : ℝ)) isZInt Int.neg (-1) isZInt_ev (fun k => by
    change ((-k : Int) : ℝ) = -1 * (k : ℝ)
    rw [Int.cast_neg, neg_one_mul]) x6 a
  simpa [negZ1, evalZ1] using h
private theorem evalZ2_neg (x5 x6 : ℝ) (a : ZP2) : evalZ2 x5 x6 (negZ2 a) = -evalZ2 x5 x6 a := by
  simpa [negZ2, evalZ2] using
    evalL_scLT (evalZ1 x6) isZL negZ1 (-1) (isZL_ev _ x6)
      (fun p => by rw [evalZ1_neg, neg_one_mul]) x5 a
private theorem evalZ3_neg (x4 x5 x6 : ℝ) (a : ZP3) : evalZ3 x4 x5 x6 (negZ3 a) = -evalZ3 x4 x5 x6 a
  := by
  simpa [negZ3, evalZ3] using evalL_scLT (evalZ2 x5 x6) isZL negZ2 (-1) (isZL_ev _ x5) (fun p => by
    rw [evalZ2_neg]; ring) x4 a
private theorem evalZ4_neg (x3 x4 x5 x6 : ℝ) (a : ZP4) : evalZ4 x3 x4 x5 x6 (negZ4 a) = -evalZ4 x3
  x4 x5 x6 a := by
  simpa [negZ4, evalZ4] using evalL_scLT (evalZ3 x4 x5 x6) isZL negZ3 (-1) (isZL_ev _ x4) (fun p =>
    by rw [evalZ3_neg]; ring) x3 a
private theorem evalZ5_neg (x2 x3 x4 x5 x6 : ℝ) (a : ZP5) : evalZ5 x2 x3 x4 x5 x6 (negZ5 a) =
  -evalZ5 x2 x3 x4 x5 x6 a := by
  simpa [negZ5, evalZ5] using evalL_scLT (evalZ4 x3 x4 x5 x6) isZL negZ4 (-1) (isZL_ev _ x3) (fun p
    => by rw [evalZ4_neg]; ring) x2 a
private theorem evalZ6_neg (x1 x2 x3 x4 x5 x6 : ℝ) (a : ZP6) : evalZ6 x1 x2 x3 x4 x5 x6 (negZ6 a) =
  -evalZ6 x1 x2 x3 x4 x5 x6 a := by
  simpa [negZ6, evalZ6] using evalL_scLT (evalZ5 x2 x3 x4 x5 x6) isZL negZ5 (-1) (isZL_ev _ x2) (fun
    p => by rw [evalZ5_neg]; ring) x1 a

theorem evalZ6_sub (x1 x2 x3 x4 x5 x6 : ℝ) (a b : ZP6) :
    evalZ6 x1 x2 x3 x4 x5 x6 (subZ6 a b) = evalZ6 x1 x2 x3 x4 x5 x6 a - evalZ6 x1 x2 x3 x4 x5 x6 b
      := by
  unfold subZ6; rw [evalZ6_add, evalZ6_neg, sub_eq_add_neg]

private theorem evalZ1_mul (x6 : ℝ) (a b : ZP1) :
    evalZ1 x6 (mulZ1 a b) = evalZ1 x6 a * evalZ1 x6 b :=
  evalL_mulLT _ 0 isZInt Int.add Int.mul (by simp) isZInt_ev
    (fun a b => Int.cast_add a b) (fun a b => Int.cast_mul a b) x6 a b
private theorem evalZ2_mul (x5 x6 : ℝ) (a b : ZP2) : evalZ2 x5 x6 (mulZ2 a b) = evalZ2 x5 x6 a *
  evalZ2 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ1 mulZ1 rfl (isZL_ev _ x6) (evalZ1_add x6) (evalZ1_mul x6) x5 a b
private theorem evalZ3_mul (x4 x5 x6 : ℝ) (a b : ZP3) : evalZ3 x4 x5 x6 (mulZ3 a b) = evalZ3 x4 x5
  x6 a * evalZ3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ2 mulZ2 rfl (isZL_ev _ x5) (evalZ2_add x5 x6) (evalZ2_mul x5 x6) x4 a b
private theorem evalZ4_mul (x3 x4 x5 x6 : ℝ) (a b : ZP4) : evalZ4 x3 x4 x5 x6 (mulZ4 a b) = evalZ4
  x3 x4 x5 x6 a * evalZ4 x3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ3 mulZ3 rfl (isZL_ev _ x4) (evalZ3_add x4 x5 x6) (evalZ3_mul x4 x5 x6)
    x3 a b
private theorem evalZ5_mul (x2 x3 x4 x5 x6 : ℝ) (a b : ZP5) : evalZ5 x2 x3 x4 x5 x6 (mulZ5 a b) =
  evalZ5 x2 x3 x4 x5 x6 a * evalZ5 x2 x3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ4 mulZ4 rfl (isZL_ev _ x3) (evalZ4_add x3 x4 x5 x6) (evalZ4_mul x3 x4 x5
    x6) x2 a b
theorem evalZ6_mul (x1 x2 x3 x4 x5 x6 : ℝ) (a b : ZP6) : evalZ6 x1 x2 x3 x4 x5 x6 (mulZ6 a b) =
  evalZ6 x1 x2 x3 x4 x5 x6 a * evalZ6 x1 x2 x3 x4 x5 x6 b :=
  evalL_mulLT _ [] isZL addZ5 mulZ5 rfl (isZL_ev _ x2) (evalZ5_add x2 x3 x4 x5 x6) (evalZ5_mul x2 x3
    x4 x5 x6) x1 a b

private theorem evalZ6_zConst (k : Int) (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 (zConst k) = (k : ℝ) := by
  unfold zConst; split_ifs with hk
  · have hz : k = 0 := beq_iff_eq.mp hk
    subst k
    simp [evalZ6, evalL]
  · simp [evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]

private theorem evalZ6_zX1 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX1 = x1 := by simp
  [zX1, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX2 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX2 = x2 := by simp
  [zX2, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX3 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX3 = x3 := by simp
  [zX3, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX4 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX4 = x4 := by simp
  [zX4, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX5 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX5 = x5 := by simp
  [zX5, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]
private theorem evalZ6_zX6 (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zX6 = x6 := by simp
  [zX6, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2, evalZ1, evalL]

theorem evalZ6_zC1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zC1 =
      let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
      let S := x1 + x2 + x3 + x4 + x5 + x6
      let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
      let u := 4 * (x2 * x3) - a1 * a1
      let D := 4 * (x1 * (x2 * x3)) - x1 * (a1 * a1) - x2 * (a2 * a2) - x3 * (a3 * a3) + a1 * a2 *
        a3
      u * (D + x4 * Dp) - 4 * (x4 * D) * a1 := by
  rw [← zC1_eq]; unfold buildBaseZP6
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst, evalZ6_zX1, evalZ6_zX2, evalZ6_zX3,
    evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  push_cast; ring

theorem evalZ6_zC2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zC2 =
      let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
      let S := x1 + x2 + x3 + x4 + x5 + x6
      let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
      let D := 4 * (x1 * (x2 * x3)) - x1 * (a1 * a1) - x2 * (a2 * a2) - x3 * (a3 * a3) + a1 * a2 *
        a3
      let K2 := x3 * (2 * x3 + 3 * x6 - S) + (x2 - x4) * (x1 - x5)
      K2 * (D + x4 * Dp) + 2 * (x4 * D) * a2 := by
  rw [← zC2_eq]; unfold buildBaseZP6
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst, evalZ6_zX1, evalZ6_zX2, evalZ6_zX3,
    evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  norm_num; ring

theorem evalZ6_zC3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zC3 =
      let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
      let S := x1 + x2 + x3 + x4 + x5 + x6
      let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
      let D := 4 * (x1 * (x2 * x3)) - x1 * (a1 * a1) - x2 * (a2 * a2) - x3 * (a3 * a3) + a1 * a2 *
        a3
      let K3 := x2 * (2 * x2 + 3 * x5 - S) + (x3 - x4) * (x1 - x6)
      K3 * (D + x4 * Dp) + 2 * (x4 * D) * a3 := by
  rw [← zC3_eq]; unfold buildBaseZP6
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst, evalZ6_zX1, evalZ6_zX2, evalZ6_zX3,
    evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  norm_num; ring

theorem evalZ6_zQ0 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zQ0 =
      let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
      let D := 4 * (x1 * (x2 * x3)) - x1 * (a1 * a1) - x2 * (a2 * a2) - x3 * (a3 * a3) + a1 * a2 *
        a3
      (x4 * x4 - (x2 - x3) * (x2 - x3)) * D := by
  rw [← zQ0_eq]; unfold buildBaseZP6
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst, evalZ6_zX1, evalZ6_zX2, evalZ6_zX3,
    evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  norm_num

theorem evalZ6_zQ1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalZ6 x1 x2 x3 x4 x5 x6 zQ1 =
      let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
      let D := 4 * (x1 * (x2 * x3)) - x1 * (a1 * a1) - x2 * (a2 * a2) - x3 * (a3 * a3) + a1 * a2 *
        a3
      (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * D := by
  rw [← zQ1_eq]; unfold buildBaseZP6
  simp only [evalZ6_add, evalZ6_sub, evalZ6_mul, evalZ6_zConst, evalZ6_zX1, evalZ6_zX2, evalZ6_zX3,
    evalZ6_zX4, evalZ6_zX5, evalZ6_zX6]
  norm_num

/-! ## 2. `2^48` Sign-Magnitude `SN` Arithmetic & Exact `S1..S6` Operations -/

/-- Real value of a signed fixed-scale polynomial coefficient. -/
noncomputable def snVal : SN → ℝ
  | .pos n => (n : ℝ) / (pS48N : ℝ)
  | .neg n => -(n : ℝ) / (pS48N : ℝ)

theorem snVal_zero : snVal sn0 = 0 := by simp [snVal, sn0]

theorem snVal_ofInt (k : Int) : snVal (snOfInt k) = (k : ℝ) / (pS48N : ℝ) := by
  cases k with
  | ofNat n => simp [snOfInt, snVal]
  | negSucc n => simp [snOfInt, snVal, Int.cast_negSucc]

theorem snVal_abs (a : SN) : |snVal a| = (snAbs a : ℝ) / (pS48N : ℝ) := by
  cases a with
  | pos n => simp [snVal, snAbs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) (le_of_lt pS48_pos))]
  | neg n =>
      simp only [snVal, snAbs, neg_div, abs_neg]
      exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) (le_of_lt pS48_pos))

theorem snVal_add (a b : SN) : snVal (snAdd a b) = snVal a + snVal b := by
  cases a with
  | pos x =>
    cases b with
    | pos y => simp [snAdd, snVal, Nat.cast_add, add_div]
    | neg y =>
      unfold snAdd; dsimp only; split_ifs with h
      · simp only [snVal, nat_sub_eq]; rw [Nat.cast_sub (Nat.ble_eq.mp h)]; ring
      · simp only [snVal, nat_sub_eq]; rw [Nat.cast_sub (Nat.le_of_not_le (fun hle => h
        (Nat.ble_eq.mpr hle)))]; ring
  | neg x =>
    cases b with
    | pos y =>
      unfold snAdd; dsimp only; split_ifs with h
      · simp only [snVal, nat_sub_eq]; rw [Nat.cast_sub (Nat.ble_eq.mp h)]; ring
      · simp only [snVal, nat_sub_eq]; rw [Nat.cast_sub (Nat.le_of_not_le (fun hle => h
        (Nat.ble_eq.mpr hle)))]; ring
    | neg y => simp [snAdd, snVal, Nat.cast_add]; ring

theorem snVal_mulInt (k : Int) (s : SN) : snVal (snMulInt k s) = (k : ℝ) * snVal s := by
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      change snVal sn0 = _
      simp [snVal_zero]
    | succ m =>
      cases s with
      | pos n =>
        change snVal (SN.pos (Nat.mul (m + 1) n)) = _
        simp only [snVal, nat_mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
      | neg n =>
        change snVal (SN.neg (Nat.mul (m + 1) n)) = _
        simp only [snVal, nat_mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc m =>
    cases s with
    | pos n =>
      change snVal (SN.neg (Nat.mul (m + 1) n)) = _
      simp only [snVal, nat_mul_eq, Int.cast_negSucc, Nat.cast_mul, Nat.cast_succ]; ring
    | neg n =>
      change snVal (SN.pos (Nat.mul (m + 1) n)) = _
      simp only [snVal, nat_mul_eq, Int.cast_negSucc, Nat.cast_mul, Nat.cast_succ]; ring

private theorem nat_div_bounds (n : Nat) :
    ((n / pS48N : Nat) : ℝ) * (pS48N : ℝ) ≤ (n : ℝ) ∧
    (n : ℝ) ≤ (((n / pS48N : Nat) : ℝ) + 1) * (pS48N : ℝ) := by
  have h1 : n / pS48N * pS48N ≤ n := Nat.div_mul_le_self n pS48N
  have h2 : n ≤ (n / pS48N + 1) * pS48N := by
    have hlt := Nat.lt_div_mul_add (a := n) (b := pS48N) (by decide)
    have : n / pS48N * pS48N + pS48N = (n / pS48N + 1) * pS48N := by ring
    omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem snVal_mulC_err (c : Nat) (a : SN) :
    |snVal (snMulC c a) - ((c : ℝ) / (pS48N : ℝ)) * snVal a| ≤ 1 / (pS48N : ℝ) := by
  have hp := pS48_pos; have hp2 : (0 : ℝ) < (pS48N : ℝ) * (pS48N : ℝ) := mul_pos hp hp
  cases a with
  | pos m =>
    obtain ⟨h1, h2⟩ := nat_div_bounds (m * c)
    simp only [snMulC, snVal, nat_mul_eq, nat_div_eq, Nat.cast_mul] at h1 h2 ⊢; rw [abs_le]
    have hrew : ((m * c / pS48N : Nat) : ℝ) / (pS48N : ℝ) - (c : ℝ) / (pS48N : ℝ) * ((m : ℝ) /
      (pS48N : ℝ)) =
        (((m * c / pS48N : Nat) : ℝ) * (pS48N : ℝ) - (m : ℝ) * (c : ℝ)) / ((pS48N : ℝ) * (pS48N :
          ℝ)) := by
      field_simp [ne_of_gt hp]
    rw [hrew]
    constructor
    · calc
        -(1 / (pS48N : ℝ)) = -(pS48N : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) := by
          field_simp [ne_of_gt hp]
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hp2)
    · calc
        _ ≤ (pS48N : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hp2)
        _ = 1 / (pS48N : ℝ) := by field_simp [ne_of_gt hp]
  | neg m =>
    obtain ⟨h1, h2⟩ := nat_div_bounds (m * c)
    simp only [snMulC, snVal, nat_mul_eq, nat_div_eq, Nat.cast_mul] at h1 h2 ⊢; rw [abs_le]
    have hrew : -((m * c / pS48N : Nat) : ℝ) / (pS48N : ℝ) - (c : ℝ) / (pS48N : ℝ) * (-(m : ℝ) /
      (pS48N : ℝ)) =
        ((m : ℝ) * (c : ℝ) - ((m * c / pS48N : Nat) : ℝ) * (pS48N : ℝ)) / ((pS48N : ℝ) * (pS48N :
          ℝ)) := by
      field_simp [ne_of_gt hp]; ring
    rw [hrew]
    constructor
    · calc
        -(1 / (pS48N : ℝ)) = -(pS48N : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) := by
          field_simp [ne_of_gt hp]
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hp2)
    · calc
        _ ≤ (pS48N : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hp2)
        _ = 1 / (pS48N : ℝ) := by field_simp [ne_of_gt hp]

theorem mulFl48_le (a b : Nat) :
    (mulFl48 a b : ℝ) / (pS48N : ℝ) ≤ ((a : ℝ) / (pS48N : ℝ)) * ((b : ℝ) / (pS48N : ℝ)) := by
  have hp := pS48_pos; have hp2 : (0 : ℝ) < (pS48N : ℝ) * (pS48N : ℝ) := mul_pos hp hp
  have h1 := (nat_div_bounds (a * b)).1
  have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hp2)
  unfold mulFl48; simp only [nat_mul_eq, nat_div_eq]; push_cast at hdiv ⊢
  calc ((a * b / pS48N : Nat) : ℝ) / (pS48N : ℝ)
      = ((a * b / pS48N : Nat) : ℝ) * (pS48N : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) := by
        field_simp [ne_of_gt hp]
    _ ≤ (a : ℝ) * (b : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) := hdiv
    _ = ((a : ℝ) / (pS48N : ℝ)) * ((b : ℝ) / (pS48N : ℝ)) := by ring

theorem le_mulCeil48 (a b : Nat) :
    ((a : ℝ) / (pS48N : ℝ)) * ((b : ℝ) / (pS48N : ℝ)) ≤ (mulCeil48 a b : ℝ) / (pS48N : ℝ) := by
  have hp := pS48_pos; have hp2 : (0 : ℝ) < (pS48N : ℝ) * (pS48N : ℝ) := mul_pos hp hp
  have hnat : a * b ≤ ((pS48M1 + a * b) / pS48N) * pS48N := by
    have hlt := Nat.lt_div_mul_add (a := pS48M1 + a * b) (b := pS48N) (by decide)
    have hm1 : pS48M1 + 1 = pS48N := by decide
    omega
  have hr : (a : ℝ) * (b : ℝ) ≤ ((mulCeil48 a b : Nat) : ℝ) * (pS48N : ℝ) := by
    unfold mulCeil48; simp only [nat_add_eq, nat_mul_eq, nat_div_eq]; exact_mod_cast hnat
  have hdiv := div_le_div_of_nonneg_right hr (le_of_lt hp2)
  calc ((a : ℝ) / (pS48N : ℝ)) * ((b : ℝ) / (pS48N : ℝ))
      = (a : ℝ) * (b : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) := by ring
    _ ≤ ((mulCeil48 a b : Nat) : ℝ) * (pS48N : ℝ) / ((pS48N : ℝ) * (pS48N : ℝ)) := hdiv
    _ = (mulCeil48 a b : ℝ) / (pS48N : ℝ) := by field_simp [ne_of_gt hp]

/-- Evaluate a 1-variable polynomial with scaled signed coefficients as a real value. -/
noncomputable def evalS1 (u5 : ℝ) : S1 → ℝ := evalL snVal u5
/-- Evaluate a 2-variable polynomial with scaled signed coefficients as a real value. -/
noncomputable def evalS2 (u4 u5 : ℝ) : S2 → ℝ := evalL (evalS1 u5) u4
/-- Evaluate a 3-variable polynomial with scaled signed coefficients as a real value. -/
noncomputable def evalS3 (u3 u4 u5 : ℝ) : S3 → ℝ := evalL (evalS2 u4 u5) u3
/-- Evaluate a 4-variable polynomial with scaled signed coefficients as a real value. -/
noncomputable def evalS4 (u2 u3 u4 u5 : ℝ) : S4 → ℝ := evalL (evalS3 u3 u4 u5) u2
/-- Evaluate a 5-variable polynomial with scaled signed coefficients as a real value. -/
noncomputable def evalS5 (u1 u2 u3 u4 u5 : ℝ) : S5 → ℝ := evalL (evalS4 u2 u3 u4 u5) u1
/-- Evaluate a 6-variable polynomial with scaled signed coefficients as a real value. -/
noncomputable def evalS6 (u0 u1 u2 u3 u4 u5 : ℝ) : S6 → ℝ := evalL (evalS5 u1 u2 u3 u4 u5) u0

private theorem evalL_zip_add {α} (ev : α → ℝ) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (zip : List α → List α → List α)
    (hL : ∀ ys, zip [] ys = ys) (hR : ∀ xs, zip xs [] = xs)
    (hC : ∀ x xs y ys, zip (x :: xs) (y :: ys) = add x y :: zip xs ys) (u : ℝ) :
    ∀ a b : List α, evalL ev u (zip a b) = evalL ev u a + evalL ev u b
  | [], ys => by rw [hL]; simp [evalL]
  | x :: xs, [] => by rw [hR]; simp [evalL]
  | x :: xs, y :: ys => by
    rw [hC]
    simp only [evalL, hadd, evalL_zip_add ev add hadd zip hL hR hC u xs ys]
    ring

private theorem evalS1_add (u5 : ℝ) (a b : S1) : evalS1 u5 (addS1 a b) = evalS1 u5 a + evalS1 u5 b
  :=
  evalL_zip_add snVal snAdd snVal_add addS1 (fun _ => rfl) (fun xs => by cases xs <;> rfl) (fun _ _
    _ _ => rfl) u5 a b
private theorem evalS2_add (u4 u5 : ℝ) (a b : S2) : evalS2 u4 u5 (addS2 a b) = evalS2 u4 u5 a +
  evalS2 u4 u5 b :=
  evalL_zip_add (evalS1 u5) addS1 (evalS1_add u5) addS2 (fun _ => rfl) (fun xs => by cases xs <;>
    rfl) (fun _ _ _ _ => rfl) u4 a b
private theorem evalS3_add (u3 u4 u5 : ℝ) (a b : S3) : evalS3 u3 u4 u5 (addS3 a b) = evalS3 u3 u4 u5
  a + evalS3 u3 u4 u5 b :=
  evalL_zip_add (evalS2 u4 u5) addS2 (evalS2_add u4 u5) addS3 (fun _ => rfl) (fun xs => by cases xs
    <;> rfl) (fun _ _ _ _ => rfl) u3 a b
private theorem evalS4_add (u2 u3 u4 u5 : ℝ) (a b : S4) : evalS4 u2 u3 u4 u5 (addS4 a b) = evalS4 u2
  u3 u4 u5 a + evalS4 u2 u3 u4 u5 b :=
  evalL_zip_add (evalS3 u3 u4 u5) addS3 (evalS3_add u3 u4 u5) addS4 (fun _ => rfl) (fun xs => by
    cases xs <;> rfl) (fun _ _ _ _ => rfl) u2 a b
private theorem evalS5_add (u1 u2 u3 u4 u5 : ℝ) (a b : S5) : evalS5 u1 u2 u3 u4 u5 (addS5 a b) =
  evalS5 u1 u2 u3 u4 u5 a + evalS5 u1 u2 u3 u4 u5 b :=
  evalL_zip_add (evalS4 u2 u3 u4 u5) addS4 (evalS4_add u2 u3 u4 u5) addS5 (fun _ => rfl) (fun xs =>
    by cases xs <;> rfl) (fun _ _ _ _ => rfl) u1 a b
theorem evalS6_add (u0 u1 u2 u3 u4 u5 : ℝ) (a b : S6) : evalS6 u0 u1 u2 u3 u4 u5 (addS6 a b) =
  evalS6 u0 u1 u2 u3 u4 u5 a + evalS6 u0 u1 u2 u3 u4 u5 b :=
  evalL_zip_add (evalS5 u1 u2 u3 u4 u5) addS5 (evalS5_add u1 u2 u3 u4 u5) addS6 (fun _ => rfl) (fun
    xs => by cases xs <;> rfl) (fun _ _ _ _ => rfl) u0 a b

private theorem evalL_map_sc {α β} (evA : α → ℝ) (evB : β → ℝ) (f : α → β) (c : ℝ)
    (hf : ∀ a, evB (f a) = c * evA a) (g : List α → List β)
    (hN : g [] = []) (hC : ∀ a xs, g (a :: xs) = f a :: g xs) (u : ℝ) :
    ∀ xs : List α, evalL evB u (g xs) = c * evalL evA u xs
  | [] => by rw [hN]; simp [evalL]
  | a :: xs => by rw [hC]; simp only [evalL, hf, evalL_map_sc evA evB f c hf g hN hC u xs]; ring

private theorem evalS1_scZS (s : SN) (u5 : ℝ) (p : ZP1) : evalS1 u5 (scZS1 s p) = snVal s * evalZ1
  u5 p :=
  evalL_map_sc (fun k : Int => (k : ℝ)) snVal (fun k => snMulInt k s) (snVal s)
    (fun k => by rw [snVal_mulInt]; ring) (scZS1 s) rfl (fun _ _ => rfl) u5 p
private theorem evalS2_scZS (s : SN) (u4 u5 : ℝ) (p : ZP2) : evalS2 u4 u5 (scZS2 s p) = snVal s *
  evalZ2 u4 u5 p :=
  evalL_map_sc (evalZ1 u5) (evalS1 u5) (scZS1 s) (snVal s) (evalS1_scZS s u5) (scZS2 s) rfl (fun _ _
    => rfl) u4 p
private theorem evalS3_scZS (s : SN) (u3 u4 u5 : ℝ) (p : ZP3) : evalS3 u3 u4 u5 (scZS3 s p) = snVal
  s * evalZ3 u3 u4 u5 p :=
  evalL_map_sc (evalZ2 u4 u5) (evalS2 u4 u5) (scZS2 s) (snVal s) (evalS2_scZS s u4 u5) (scZS3 s) rfl
    (fun _ _ => rfl) u3 p
private theorem evalS4_scZS (s : SN) (u2 u3 u4 u5 : ℝ) (p : ZP4) : evalS4 u2 u3 u4 u5 (scZS4 s p) =
  snVal s * evalZ4 u2 u3 u4 u5 p :=
  evalL_map_sc (evalZ3 u3 u4 u5) (evalS3 u3 u4 u5) (scZS3 s) (snVal s) (evalS3_scZS s u3 u4 u5)
    (scZS4 s) rfl (fun _ _ => rfl) u2 p
private theorem evalS5_scZS (s : SN) (u1 u2 u3 u4 u5 : ℝ) (p : ZP5) : evalS5 u1 u2 u3 u4 u5 (scZS5 s
  p) = snVal s * evalZ5 u1 u2 u3 u4 u5 p :=
  evalL_map_sc (evalZ4 u2 u3 u4 u5) (evalS4 u2 u3 u4 u5) (scZS4 s) (snVal s) (evalS4_scZS s u2 u3 u4
    u5) (scZS5 s) rfl (fun _ _ => rfl) u1 p
theorem evalS6_scZS (s : SN) (u0 u1 u2 u3 u4 u5 : ℝ) (p : ZP6) : evalS6 u0 u1 u2 u3 u4 u5 (scZS6 s
  p) = snVal s * evalZ6 u0 u1 u2 u3 u4 u5 p :=
  evalL_map_sc (evalZ5 u1 u2 u3 u4 u5) (evalS5 u1 u2 u3 u4 u5) (scZS5 s) (snVal s) (evalS5_scZS s u1
    u2 u3 u4 u5) (scZS6 s) rfl (fun _ _ => rfl) u0 p

private theorem evalL_map_cons_empty {α} (ev : List α → ℝ) (hev : ev [] = 0) (x y : ℝ) :
    ∀ ps : List (List (List α)),
      evalL (evalL ev y) x (ps.map (fun p => [] :: p)) = y * evalL (evalL ev y) x ps
  | [] => by simp [evalL]
  | p :: ps => by
      have ih := evalL_map_cons_empty ev hev x y ps
      simp only [List.map_cons, evalL, hev, zero_add] at ih ⊢; rw [ih]; ring

private theorem evalS6_addSh1 (u0 u1 u2 u3 u4 u5 : ℝ) :
    ∀ a b : S6, evalS6 u0 u1 u2 u3 u4 u5 (addSh1 a b) = evalS6 u0 u1 u2 u3 u4 u5 a + u1 * evalS6 u0
      u1 u2 u3 u4 u5 b
  | [], ys => by
      simp only [addSh1, evalS6, evalL, zero_add]
      exact evalL_map_cons_empty (evalS4 u2 u3 u4 u5) rfl u0 u1 ys
  | _ :: _, [] => by simp [addSh1, evalS6, evalL]
  | _ :: xs, _ :: ys => by
      simp only [addSh1, evalS6, evalL, evalS5_add]
      have ih := evalS6_addSh1 u0 u1 u2 u3 u4 u5 xs ys
      unfold evalS6 at ih; simp only [evalS5, evalL, evalS4] at ih ⊢; rw [ih]; ring

private theorem evalS5_addSh2Aux (u1 u2 u3 u4 u5 : ℝ) :
    ∀ a b : S5, evalS5 u1 u2 u3 u4 u5 (addSh2Aux a b) = evalS5 u1 u2 u3 u4 u5 a + u2 * evalS5 u1 u2
      u3 u4 u5 b
  | [], ys => by
      simp only [addSh2Aux, evalS5, evalL, zero_add]
      exact evalL_map_cons_empty (evalS3 u3 u4 u5) rfl u1 u2 ys
  | _ :: _, [] => by simp [addSh2Aux, evalS5, evalL]
  | _ :: xs, _ :: ys => by
      simp only [addSh2Aux, evalS5, evalL, evalS4_add]
      have ih := evalS5_addSh2Aux u1 u2 u3 u4 u5 xs ys
      unfold evalS5 at ih; simp only [evalS4, evalL, evalS3] at ih ⊢; rw [ih]; ring

private theorem evalS6_addSh2 (u0 u1 u2 u3 u4 u5 : ℝ) :
    ∀ a b : S6, evalS6 u0 u1 u2 u3 u4 u5 (addSh2 a b) = evalS6 u0 u1 u2 u3 u4 u5 a + u2 * evalS6 u0
      u1 u2 u3 u4 u5 b
  | [], ys => by
      induction ys with
      | nil => simp [addSh2, evalS6, evalL]
      | cons p ps ih =>
          simp only [addSh2, List.map, evalS6, evalL, zero_add] at ih ⊢
          have h1 : evalS5 u1 u2 u3 u4 u5 (p.map (fun p4 => [] :: p4)) = u2 * evalS5 u1 u2 u3 u4 u5
            p :=
            evalL_map_cons_empty (evalS3 u3 u4 u5) rfl u1 u2 p
          rw [h1, ih]; ring
  | _ :: _, [] => by simp [addSh2, evalS6, evalL]
  | _ :: xs, _ :: ys => by
      simp only [addSh2, evalS6, evalL, evalS5_addSh2Aux]
      have ih := evalS6_addSh2 u0 u1 u2 u3 u4 u5 xs ys; unfold evalS6 at ih; rw [ih]; ring

theorem evalS6_mulLinZS0 (a b : SN) (p : ZP6) (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalS6 x1 x2 x3 x4 x5 x6 (mulLinZS0 a b p) = (snVal a + snVal b * x1) * evalZ6 x1 x2 x3 x4 x5 x6
      p := by
  unfold mulLinZS0; rw [evalS6_add]
  have ha := evalS6_scZS a x1 x2 x3 x4 x5 x6 p; have hb := evalS6_scZS b x1 x2 x3 x4 x5 x6 p
  unfold evalS6 evalS5 at ha hb ⊢; simp only [evalL] at ha hb ⊢; rw [ha, hb]; ring

theorem evalS6_mulLinZS1 (a b : SN) (p : ZP6) (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalS6 x1 x2 x3 x4 x5 x6 (mulLinZS1 a b p) = (snVal a + snVal b * x2) * evalZ6 x1 x2 x3 x4 x5 x6
      p := by
  unfold mulLinZS1; rw [evalS6_addSh1, evalS6_scZS, evalS6_scZS]; ring

theorem evalS6_mulLinZS2 (a b : SN) (p : ZP6) (x1 x2 x3 x4 x5 x6 : ℝ) :
    evalS6 x1 x2 x3 x4 x5 x6 (mulLinZS2 a b p) = (snVal a + snVal b * x3) * evalZ6 x1 x2 x3 x4 x5 x6
      p := by
  unfold mulLinZS2; rw [evalS6_addSh2, evalS6_scZS, evalS6_scZS]; ring

/-! ## 3. Total-Degree Invariants -/

/-- Check the total degree bound for a 1-variable polynomial with scaled coefficients. -/
def hasDegS1 (d : Nat) (p : S1) : Bool := hasDegL (fun _ _ => true) d p
/-- Check the total degree bound for a 2-variable polynomial with scaled coefficients. -/
def hasDegS2 (d : Nat) (p : S2) : Bool := hasDegL hasDegS1 d p
/-- Check the total degree bound for a 3-variable polynomial with scaled coefficients. -/
def hasDegS3 (d : Nat) (p : S3) : Bool := hasDegL hasDegS2 d p
/-- Check the total degree bound for a 4-variable polynomial with scaled coefficients. -/
def hasDegS4 (d : Nat) (p : S4) : Bool := hasDegL hasDegS3 d p
/-- Check the total degree bound for a 5-variable polynomial with scaled coefficients. -/
def hasDegS5 (d : Nat) (p : S5) : Bool := hasDegL hasDegS4 d p
/-- Check the total degree bound for a 6-variable polynomial with scaled coefficients. -/
def hasDegS6 (d : Nat) (p : S6) : Bool := hasDegL hasDegS5 d p

private theorem hasDegL_nil {α} (hd : Nat → α → Bool) (d : Nat) : hasDegL hd d [] = true := by
  cases d <;> rfl

private theorem hasDegL_mono {α} {hd : Nat → α → Bool}
    (hmono : ∀ d₁ d₂ a, d₁ ≤ d₂ → hd d₁ a = true → hd d₂ a = true) :
    ∀ d₁ d₂ (xs : List α), d₁ ≤ d₂ → hasDegL hd d₁ xs = true → hasDegL hd d₂ xs = true
  | _, d₂, [], _, _ => hasDegL_nil hd d₂
  | 0, 0, _ :: _, _, h => h
  | 0, d₂ + 1, x :: xs, _, h => by
      simp only [hasDegL, Bool.and_eq_true] at h ⊢
      cases xs with
      | nil => exact ⟨hmono 0 (d₂ + 1) x (Nat.zero_le _) h.1, hasDegL_nil hd d₂⟩
      | cons _ _ => simp at h
  | d₁ + 1, d₂ + 1, x :: xs, hle, h => by
      simp only [hasDegL, Bool.and_eq_true] at h ⊢
      exact ⟨hmono (d₁ + 1) (d₂ + 1) x hle h.1, hasDegL_mono hmono d₁ d₂ xs (Nat.le_of_succ_le_succ
        hle) h.2⟩
  | _ + 1, 0, _ :: _, hle, _ => by omega

private theorem hasDegS1_mono (d₁ d₂ : Nat) (p : S1) (hle : d₁ ≤ d₂) (h : hasDegS1 d₁ p = true) :
  hasDegS1 d₂ p = true :=
  hasDegL_mono (hd := fun _ _ => true) (fun _ _ _ _ h => h) d₁ d₂ p hle h
private theorem hasDegS2_mono (d₁ d₂ : Nat) (p : S2) (hle : d₁ ≤ d₂) (h : hasDegS2 d₁ p = true) :
  hasDegS2 d₂ p = true :=
  hasDegL_mono hasDegS1_mono d₁ d₂ p hle h
private theorem hasDegS3_mono (d₁ d₂ : Nat) (p : S3) (hle : d₁ ≤ d₂) (h : hasDegS3 d₁ p = true) :
  hasDegS3 d₂ p = true :=
  hasDegL_mono hasDegS2_mono d₁ d₂ p hle h
private theorem hasDegS4_mono (d₁ d₂ : Nat) (p : S4) (hle : d₁ ≤ d₂) (h : hasDegS4 d₁ p = true) :
  hasDegS4 d₂ p = true :=
  hasDegL_mono hasDegS3_mono d₁ d₂ p hle h
private theorem hasDegS5_mono (d₁ d₂ : Nat) (p : S5) (hle : d₁ ≤ d₂) (h : hasDegS5 d₁ p = true) :
  hasDegS5 d₂ p = true :=
  hasDegL_mono hasDegS4_mono d₁ d₂ p hle h
theorem hasDegS6_mono (d₁ d₂ : Nat) (p : S6) (hle : d₁ ≤ d₂) (h : hasDegS6 d₁ p = true) : hasDegS6
  d₂ p = true :=
  hasDegL_mono hasDegS5_mono d₁ d₂ p hle h

private theorem hasDegL_map {α β} {hdA : Nat → α → Bool} {hdB : Nat → β → Bool} {f : α → β}
    (hf : ∀ d a, hdA d a = true → hdB d (f a) = true) :
    ∀ d (xs : List α), hasDegL hdA d xs = true → hasDegL hdB d (xs.map f) = true
  | d, [], _ => hasDegL_nil hdB d
  | 0, x :: xs, h => by
      simp only [hasDegL, List.map, Bool.and_eq_true] at h ⊢
      cases xs with | nil => exact ⟨hf 0 x h.1, rfl⟩ | cons _ _ => simp at h
  | d + 1, x :: xs, h => by
      simp only [hasDegL, List.map, Bool.and_eq_true] at h ⊢
      exact ⟨hf (d + 1) x h.1, hasDegL_map hf d xs h.2⟩

private theorem hasDegL_map_inc {α β} {hdA : Nat → α → Bool} {hdB : Nat → β → Bool} {f : α → β}
    (hf : ∀ d a, hdA d a = true → hdB (d + 1) (f a) = true) :
    ∀ d (xs : List α), hasDegL hdA d xs = true → hasDegL hdB (d + 1) (xs.map f) = true
  | _, [], _ => rfl
  | 0, x :: xs, h => by
      simp only [hasDegL, List.map, Bool.and_eq_true] at h ⊢
      cases xs with | nil => exact ⟨hf 0 x h.1, rfl⟩ | cons _ _ => simp at h
  | d + 1, x :: xs, h => by
      simp only [hasDegL, List.map, Bool.and_eq_true] at h ⊢
      exact ⟨hf (d + 1) x h.1, hasDegL_map_inc hf d xs h.2⟩

private theorem hasDegL_zip {α} {hd : Nat → α → Bool} {op : α → α → α} {fR : List α → List α}
    (hop : ∀ d a b, hd d a = true → hd d b = true → hd d (op a b) = true)
    (hfR : ∀ d ys, hasDegL hd d ys = true → hasDegL hd d (fR ys) = true)
    (zip : List α → List α → List α)
    (hzip_nilL : ∀ ys, zip [] ys = fR ys) (hzip_nilR : ∀ xs, zip xs [] = xs)
    (hzip_cons : ∀ x xs y ys, zip (x :: xs) (y :: ys) = op x y :: zip xs ys) :
    ∀ d xs ys, hasDegL hd d xs = true → hasDegL hd d ys = true → hasDegL hd d (zip xs ys) = true
  | d, [], ys, _, hy => by rw [hzip_nilL]; exact hfR d ys hy
  | _, _ :: _, [], hx, _ => by rwa [hzip_nilR]
  | 0, x :: xs, y :: ys, hx, hy => by
      rw [hzip_cons]; simp only [hasDegL, Bool.and_eq_true] at hx hy ⊢
      cases xs with
      | nil =>
        cases ys with
        | nil => rw [hzip_nilR]; exact ⟨hop 0 x y hx.1 hy.1, rfl⟩
        | cons _ _ => simp at hy
      | cons _ _ => simp at hx
  | d + 1, x :: xs, y :: ys, hx, hy => by
      rw [hzip_cons]; simp only [hasDegL, Bool.and_eq_true] at hx hy ⊢
      exact ⟨hop (d + 1) x y hx.1 hy.1, hasDegL_zip hop hfR zip hzip_nilL hzip_nilR hzip_cons d xs
        ys hx.2 hy.2⟩

private theorem hasDegS1_add (d : Nat) (a b : S1) : hasDegS1 d a = true → hasDegS1 d b = true →
  hasDegS1 d (addS1 a b) = true :=
  hasDegL_zip (fun _ _ _ _ _ => rfl) (fun _ _ h => h) addS1 (fun _ => rfl) (fun xs => by cases xs
    <;> rfl) (fun _ _ _ _ => rfl) d a b
private theorem hasDegS2_add (d : Nat) (a b : S2) : hasDegS2 d a = true → hasDegS2 d b = true →
  hasDegS2 d (addS2 a b) = true :=
  hasDegL_zip hasDegS1_add (fun _ _ h => h) addS2 (fun _ => rfl) (fun xs => by cases xs <;> rfl)
    (fun _ _ _ _ => rfl) d a b
private theorem hasDegS3_add (d : Nat) (a b : S3) : hasDegS3 d a = true → hasDegS3 d b = true →
  hasDegS3 d (addS3 a b) = true :=
  hasDegL_zip hasDegS2_add (fun _ _ h => h) addS3 (fun _ => rfl) (fun xs => by cases xs <;> rfl)
    (fun _ _ _ _ => rfl) d a b
private theorem hasDegS4_add (d : Nat) (a b : S4) : hasDegS4 d a = true → hasDegS4 d b = true →
  hasDegS4 d (addS4 a b) = true :=
  hasDegL_zip hasDegS3_add (fun _ _ h => h) addS4 (fun _ => rfl) (fun xs => by cases xs <;> rfl)
    (fun _ _ _ _ => rfl) d a b
private theorem hasDegS5_add (d : Nat) (a b : S5) : hasDegS5 d a = true → hasDegS5 d b = true →
  hasDegS5 d (addS5 a b) = true :=
  hasDegL_zip hasDegS4_add (fun _ _ h => h) addS5 (fun _ => rfl) (fun xs => by cases xs <;> rfl)
    (fun _ _ _ _ => rfl) d a b
theorem hasDegS6_add (d : Nat) (a b : S6) : hasDegS6 d a = true → hasDegS6 d b = true → hasDegS6 d
  (addS6 a b) = true :=
  hasDegL_zip hasDegS5_add (fun _ _ h => h) addS6 (fun _ => rfl) (fun xs => by cases xs <;> rfl)
    (fun _ _ _ _ => rfl) d a b

private theorem scZS1_eq_map (s : SN) : ∀ p : ZP1, scZS1 s p = p.map (fun k => snMulInt k s)
  | [] => rfl | _ :: ks => congrArg _ (scZS1_eq_map s ks)
private theorem scZS2_eq_map (s : SN) : ∀ p : ZP2, scZS2 s p = p.map (scZS1 s)
  | [] => rfl | _ :: ks => congrArg _ (scZS2_eq_map s ks)
private theorem scZS3_eq_map (s : SN) : ∀ p : ZP3, scZS3 s p = p.map (scZS2 s)
  | [] => rfl | _ :: ks => congrArg _ (scZS3_eq_map s ks)
private theorem scZS4_eq_map (s : SN) : ∀ p : ZP4, scZS4 s p = p.map (scZS3 s)
  | [] => rfl | _ :: ks => congrArg _ (scZS4_eq_map s ks)
private theorem scZS5_eq_map (s : SN) : ∀ p : ZP5, scZS5 s p = p.map (scZS4 s)
  | [] => rfl | _ :: ks => congrArg _ (scZS5_eq_map s ks)
private theorem scZS6_eq_map (s : SN) : ∀ p : ZP6, scZS6 s p = p.map (scZS5 s)
  | [] => rfl | _ :: ks => congrArg _ (scZS6_eq_map s ks)

private theorem hasDegS1_scZS (s : SN) (d : Nat) (p : ZP1) (h : hasDegZ1 d p = true) : hasDegS1 d
  (scZS1 s p) = true := by
  rw [scZS1_eq_map]; exact hasDegL_map (fun _ _ _ => rfl) d p h
private theorem hasDegS2_scZS (s : SN) (d : Nat) (p : ZP2) (h : hasDegZ2 d p = true) : hasDegS2 d
  (scZS2 s p) = true := by
  rw [scZS2_eq_map]; exact hasDegL_map (hasDegS1_scZS s) d p h
private theorem hasDegS3_scZS (s : SN) (d : Nat) (p : ZP3) (h : hasDegZ3 d p = true) : hasDegS3 d
  (scZS3 s p) = true := by
  rw [scZS3_eq_map]; exact hasDegL_map (hasDegS2_scZS s) d p h
private theorem hasDegS4_scZS (s : SN) (d : Nat) (p : ZP4) (h : hasDegZ4 d p = true) : hasDegS4 d
  (scZS4 s p) = true := by
  rw [scZS4_eq_map]; exact hasDegL_map (hasDegS3_scZS s) d p h
private theorem hasDegS5_scZS (s : SN) (d : Nat) (p : ZP5) (h : hasDegZ5 d p = true) : hasDegS5 d
  (scZS5 s p) = true := by
  rw [scZS5_eq_map]; exact hasDegL_map (hasDegS4_scZS s) d p h
theorem hasDegS6_scZS (s : SN) (d : Nat) (p : ZP6) (h : hasDegZ6 d p = true) : hasDegS6 d (scZS6 s
  p) = true := by
  rw [scZS6_eq_map]; exact hasDegL_map (hasDegS5_scZS s) d p h

theorem hasDegS6_mulLinZS0 (a b : SN) (d : Nat) (p : ZP6) (h : hasDegZ6 d p = true) :
    hasDegS6 (d + 1) (mulLinZS0 a b p) = true := by
  unfold mulLinZS0
  refine hasDegS6_add (d + 1) _ _ (hasDegS6_mono d (d + 1) _ (Nat.le_succ d) (hasDegS6_scZS a d p
    h)) ?_
  simp only [hasDegS6, hasDegL, Bool.and_eq_true]; exact ⟨rfl, hasDegS6_scZS b d p h⟩

private theorem hasDegS6_addSh1 : ∀ d (a b : S6), hasDegS6 (d + 1) a = true → hasDegS6 d b = true →
  hasDegS6 (d + 1) (addSh1 a b) = true
  | d, [], ys, _, hy =>
      hasDegL_map_inc (fun _ _ hp5 => by
        simp only [hasDegS5, hasDegL, Bool.and_eq_true]
        exact ⟨rfl, hp5⟩) d ys hy
  | _, _ :: _, [], hx, _ => hx
  | 0, x :: xs, y :: ys, hx, hy => by
      simp only [addSh1, hasDegS6, hasDegL, Bool.and_eq_true] at hx hy ⊢
      cases ys with
      | nil =>
        have hxs : addSh1 xs [] = xs := by cases xs <;> rfl
        rw [hxs]
        exact ⟨hasDegS5_add 1 x ([] :: y) hx.1 (by
          simp only [hasDegS5, hasDegL, Bool.and_eq_true]
          exact ⟨rfl, hy.1⟩), hx.2⟩
      | cons _ _ => simp at hy
  | d + 1, x :: xs, y :: ys, hx, hy => by
      simp only [addSh1, hasDegS6, hasDegL, Bool.and_eq_true] at hx hy ⊢
      exact ⟨hasDegS5_add (d + 2) x ([] :: y) hx.1 (by
        simp only [hasDegS5, hasDegL, Bool.and_eq_true]
        exact ⟨rfl, hy.1⟩),
             hasDegS6_addSh1 d xs ys hx.2 hy.2⟩

private theorem hasDegS5_addSh2Aux : ∀ d (a b : S5), hasDegS5 (d + 1) a = true → hasDegS5 d b = true
  → hasDegS5 (d + 1) (addSh2Aux a b) = true
  | d, [], ys, _, hy =>
      hasDegL_map_inc (fun _ _ hp4 => by
        simp only [hasDegS4, hasDegL, Bool.and_eq_true]
        exact ⟨rfl, hp4⟩) d ys hy
  | _, _ :: _, [], hx, _ => hx
  | 0, x :: xs, y :: ys, hx, hy => by
      simp only [addSh2Aux, hasDegS5, hasDegL, Bool.and_eq_true] at hx hy ⊢
      cases ys with
      | nil =>
        have hxs : addSh2Aux xs [] = xs := by cases xs <;> rfl
        rw [hxs]
        exact ⟨hasDegS4_add 1 x ([] :: y) hx.1 (by
          simp only [hasDegS4, hasDegL, Bool.and_eq_true]
          exact ⟨rfl, hy.1⟩), hx.2⟩
      | cons _ _ => simp at hy
  | d + 1, x :: xs, y :: ys, hx, hy => by
      simp only [addSh2Aux, hasDegS5, hasDegL, Bool.and_eq_true] at hx hy ⊢
      exact ⟨hasDegS4_add (d + 2) x ([] :: y) hx.1 (by
        simp only [hasDegS4, hasDegL, Bool.and_eq_true]
        exact ⟨rfl, hy.1⟩),
             hasDegS5_addSh2Aux d xs ys hx.2 hy.2⟩

private theorem hasDegS6_addSh2 : ∀ d (a b : S6), hasDegS6 (d + 1) a = true → hasDegS6 d b = true →
  hasDegS6 (d + 1) (addSh2 a b) = true
  | d, [], ys, _, hy =>
      hasDegL_map_inc (fun k p5 hp5 =>
        hasDegL_map_inc (fun _ _ hp4 => by
          simp only [hasDegS4, hasDegL, Bool.and_eq_true]
          exact ⟨rfl, hp4⟩) k p5 hp5) d ys hy
  | _, _ :: _, [], hx, _ => hx
  | 0, x :: xs, y :: ys, hx, hy => by
      simp only [addSh2, hasDegS6, hasDegL, Bool.and_eq_true] at hx hy ⊢
      cases ys with
      | nil =>
        have hxs : addSh2 xs [] = xs := by cases xs <;> rfl
        rw [hxs]
        exact ⟨hasDegS5_addSh2Aux 0 x y hx.1 hy.1, hx.2⟩
      | cons _ _ => simp at hy
  | d + 1, x :: xs, y :: ys, hx, hy => by
      simp only [addSh2, hasDegS6, hasDegL, Bool.and_eq_true] at hx hy ⊢
      exact ⟨hasDegS5_addSh2Aux (d + 1) x y hx.1 hy.1, hasDegS6_addSh2 d xs ys hx.2 hy.2⟩

theorem hasDegS6_mulLinZS1 (a b : SN) (d : Nat) (p : ZP6) (h : hasDegZ6 d p = true) :
    hasDegS6 (d + 1) (mulLinZS1 a b p) = true :=
  hasDegS6_addSh1 d _ _ (hasDegS6_mono d (d + 1) _ (Nat.le_succ d) (hasDegS6_scZS a d p h))
    (hasDegS6_scZS b d p h)

theorem hasDegS6_mulLinZS2 (a b : SN) (d : Nat) (p : ZP6) (h : hasDegZ6 d p = true) :
    hasDegS6 (d + 1) (mulLinZS2 a b p) = true :=
  hasDegS6_addSh2 d _ _ (hasDegS6_mono d (d + 1) _ (Nat.le_succ d) (hasDegS6_scZS a d p h))
    (hasDegS6_scZS b d p h)

private theorem mapSc1_eq_map (c : Nat) : ∀ p : S1, mapSc1 c p = p.map (snMulC c)
  | [] => rfl | _ :: ps => congrArg _ (mapSc1_eq_map c ps)
private theorem mapSc2_eq_map (c : Nat) : ∀ p : S2, mapSc2 c p = p.map (mapSc1 c)
  | [] => rfl | _ :: ps => congrArg _ (mapSc2_eq_map c ps)
private theorem mapSc3_eq_map (c : Nat) : ∀ p : S3, mapSc3 c p = p.map (mapSc2 c)
  | [] => rfl | _ :: ps => congrArg _ (mapSc3_eq_map c ps)
private theorem mapSc4_eq_map (c : Nat) : ∀ p : S4, mapSc4 c p = p.map (mapSc3 c)
  | [] => rfl | _ :: ps => congrArg _ (mapSc4_eq_map c ps)
private theorem mapSc5_eq_map (c : Nat) : ∀ p : S5, mapSc5 c p = p.map (mapSc4 c)
  | [] => rfl | _ :: ps => congrArg _ (mapSc5_eq_map c ps)

private theorem hasDegS1_mapSc (c d : Nat) (p : S1) (h : hasDegS1 d p = true) : hasDegS1 d (mapSc1 c
  p) = true := by
  rw [mapSc1_eq_map]; exact hasDegL_map (fun _ _ _ => rfl) d p h
private theorem hasDegS2_mapSc (c d : Nat) (p : S2) (h : hasDegS2 d p = true) : hasDegS2 d (mapSc2 c
  p) = true := by
  rw [mapSc2_eq_map]; exact hasDegL_map (hasDegS1_mapSc c) d p h
private theorem hasDegS3_mapSc (c d : Nat) (p : S3) (h : hasDegS3 d p = true) : hasDegS3 d (mapSc3 c
  p) = true := by
  rw [mapSc3_eq_map]; exact hasDegL_map (hasDegS2_mapSc c) d p h
private theorem hasDegS4_mapSc (c d : Nat) (p : S4) (h : hasDegS4 d p = true) : hasDegS4 d (mapSc4 c
  p) = true := by
  rw [mapSc4_eq_map]; exact hasDegL_map (hasDegS3_mapSc c) d p h
private theorem hasDegS5_mapSc (c d : Nat) (p : S5) (h : hasDegS5 d p = true) : hasDegS5 d (mapSc5 c
  p) = true := by
  rw [mapSc5_eq_map]; exact hasDegL_map (hasDegS4_mapSc c) d p h

private theorem hasDegS1_addSc (c d : Nat) (a b : S1) : hasDegS1 d a = true → hasDegS1 d b = true →
  hasDegS1 d (addSc1 c a b) = true :=
  hasDegL_zip (fun _ _ _ _ _ => rfl) (hasDegS1_mapSc c) (addSc1 c) (fun _ => rfl) (fun xs => by
    cases xs <;> rfl) (fun _ _ _ _ => rfl) d a b
private theorem hasDegS2_addSc (c d : Nat) (a b : S2) : hasDegS2 d a = true → hasDegS2 d b = true →
  hasDegS2 d (addSc2 c a b) = true :=
  hasDegL_zip (hasDegS1_addSc c) (hasDegS2_mapSc c) (addSc2 c) (fun _ => rfl) (fun xs => by cases xs
    <;> rfl) (fun _ _ _ _ => rfl) d a b
private theorem hasDegS3_addSc (c d : Nat) (a b : S3) : hasDegS3 d a = true → hasDegS3 d b = true →
  hasDegS3 d (addSc3 c a b) = true :=
  hasDegL_zip (hasDegS2_addSc c) (hasDegS3_mapSc c) (addSc3 c) (fun _ => rfl) (fun xs => by cases xs
    <;> rfl) (fun _ _ _ _ => rfl) d a b
private theorem hasDegS4_addSc (c d : Nat) (a b : S4) : hasDegS4 d a = true → hasDegS4 d b = true →
  hasDegS4 d (addSc4 c a b) = true :=
  hasDegL_zip (hasDegS3_addSc c) (hasDegS4_mapSc c) (addSc4 c) (fun _ => rfl) (fun xs => by cases xs
    <;> rfl) (fun _ _ _ _ => rfl) d a b
private theorem hasDegS5_addSc (c d : Nat) (a b : S5) : hasDegS5 d a = true → hasDegS5 d b = true →
  hasDegS5 d (addSc5 c a b) = true :=
  hasDegL_zip (hasDegS4_addSc c) (hasDegS5_mapSc c) (addSc5 c) (fun _ => rfl) (fun xs => by cases xs
    <;> rfl) (fun _ _ _ _ => rfl) d a b

private theorem hasDegS3_mulLinS3Step (a b : Nat) :
    ∀ d (prev : S2) (rs : S3), hasDegS2 d prev = true → (rs = [] ∨ ∃ d', d = d' + 1 ∧ hasDegS3 d' rs
      = true) →
      hasDegS3 d (mulLinS3Step a b prev rs) = true
  | d, prev, [], hp, _ => by
      cases d with
      | zero => simp [mulLinS3Step, hasDegS3, hasDegL, hasDegS2_mapSc b 0 prev hp]
      | succ d' => simp [mulLinS3Step, hasDegS3, hasDegL, hasDegS2_mapSc b (d' + 1) prev hp,
        hasDegL_nil]
  | d, prev, r :: rs, hp, hrs => by
      rcases hrs with h | ⟨d', hd, hr⟩
      · cases h
      · subst hd
        simp only [mulLinS3Step, hasDegS3, hasDegL, Bool.and_eq_true]
        have hr_head : hasDegS2 d' r = true := by
          cases d' <;> simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hr
          all_goals exact hr.1
        refine ⟨hasDegS2_addSc b (d' + 1) _ _ (hasDegS2_mono d' (d' + 1) _ (Nat.le_succ _)
          (hasDegS2_mapSc a d' r hr_head)) (hasDegS2_mono (d' + 1) (d' + 1) _ (le_refl _) hp), ?_⟩
        refine hasDegS3_mulLinS3Step a b d' r rs hr_head ?_
        cases d' with
        | zero =>
            simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hr
            cases rs with | nil => exact Or.inl rfl | cons _ _ => simp at hr
        | succ d'' =>
            simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hr
            exact Or.inr ⟨d'', rfl, hr.2⟩

private theorem hasDegS3_mulLinS3Aux (a b : Nat) (d : Nat) (p : S3) (hp : hasDegS3 d p = true) :
    hasDegS3 (d + 1) (mulLinS3Aux a b p) = true := by
  cases p with
  | nil => rfl
  | cons r rs =>
      simp only [mulLinS3Aux, hasDegS3, hasDegL, Bool.and_eq_true]
      have hr : hasDegS2 d r = true := by
        cases d <;> simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hp
        all_goals exact hp.1
      refine ⟨hasDegS2_mono d (d + 1) _ (Nat.le_succ _) (hasDegS2_mapSc a d r hr), ?_⟩
      refine hasDegS3_mulLinS3Step a b d r rs hr ?_
      cases d with
      | zero =>
          simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hp
          cases rs with | nil => exact Or.inl rfl | cons _ _ => simp at hp
      | succ d' =>
          simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hp
          exact Or.inr ⟨d', rfl, hp.2⟩

private theorem mulLinS3_4_eq_map (a b : Nat) : ∀ p : S4, mulLinS3At4 a b p =
    p.map (mulLinS3Aux a b)
  | [] => rfl | _ :: ps => congrArg _ (mulLinS3_4_eq_map a b ps)
private theorem mulLinS3_5_eq_map (a b : Nat) : ∀ p : S5, mulLinS3At5 a b p =
    p.map (mulLinS3At4 a b)
  | [] => rfl | _ :: ps => congrArg _ (mulLinS3_5_eq_map a b ps)
private theorem mulLinS3_eq_map (a b : Nat) : ∀ p : S6, mulLinS3 a b p = p.map (mulLinS3At5 a b)
  | [] => rfl | _ :: ps => congrArg _ (mulLinS3_eq_map a b ps)

theorem hasDegS6_mulLinS3 (a b d : Nat) (p : S6) (hp : hasDegS6 d p = true) :
    hasDegS6 (d + 1) (mulLinS3 a b p) = true := by
  rw [mulLinS3_eq_map]
  refine hasDegL_map_inc (fun d5 p5 hp5 => ?_) d p hp
  rw [mulLinS3_5_eq_map]
  refine hasDegL_map_inc (fun d4 p4 hp4 => ?_) d5 p5 hp5
  rw [mulLinS3_4_eq_map]
  exact hasDegL_map_inc (hasDegS3_mulLinS3Aux a b) d4 p4 hp4

private theorem hasDegL_shStep {α} {hd : Nat → α → Bool} {addSc : α → α → α}
    (hmono : ∀ d₁ d₂ a, d₁ ≤ d₂ → hd d₁ a = true → hd d₂ a = true)
    (haddSc : ∀ d a b, hd d a = true → hd d b = true → hd d (addSc a b) = true)
    (shStep : α → List α → List α)
    (hstep_nil : ∀ p, shStep p [] = [p])
    (hstep_cons : ∀ p r rs, shStep p (r :: rs) = addSc p r :: shStep r rs) :
    ∀ d (prev : α) (rs : List α), hd (d + 1) prev = true → hasDegL hd d rs = true →
      hasDegL hd (d + 1) (shStep prev rs) = true
  | d, prev, [], hp, _ => by rw [hstep_nil]; simp [hasDegL, hp, hasDegL_nil]
  | 0, prev, r :: rs, hp, hr => by
      rw [hstep_cons]; simp only [hasDegL, Bool.and_eq_true] at hr ⊢
      cases rs with
      | nil =>
          rw [hstep_nil]; simp only [hasDegL, Bool.and_eq_true]
          exact ⟨haddSc 1 prev r hp (hmono 0 1 r (Nat.zero_le 1) hr.1), ⟨hr.1, rfl⟩⟩
      | cons _ _ => simp at hr
  | d + 1, prev, r :: rs, hp, hr => by
      rw [hstep_cons]; simp only [hasDegL, Bool.and_eq_true] at hr ⊢
      exact ⟨haddSc (d + 2) prev r hp (hmono (d + 1) (d + 2) r (Nat.le_succ _) hr.1),
             hasDegL_shStep hmono haddSc shStep hstep_nil hstep_cons d r rs hr.1 hr.2⟩

private theorem hasDegL_shT {α} {hd : Nat → α → Bool} {addSc : α → α → α}
    (hmono : ∀ d₁ d₂ a, d₁ ≤ d₂ → hd d₁ a = true → hd d₂ a = true)
    (haddSc : ∀ d a b, hd d a = true → hd d b = true → hd d (addSc a b) = true)
    (shStep : α → List α → List α) (shT : List α → List α)
    (hstep_nil : ∀ p, shStep p [] = [p])
    (hstep_cons : ∀ p r rs, shStep p (r :: rs) = addSc p r :: shStep r rs)
    (hsh_nil : shT [] = []) (hsh_one : ∀ a, shT [a] = [a])
    (hsh_two : ∀ a b, shT [a, b] = [addSc a b, b])
    (hsh_cons : ∀ a b c qs, shT (a :: b :: c :: qs) = shStep a (shT (b :: c :: qs))) :
    ∀ d (xs : List α), hasDegL hd d xs = true → hasDegL hd d (shT xs) = true
  | d, [], _ => by rw [hsh_nil]; exact hasDegL_nil hd d
  | d, [a], h => by rw [hsh_one]; exact h
  | 0, _ :: _ :: _, h => by simp [hasDegL] at h
  | d + 1, [a, b], h => by
      rw [hsh_two]; simp only [hasDegL, Bool.and_eq_true] at h ⊢
      have hb : hd d b = true := by cases d <;> (simp only [hasDegL, Bool.and_eq_true] at h; exact
        h.2.1)
      exact ⟨haddSc (d + 1) a b h.1 (hmono d (d + 1) b (Nat.le_succ _) hb), h.2⟩
  | d + 1, a :: b :: c :: qs, h => by
      rw [hsh_cons]; simp only [hasDegL, Bool.and_eq_true] at h
      exact hasDegL_shStep hmono haddSc shStep hstep_nil hstep_cons d a _ h.1
        (hasDegL_shT hmono haddSc shStep shT hstep_nil hstep_cons hsh_nil hsh_one hsh_two hsh_cons d
          (b :: c :: qs) h.2)

private theorem hasDegS1_sh1T (c d : Nat) (p : S1) (h : hasDegS1 d p = true) : hasDegS1 d (sh1T c p)
  = true :=
  hasDegL_shT (hd := fun _ _ => true) (fun _ _ _ _ h => h) (fun _ _ _ _ _ => rfl) (sh1Step c) (sh1T
    c)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) d p h
private theorem hasDegS2_sh2T (c d : Nat) (p : S2) (h : hasDegS2 d p = true) : hasDegS2 d (sh2T c p)
  = true :=
  hasDegL_shT hasDegS1_mono (hasDegS1_addSc c) (sh2Step c) (sh2T c)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) d p h
private theorem hasDegS3_sh3T (c d : Nat) (p : S3) (h : hasDegS3 d p = true) : hasDegS3 d (sh3T c p)
  = true :=
  hasDegL_shT hasDegS2_mono (hasDegS2_addSc c) (sh3Step c) (sh3T c)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) d p h
private theorem hasDegS4_sh4T (c d : Nat) (p : S4) (h : hasDegS4 d p = true) : hasDegS4 d (sh4T c p)
  = true :=
  hasDegL_shT hasDegS3_mono (hasDegS3_addSc c) (sh4Step c) (sh4T c)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) d p h
private theorem hasDegS5_sh5T (c d : Nat) (p : S5) (h : hasDegS5 d p = true) : hasDegS5 d (sh5T c p)
  = true :=
  hasDegL_shT hasDegS4_mono (hasDegS4_addSc c) (sh5Step c) (sh5T c)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) d p h
private theorem hasDegS6_sh6T (c d : Nat) (p : S6) (h : hasDegS6 d p = true) : hasDegS6 d (sh6T c p)
  = true :=
  hasDegL_shT hasDegS5_mono (hasDegS5_addSc c) (sh6Step c) (sh6T c)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) d p h

private theorem hasDegS1_eval2T (c : Nat) : ∀ d (p : S2), hasDegS2 d p = true → hasDegS1 d (eval2T c
  p) = true
  | d, [], _ => hasDegL_nil _ d
  | d, [a], h => by
      cases d <;> simp only [eval2T, hasDegS2, hasDegL, Bool.and_eq_true] at h ⊢
      all_goals exact h.1
  | 0, _ :: _ :: _, h => by simp [hasDegS2, hasDegL] at h
  | d + 1, a :: b :: qs, h => by
      simp only [eval2T, hasDegS2, hasDegL, Bool.and_eq_true] at h ⊢
      exact hasDegS1_addSc c (d + 1) a _ h.1
        (hasDegS1_mono d (d + 1) _ (Nat.le_succ d) (hasDegS1_eval2T c d (b :: qs) h.2))

private theorem hasDegS2_sh2Axis (c w d : Nat) (p : S2) (h : hasDegS2 d p = true) : hasDegS2 d
  (sh2Axis c w p) = true := by
  unfold sh2Axis; split_ifs
  · cases p with
    | nil => exact hasDegL_nil _ d
    | cons a ps => cases d <;> simp [hasDegS2, hasDegL, hasDegS1_eval2T c _ (a :: ps) h,
      hasDegL_nil]
  · exact hasDegS2_sh2T c d p h

private theorem hasDegS1_axis5 (c5 w5 d : Nat) (p : S1) (h : hasDegS1 d p = true) :
    hasDegS1 d (sh1Axis c5 w5 p) = true := by
  unfold sh1Axis; split_ifs
  · cases p with
    | nil => exact hasDegL_nil _ d
    | cons _ _ => cases d <;> simp [hasDegS1, hasDegL, hasDegL_nil]
  · exact hasDegS1_sh1T c5 d p h

private theorem mapSh1_2_eq (c5 w5 : Nat) : ∀ p : S2, mapSh1_2 c5 w5 p = p.map (sh1Axis c5 w5)
  | [] => rfl | _ :: ps => congrArg _ (mapSh1_2_eq c5 w5 ps)
private theorem mapSh1_3_eq (c5 w5 : Nat) : ∀ p : S3, mapSh1At3 c5 w5 p = p.map (mapSh1_2 c5 w5)
  | [] => rfl | _ :: ps => congrArg _ (mapSh1_3_eq c5 w5 ps)
private theorem mapSh1_4_eq (c5 w5 : Nat) : ∀ p : S4, mapSh1At4 c5 w5 p = p.map (mapSh1At3 c5 w5)
  | [] => rfl | _ :: ps => congrArg _ (mapSh1_4_eq c5 w5 ps)
private theorem mapSh1_5_eq (c5 w5 : Nat) : ∀ p : S5, mapSh1At5 c5 w5 p = p.map (mapSh1At4 c5 w5)
  | [] => rfl | _ :: ps => congrArg _ (mapSh1_5_eq c5 w5 ps)
private theorem mapSh1_6_eq (c5 w5 : Nat) : ∀ p : S6, mapSh1At6 c5 w5 p = p.map (mapSh1At5 c5 w5)
  | [] => rfl | _ :: ps => congrArg _ (mapSh1_6_eq c5 w5 ps)

theorem hasDegS6_mapSh1_6 (c5 w5 d : Nat) (p : S6) (h : hasDegS6 d p = true) :
    hasDegS6 d (mapSh1At6 c5 w5 p) = true := by
  rw [mapSh1_6_eq]; refine hasDegL_map (fun d5 p5 h5 => ?_) d p h
  rw [mapSh1_5_eq]; refine hasDegL_map (fun d4 p4 h4 => ?_) d5 p5 h5
  rw [mapSh1_4_eq]; refine hasDegL_map (fun d3 p3 h3 => ?_) d4 p4 h4
  rw [mapSh1_3_eq]; refine hasDegL_map (fun d2 p2 h2 => ?_) d3 p3 h3
  rw [mapSh1_2_eq]; exact hasDegL_map (fun d1 p1 h1 => hasDegS1_axis5 c5 w5 d1 p1 h1) d2 p2 h2

private theorem hasDegS1_splitHT1 (w5 xp d : Nat) (p : S1) : hasDegS1 d (splitHT1 w5 p xp).1 = true
  := by
  cases p with
  | nil => exact hasDegL_nil _ d
  | cons _ _ => cases d <;> simp [splitHT1, hasDegS1, hasDegL, hasDegL_nil]

private theorem hasDegS2_splitHT2 (x4 w5 : Nat) : ∀ (p : S2) (xp d : Nat), hasDegS2 d p = true →
  hasDegS2 d (splitHT2 x4 w5 p xp).1 = true
  | [], _, d, _ => hasDegL_nil _ d
  | p :: ps, xp, d, h => by
      cases ps with
      | nil => cases d <;> simp [splitHT2, hasDegS2, hasDegL, hasDegS1_splitHT1, hasDegL_nil]
      | cons q qs =>
        cases d with
        | zero => simp [hasDegS2, hasDegL] at h
        | succ d' =>
          simp only [splitHT2, hasDegS2, hasDegL, Bool.and_eq_true] at h ⊢
          exact ⟨hasDegS1_splitHT1 w5 xp (d' + 1) p, hasDegS2_splitHT2 x4 w5 (q :: qs) _ d' h.2⟩

private theorem hasDegS3_splitHT3 (x3 x4 w5 : Nat) : ∀ (p : S3) (xp d : Nat), hasDegS3 d p = true →
  hasDegS3 d (splitHT3 x3 x4 w5 p xp).1 = true
  | [], _, d, _ => hasDegL_nil _ d
  | p :: ps, xp, d, h => by
      cases ps with
      | nil =>
        cases d with
        | zero => simp only [splitHT3, hasDegS3, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS2_splitHT2 x4 w5 p xp 0 h.1, rfl⟩
        | succ d' => simp only [splitHT3, hasDegS3, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS2_splitHT2 x4 w5 p xp (d' + 1) h.1, trivial⟩
      | cons q qs =>
        cases d with
        | zero => simp [hasDegS3, hasDegL] at h
        | succ d' =>
          simp only [splitHT3, hasDegS3, hasDegL, Bool.and_eq_true] at h ⊢
          exact ⟨hasDegS2_splitHT2 x4 w5 p xp (d' + 1) h.1, hasDegS3_splitHT3 x3 x4 w5 (q :: qs) _
            d' h.2⟩

private theorem hasDegS4_splitHT4 (x2 x3 x4 w5 : Nat) : ∀ (p : S4) (xp d : Nat), hasDegS4 d p = true
  → hasDegS4 d (splitHT4 x2 x3 x4 w5 p xp).1 = true
  | [], _, d, _ => hasDegL_nil _ d
  | p :: ps, xp, d, h => by
      cases ps with
      | nil =>
        cases d with
        | zero => simp only [splitHT4, hasDegS4, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS3_splitHT3 x3 x4 w5 p xp 0 h.1, rfl⟩
        | succ d' => simp only [splitHT4, hasDegS4, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS3_splitHT3 x3 x4 w5 p xp (d' + 1) h.1, trivial⟩
      | cons q qs =>
        cases d with
        | zero => simp [hasDegS4, hasDegL] at h
        | succ d' =>
          simp only [splitHT4, hasDegS4, hasDegL, Bool.and_eq_true] at h ⊢
          exact ⟨hasDegS3_splitHT3 x3 x4 w5 p xp (d' + 1) h.1, hasDegS4_splitHT4 x2 x3 x4 w5 (q ::
            qs) _ d' h.2⟩

private theorem hasDegS5_splitHT5 (x1 x2 x3 x4 w5 : Nat) : ∀ (p : S5) (xp d : Nat), hasDegS5 d p =
  true → hasDegS5 d (splitHT5 x1 x2 x3 x4 w5 p xp).1 = true
  | [], _, d, _ => hasDegL_nil _ d
  | p :: ps, xp, d, h => by
      cases ps with
      | nil =>
        cases d with
        | zero => simp only [splitHT5, hasDegS5, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS4_splitHT4 x2 x3 x4 w5 p xp 0 h.1, rfl⟩
        | succ d' => simp only [splitHT5, hasDegS5, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS4_splitHT4 x2 x3 x4 w5 p xp (d' + 1) h.1, trivial⟩
      | cons q qs =>
        cases d with
        | zero => simp [hasDegS5, hasDegL] at h
        | succ d' =>
          simp only [splitHT5, hasDegS5, hasDegL, Bool.and_eq_true] at h ⊢
          exact ⟨hasDegS4_splitHT4 x2 x3 x4 w5 p xp (d' + 1) h.1, hasDegS5_splitHT5 x1 x2 x3 x4 w5
            (q :: qs) _ d' h.2⟩

theorem hasDegS6_splitHT6 (x0 x1 x2 x3 x4 w5 : Nat) : ∀ (p : S6) (xp d : Nat), hasDegS6 d p = true →
  hasDegS6 d (splitHT6 x0 x1 x2 x3 x4 w5 p xp).1 = true
  | [], _, d, _ => hasDegL_nil _ d
  | p :: ps, xp, d, h => by
      cases ps with
      | nil =>
        cases d with
        | zero => simp only [splitHT6, hasDegS6, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS5_splitHT5 x1 x2 x3 x4 w5 p xp 0 h.1, rfl⟩
        | succ d' => simp only [splitHT6, hasDegS6, hasDegL, Bool.and_eq_true] at h ⊢; exact
          ⟨hasDegS5_splitHT5 x1 x2 x3 x4 w5 p xp (d' + 1) h.1, trivial⟩
      | cons q qs =>
        cases d with
        | zero => simp [hasDegS6, hasDegL] at h
        | succ d' =>
          simp only [splitHT6, hasDegS6, hasDegL, Bool.and_eq_true] at h ⊢
          exact ⟨hasDegS5_splitHT5 x1 x2 x3 x4 w5 p xp (d' + 1) h.1, hasDegS6_splitHT6 x0 x1 x2 x3
            x4 w5 (q :: qs) _ d' h.2⟩

/-! ## 4. Closed-Form Rounding Error Bounds (`mapSc`, `addSc`, `mulLinS3`, `shT`, `shift5Only`,
`splitHT6`) -/

private theorem degErr1_pos (X d : Nat) : 1 ≤ degErr1 X d := by cases d <;> simp [degErr1]

private theorem evalL_mapSc_err {α} {ev : α → ℝ} {hd : Nat → α → Bool} {sc : α → α}
    {de deOut : Nat → Nat} (c X : Nat) (u : ℝ) (hu : |u| ≤ (X : ℝ))
    (hde0 : de 0 ≤ deOut 0) (hdeS : ∀ d, deOut (d + 1) = de (d + 1) + X * deOut d)
    (hsc : ∀ d a, hd d a = true → |ev (sc a) - ((c : ℝ) / (pS48N : ℝ)) * ev a| ≤ (de d : ℝ) / (pS48N
      : ℝ)) :
    ∀ d (xs : List α), hasDegL hd d xs = true →
      |evalL ev u (xs.map sc) - ((c : ℝ) / (pS48N : ℝ)) * evalL ev u xs| ≤ (deOut d : ℝ) / (pS48N :
        ℝ)
  | d, [], _ => by
      simp only [List.map_nil, evalL, mul_zero, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, x :: xs, h => by
      simp only [hasDegL, Bool.and_eq_true] at h
      cases xs with
      | nil =>
          simp only [List.map, evalL, mul_zero, add_zero]
          exact le_trans (hsc 0 x h.1) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hde0) (le_of_lt
            pS48_pos))
      | cons _ _ => simp at h
  | d + 1, x :: xs, h => by
      simp only [hasDegL, List.map, evalL, Bool.and_eq_true] at h ⊢
      have h1 := hsc (d + 1) x h.1
      have h2 := evalL_mapSc_err c X u hu hde0 hdeS hsc d xs h.2
      have hrew : ev (sc x) + u * evalL ev u (xs.map sc) - (c : ℝ) / (pS48N : ℝ) * (ev x + u * evalL
        ev u xs) =
          (ev (sc x) - (c : ℝ) / (pS48N : ℝ) * ev x) +
          u * (evalL ev u (xs.map sc) - (c : ℝ) / (pS48N : ℝ) * evalL ev u xs) := by ring
      rw [hrew, hdeS d]; push_cast
      have htri := abs_add_le (ev (sc x) - (c : ℝ) / (pS48N : ℝ) * ev x)
        (u * (evalL ev u (xs.map sc) - (c : ℝ) / (pS48N : ℝ) * evalL ev u xs))
      have hm : |u * (evalL ev u (xs.map sc) - (c : ℝ) / (pS48N : ℝ) * evalL ev u xs)| ≤
          (X : ℝ) * ((deOut d : ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hu h2 (abs_nonneg _) (Nat.cast_nonneg X)
      have hadd_div : ((de (d + 1) : ℝ) + (X : ℝ) * (deOut d : ℝ)) / (pS48N : ℝ) =
          (de (d + 1) : ℝ) / (pS48N : ℝ) + (X : ℝ) * ((deOut d : ℝ) / (pS48N : ℝ)) := by ring
      linarith

private theorem evalS1_mapSc_err (c X d : Nat) {u5 : ℝ} (h5 : |u5| ≤ X) (p : S1) (hp : hasDegS1 d p
  = true) :
    |evalS1 u5 (mapSc1 c p) - ((c : ℝ) / (pS48N : ℝ)) * evalS1 u5 p| ≤ (degErr1 X d : ℝ) / (pS48N :
      ℝ) := by
  rw [mapSc1_eq_map]
  exact evalL_mapSc_err (de := fun _ => 1) (deOut := degErr1 X) c X u5 h5 (le_refl 1) (fun _ => rfl)
    (fun _ a _ => by simpa [Nat.cast_one] using snVal_mulC_err c a) d p hp

private theorem evalS2_mapSc_err (c X d : Nat) {u4 u5 : ℝ} (h4 : |u4| ≤ X) (h5 : |u5| ≤ X) (p : S2)
  (hp : hasDegS2 d p = true) :
    |evalS2 u4 u5 (mapSc2 c p) - ((c : ℝ) / (pS48N : ℝ)) * evalS2 u4 u5 p| ≤ (degErr2 X d : ℝ) /
      (pS48N : ℝ) := by
  rw [mapSc2_eq_map]
  exact evalL_mapSc_err (de := degErr1 X) (deOut := degErr2 X) c X u4 h4 (le_refl 1) (fun _ => rfl)
    (fun d' a ha => evalS1_mapSc_err c X d' h5 a ha) d p hp

private theorem evalS3_mapSc_err (c X d : Nat) {u3 u4 u5 : ℝ} (h3 : |u3| ≤ X) (h4 : |u4| ≤ X) (h5 :
  |u5| ≤ X) (p : S3) (hp : hasDegS3 d p = true) :
    |evalS3 u3 u4 u5 (mapSc3 c p) - ((c : ℝ) / (pS48N : ℝ)) * evalS3 u3 u4 u5 p| ≤ (degErr3 X d : ℝ)
      / (pS48N : ℝ) := by
  rw [mapSc3_eq_map]
  exact evalL_mapSc_err (de := degErr2 X) (deOut := degErr3 X) c X u3 h3 (le_refl 1) (fun _ => rfl)
    (fun d' a ha => evalS2_mapSc_err c X d' h4 h5 a ha) d p hp

private theorem evalS4_mapSc_err (c X d : Nat) {u2 u3 u4 u5 : ℝ} (h2 : |u2| ≤ X) (h3 : |u3| ≤ X) (h4
  : |u4| ≤ X) (h5 : |u5| ≤ X) (p : S4) (hp : hasDegS4 d p = true) :
    |evalS4 u2 u3 u4 u5 (mapSc4 c p) - ((c : ℝ) / (pS48N : ℝ)) * evalS4 u2 u3 u4 u5 p| ≤ (degErr4 X
      d : ℝ) / (pS48N : ℝ) := by
  rw [mapSc4_eq_map]
  exact evalL_mapSc_err (de := degErr3 X) (deOut := degErr4 X) c X u2 h2 (le_refl 1) (fun _ => rfl)
    (fun d' a ha => evalS3_mapSc_err c X d' h3 h4 h5 a ha) d p hp

private theorem evalS5_mapSc_err (c X d : Nat) {u1 u2 u3 u4 u5 : ℝ} (h1 : |u1| ≤ X) (h2 : |u2| ≤ X)
  (h3 : |u3| ≤ X) (h4 : |u4| ≤ X) (h5 : |u5| ≤ X) (p : S5) (hp : hasDegS5 d p = true) :
    |evalS5 u1 u2 u3 u4 u5 (mapSc5 c p) - ((c : ℝ) / (pS48N : ℝ)) * evalS5 u1 u2 u3 u4 u5 p| ≤
      (degErr5 X d : ℝ) / (pS48N : ℝ) := by
  rw [mapSc5_eq_map]
  exact evalL_mapSc_err (de := degErr4 X) (deOut := degErr5 X) c X u1 h1 (le_refl 1) (fun _ => rfl)
    (fun d' a ha => evalS4_mapSc_err c X d' h2 h3 h4 h5 a ha) d p hp

private theorem evalL_addSc_err {α} {ev : α → ℝ} {hd : Nat → α → Bool} {addSc : α → α → α} {mapSc :
  List α → List α}
    {de deOut : Nat → Nat} (c X : Nat) (u : ℝ) (hu : |u| ≤ (X : ℝ))
    (hde0 : de 0 ≤ deOut 0) (hdeS : ∀ d, deOut (d + 1) = de (d + 1) + X * deOut d)
    (hadd : ∀ d a b, hd d b = true → |ev (addSc a b) - (ev a + ((c : ℝ) / (pS48N : ℝ)) * ev b)| ≤
      (de d : ℝ) / (pS48N : ℝ))
    (hmap : ∀ d b, hasDegL hd d b = true → |evalL ev u (mapSc b) - ((c : ℝ) / (pS48N : ℝ)) * evalL
      ev u b| ≤ (deOut d : ℝ) / (pS48N : ℝ))
    (zip : List α → List α → List α)
    (hzipL : ∀ ys, zip [] ys = mapSc ys) (hzipR : ∀ xs, zip xs [] = xs)
    (hzipC : ∀ x xs y ys, zip (x :: xs) (y :: ys) = addSc x y :: zip xs ys) :
    ∀ d (xs ys : List α), hasDegL hd d ys = true →
      |evalL ev u (zip xs ys) - (evalL ev u xs + ((c : ℝ) / (pS48N : ℝ)) * evalL ev u ys)| ≤ (deOut
        d : ℝ) / (pS48N : ℝ)
  | d, [], ys, hy => by rw [hzipL]; simpa [evalL] using hmap d ys hy
  | d, x :: xs, [], _ => by
      rw [hzipR]
      simp only [evalL, mul_zero, add_zero, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, x :: xs, y :: ys, hy => by
      rw [hzipC]; simp only [hasDegL, Bool.and_eq_true] at hy
      cases ys with
      | nil =>
          rw [hzipR]; simp only [evalL, mul_zero, add_zero]
          have hrew : ev (addSc x y) + u * evalL ev u xs - (ev x + u * evalL ev u xs + (c : ℝ) /
            (pS48N : ℝ) * ev y) =
              ev (addSc x y) - (ev x + (c : ℝ) / (pS48N : ℝ) * ev y) := by ring
          rw [hrew]; exact le_trans (hadd 0 x y hy.1) (div_le_div_of_nonneg_right (Nat.cast_le.mpr
            hde0) (le_of_lt pS48_pos))
      | cons _ _ => simp at hy
  | d + 1, x :: xs, y :: ys, hy => by
      rw [hzipC]; simp only [hasDegL, Bool.and_eq_true] at hy
      have h1 := hadd (d + 1) x y hy.1
      have h2 := evalL_addSc_err c X u hu hde0 hdeS hadd hmap zip hzipL hzipR hzipC d xs ys hy.2
      simp only [evalL]
      have hrew : ev (addSc x y) + u * evalL ev u (zip xs ys) -
            (ev x + u * evalL ev u xs + (c : ℝ) / (pS48N : ℝ) * (ev y + u * evalL ev u ys)) =
          (ev (addSc x y) - (ev x + (c : ℝ) / (pS48N : ℝ) * ev y)) +
          u * (evalL ev u (zip xs ys) - (evalL ev u xs + (c : ℝ) / (pS48N : ℝ) * evalL ev u ys)) :=
            by ring
      rw [hrew, hdeS d]; push_cast
      have htri := abs_add_le (ev (addSc x y) - (ev x + (c : ℝ) / (pS48N : ℝ) * ev y))
        (u * (evalL ev u (zip xs ys) - (evalL ev u xs + (c : ℝ) / (pS48N : ℝ) * evalL ev u ys)))
      have hm : |u * (evalL ev u (zip xs ys) - (evalL ev u xs + (c : ℝ) / (pS48N : ℝ) * evalL ev u
        ys))| ≤
          (X : ℝ) * ((deOut d : ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hu h2 (abs_nonneg _) (Nat.cast_nonneg X)
      have hadd_div : ((de (d + 1) : ℝ) + (X : ℝ) * (deOut d : ℝ)) / (pS48N : ℝ) =
          (de (d + 1) : ℝ) / (pS48N : ℝ) + (X : ℝ) * ((deOut d : ℝ) / (pS48N : ℝ)) := by ring
      linarith

private theorem evalS1_addSc_err (c X d : Nat) {u5 : ℝ} (h5 : |u5| ≤ X) (a b : S1) (hb : hasDegS1 d
  b = true) :
    |evalS1 u5 (addSc1 c a b) - (evalS1 u5 a + ((c : ℝ) / (pS48N : ℝ)) * evalS1 u5 b)| ≤ (degErr1 X
      d : ℝ) / (pS48N : ℝ) :=
  evalL_addSc_err (de := fun _ => 1) (deOut := degErr1 X) c X u5 h5 (le_refl 1) (fun _ => rfl)
    (fun _ x y _ => by
      rw [snVal_add]; have h := snVal_mulC_err c y
      have hrew : snVal x + snVal (snMulC c y) - (snVal x + (c : ℝ) / (pS48N : ℝ) * snVal y) =
          snVal (snMulC c y) - (c : ℝ) / (pS48N : ℝ) * snVal y := by ring
      rw [hrew]; simpa [Nat.cast_one] using h)
    (fun d' p hp => evalS1_mapSc_err c X d' h5 p hp) (addSc1 c) (fun _ => rfl) (fun xs => by cases
      xs <;> rfl) (fun _ _ _ _ => rfl) d a b hb

private theorem evalS2_addSc_err (c X d : Nat) {u4 u5 : ℝ} (h4 : |u4| ≤ X) (h5 : |u5| ≤ X) (a b :
  S2) (hb : hasDegS2 d b = true) :
    |evalS2 u4 u5 (addSc2 c a b) - (evalS2 u4 u5 a + ((c : ℝ) / (pS48N : ℝ)) * evalS2 u4 u5 b)| ≤
      (degErr2 X d : ℝ) / (pS48N : ℝ) :=
  evalL_addSc_err (de := degErr1 X) (deOut := degErr2 X) c X u4 h4 (le_refl 1) (fun _ => rfl)
    (fun d' x y hy => evalS1_addSc_err c X d' h5 x y hy)
    (fun d' p hp => evalS2_mapSc_err c X d' h4 h5 p hp) (addSc2 c) (fun _ => rfl) (fun xs => by
      cases xs <;> rfl) (fun _ _ _ _ => rfl) d a b hb

private theorem evalS3_addSc_err (c X d : Nat) {u3 u4 u5 : ℝ} (h3 : |u3| ≤ X) (h4 : |u4| ≤ X) (h5 :
  |u5| ≤ X) (a b : S3) (hb : hasDegS3 d b = true) :
    |evalS3 u3 u4 u5 (addSc3 c a b) - (evalS3 u3 u4 u5 a + ((c : ℝ) / (pS48N : ℝ)) * evalS3 u3 u4 u5
      b)| ≤ (degErr3 X d : ℝ) / (pS48N : ℝ) :=
  evalL_addSc_err (de := degErr2 X) (deOut := degErr3 X) c X u3 h3 (le_refl 1) (fun _ => rfl)
    (fun d' x y hy => evalS2_addSc_err c X d' h4 h5 x y hy)
    (fun d' p hp => evalS3_mapSc_err c X d' h3 h4 h5 p hp) (addSc3 c) (fun _ => rfl) (fun xs => by
      cases xs <;> rfl) (fun _ _ _ _ => rfl) d a b hb

private theorem evalS4_addSc_err (c X d : Nat) {u2 u3 u4 u5 : ℝ} (h2 : |u2| ≤ X) (h3 : |u3| ≤ X) (h4
  : |u4| ≤ X) (h5 : |u5| ≤ X) (a b : S4) (hb : hasDegS4 d b = true) :
    |evalS4 u2 u3 u4 u5 (addSc4 c a b) - (evalS4 u2 u3 u4 u5 a + ((c : ℝ) / (pS48N : ℝ)) * evalS4 u2
      u3 u4 u5 b)| ≤ (degErr4 X d : ℝ) / (pS48N : ℝ) :=
  evalL_addSc_err (de := degErr3 X) (deOut := degErr4 X) c X u2 h2 (le_refl 1) (fun _ => rfl)
    (fun d' x y hy => evalS3_addSc_err c X d' h3 h4 h5 x y hy)
    (fun d' p hp => evalS4_mapSc_err c X d' h2 h3 h4 h5 p hp) (addSc4 c) (fun _ => rfl) (fun xs =>
      by cases xs <;> rfl) (fun _ _ _ _ => rfl) d a b hb

private theorem evalS5_addSc_err (c X d : Nat) {u1 u2 u3 u4 u5 : ℝ} (h1 : |u1| ≤ X) (h2 : |u2| ≤ X)
  (h3 : |u3| ≤ X) (h4 : |u4| ≤ X) (h5 : |u5| ≤ X) (a b : S5) (hb : hasDegS5 d b = true) :
    |evalS5 u1 u2 u3 u4 u5 (addSc5 c a b) - (evalS5 u1 u2 u3 u4 u5 a + ((c : ℝ) / (pS48N : ℝ)) *
      evalS5 u1 u2 u3 u4 u5 b)| ≤ (degErr5 X d : ℝ) / (pS48N : ℝ) :=
  evalL_addSc_err (de := degErr4 X) (deOut := degErr5 X) c X u1 h1 (le_refl 1) (fun _ => rfl)
    (fun d' x y hy => evalS4_addSc_err c X d' h2 h3 h4 h5 x y hy)
    (fun d' p hp => evalS5_mapSc_err c X d' h1 h2 h3 h4 h5 p hp) (addSc5 c) (fun _ => rfl) (fun xs
      => by cases xs <;> rfl) (fun _ _ _ _ => rfl) d a b hb

/-! ### `mulLinS3` Rounding Error -/

private def tailErrS3 (X d : Nat) : S3 → Nat
  | [] => 0
  | _ :: _ => (1 + X) * degErr3 X (d - 1)

private theorem evalS3_mulLinS3Step_err (a b X : Nat) {x4 x5 x6 : ℝ} (h4 : |x4| ≤ X) (h5 : |x5| ≤ X)
  (h6 : |x6| ≤ X) :
    ∀ (rs : S3) (d : Nat) (prev : S2), hasDegS2 d prev = true →
      (rs = [] ∨ ∃ d', d = d' + 1 ∧ hasDegS3 d' rs = true) →
      |evalS3 x4 x5 x6 (mulLinS3Step a b prev rs) -
        (((b : ℝ) / (pS48N : ℝ)) * evalS2 x5 x6 prev +
         (((a : ℝ) / (pS48N : ℝ)) + ((b : ℝ) / (pS48N : ℝ)) * x4) * evalS3 x4 x5 x6 rs)| ≤
        ((degErr2 X d + tailErrS3 X d rs : Nat) : ℝ) / (pS48N : ℝ)
  | [], d, prev, hp, _ => by
      simp only [mulLinS3Step, evalS3, evalL, tailErrS3, mul_zero, add_zero]
      exact evalS2_mapSc_err b X d h5 h6 prev hp
  | r :: rs, d, prev, hp, hrs => by
      rcases hrs with h | ⟨d', hd, hr⟩
      · cases h
      · subst hd
        simp only [mulLinS3Step, evalS3, evalL, tailErrS3, Nat.add_sub_cancel]
        have hr_head : hasDegS2 d' r = true := by
          cases d' <;> simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hr
          all_goals exact hr.1
        have hhead1 := evalS2_addSc_err b X (d' + 1) h5 h6 (mapSc2 a r) prev hp
        have hhead2 := evalS2_mapSc_err a X d' h5 h6 r hr_head
        have htail_cond : rs = [] ∨ ∃ d'', d' = d'' + 1 ∧ hasDegS3 d'' rs = true := by
          cases d' with
          | zero =>
              simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hr
              cases rs with
              | nil => exact Or.inl rfl
              | cons _ _ => simp at hr
          | succ d'' => simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hr; exact Or.inr ⟨d'',
            rfl, hr.2⟩
        have htail := evalS3_mulLinS3Step_err a b X h4 h5 h6 rs d' r hr_head htail_cond
        unfold evalS3 at htail
        have hrew : evalS2 x5 x6 (addSc2 b (mapSc2 a r) prev) + x4 * evalL (evalS2 x5 x6) x4
          (mulLinS3Step a b r rs) -
              ((b : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 prev + ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N
                : ℝ) * x4) * (evalS2 x5 x6 r + x4 * evalL (evalS2 x5 x6) x4 rs)) =
            (evalS2 x5 x6 (addSc2 b (mapSc2 a r) prev) - (evalS2 x5 x6 (mapSc2 a r) + (b : ℝ) /
              (pS48N : ℝ) * evalS2 x5 x6 prev)) +
            (evalS2 x5 x6 (mapSc2 a r) - (a : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r) +
            x4 * (evalL (evalS2 x5 x6) x4 (mulLinS3Step a b r rs) -
              ((b : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r + ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N :
                ℝ) * x4) * evalL (evalS2 x5 x6) x4 rs)) := by ring
        rw [hrew]
        have htri1 := abs_add_le
          ((evalS2 x5 x6 (addSc2 b (mapSc2 a r) prev) - (evalS2 x5 x6 (mapSc2 a r) + (b : ℝ) /
            (pS48N : ℝ) * evalS2 x5 x6 prev)) +
           (evalS2 x5 x6 (mapSc2 a r) - (a : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r))
          (x4 * (evalL (evalS2 x5 x6) x4 (mulLinS3Step a b r rs) -
              ((b : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r + ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N :
                ℝ) * x4) * evalL (evalS2 x5 x6) x4 rs)))
        have htri2 := abs_add_le
          (evalS2 x5 x6 (addSc2 b (mapSc2 a r) prev) - (evalS2 x5 x6 (mapSc2 a r) + (b : ℝ) / (pS48N
            : ℝ) * evalS2 x5 x6 prev))
          (evalS2 x5 x6 (mapSc2 a r) - (a : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r)
        have hbound_nat : degErr2 X (d' + 1) + degErr2 X d' + X * (degErr2 X d' + tailErrS3 X d' rs)
          ≤
            degErr2 X (d' + 1) + (1 + X) * degErr3 X d' := by
          cases d' with
          | zero =>
              have hrs_nil : rs = [] := by
                simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hr
                cases rs <;> simp_all
              subst hrs_nil; simp [tailErrS3, degErr3, degErr2]; omega
          | succ d'' =>
              have h3 : degErr3 X (d'' + 1) = degErr2 X (d'' + 1) + X * degErr3 X d'' := rfl
              have ht_le : tailErrS3 X (d'' + 1) rs ≤ (1 + X) * degErr3 X d'' := by
                cases rs <;> simp [tailErrS3]
              have hle := Nat.mul_le_mul_left X (Nat.add_le_add_left ht_le (degErr2 X (d'' + 1)))
              rw [h3]; nlinarith
        have hmul : |x4 * (evalL (evalS2 x5 x6) x4 (mulLinS3Step a b r rs) -
              ((b : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r + ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N :
                ℝ) * x4) * evalL (evalS2 x5 x6) x4 rs))| ≤
            (X : ℝ) * (((degErr2 X d' + tailErrS3 X d' rs : Nat) : ℝ) / (pS48N : ℝ)) := by
          rw [abs_mul]; exact mul_le_mul h4 htail (abs_nonneg _) (Nat.cast_nonneg X)
        have hbr : ((degErr2 X (d' + 1) + degErr2 X d' + X * (degErr2 X d' + tailErrS3 X d' rs) :
          Nat) : ℝ) / (pS48N : ℝ) ≤
            ((degErr2 X (d' + 1) + (1 + X) * degErr3 X d' : Nat) : ℝ) / (pS48N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hbound_nat) (le_of_lt pS48_pos)
        push_cast at hbr hmul ⊢
        have hsplit : ((degErr2 X (d' + 1) : ℝ) + (degErr2 X d' : ℝ) + (X : ℝ) * ((degErr2 X d' : ℝ)
          + (tailErrS3 X d' rs : ℝ))) / (pS48N : ℝ) =
            (degErr2 X (d' + 1) : ℝ) / (pS48N : ℝ) + (degErr2 X d' : ℝ) / (pS48N : ℝ) +
            (X : ℝ) * (((degErr2 X d' : ℝ) + (tailErrS3 X d' rs : ℝ)) / (pS48N : ℝ)) := by ring
        linarith

private theorem evalS3_mulLinS3Aux_err (a b X d : Nat) {x4 x5 x6 : ℝ} (h4 : |x4| ≤ X) (h5 : |x5| ≤
  X) (h6 : |x6| ≤ X)
    (p : S3) (hp : hasDegS3 d p = true) :
    |evalS3 x4 x5 x6 (mulLinS3Aux a b p) - (((a : ℝ) / (pS48N : ℝ)) + ((b : ℝ) / (pS48N : ℝ)) * x4)
      * evalS3 x4 x5 x6 p| ≤
      (((1 + X) * degErr3 X d : Nat) : ℝ) / (pS48N : ℝ) := by
  cases p with
  | nil =>
      simp only [evalS3, mulLinS3Aux, evalL, mul_zero, sub_self, abs_zero,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact div_nonneg (by positivity) (le_of_lt pS48_pos)
  | cons r rs =>
      simp only [mulLinS3Aux, evalS3, evalL]
      have hr : hasDegS2 d r = true := by
        cases d <;> simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hp
        all_goals exact hp.1
      have h1 := evalS2_mapSc_err a X d h5 h6 r hr
      have hrs_cond : rs = [] ∨ ∃ d', d = d' + 1 ∧ hasDegS3 d' rs = true := by
        cases d with
        | zero =>
            simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hp
            cases rs with
            | nil => exact Or.inl rfl
            | cons _ _ => simp at hp
        | succ d' => simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hp; exact Or.inr ⟨d', rfl,
          hp.2⟩
      have h2 := evalS3_mulLinS3Step_err a b X h4 h5 h6 rs d r hr hrs_cond
      unfold evalS3 at h2
      have hrew : evalS2 x5 x6 (mapSc2 a r) + x4 * evalL (evalS2 x5 x6) x4 (mulLinS3Step a b r rs) -
            ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N : ℝ) * x4) * (evalS2 x5 x6 r + x4 * evalL
              (evalS2 x5 x6) x4 rs) =
          (evalS2 x5 x6 (mapSc2 a r) - (a : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r) +
          x4 * (evalL (evalS2 x5 x6) x4 (mulLinS3Step a b r rs) -
            ((b : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r + ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N : ℝ)
              * x4) * evalL (evalS2 x5 x6) x4 rs)) := by ring
      rw [hrew]
      have htri := abs_add_le (evalS2 x5 x6 (mapSc2 a r) - (a : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r)
        (x4 * (evalL (evalS2 x5 x6) x4 (mulLinS3Step a b r rs) -
          ((b : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r + ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N : ℝ) *
            x4) * evalL (evalS2 x5 x6) x4 rs)))
      have hmul : |x4 * (evalL (evalS2 x5 x6) x4 (mulLinS3Step a b r rs) -
            ((b : ℝ) / (pS48N : ℝ) * evalS2 x5 x6 r + ((a : ℝ) / (pS48N : ℝ) + (b : ℝ) / (pS48N : ℝ)
              * x4) * evalL (evalS2 x5 x6) x4 rs))| ≤
          (X : ℝ) * (((degErr2 X d + tailErrS3 X d rs : Nat) : ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul h4 h2 (abs_nonneg _) (Nat.cast_nonneg X)
      have hbound_nat : degErr2 X d + X * (degErr2 X d + tailErrS3 X d rs) ≤ (1 + X) * degErr3 X d
        := by
        cases d with
        | zero =>
            have hrs_nil : rs = [] := by
              simp only [hasDegS3, hasDegL, Bool.and_eq_true] at hp
              cases rs <;> simp_all
            subst hrs_nil; simp [tailErrS3, degErr3, degErr2]
        | succ d' =>
            have h3 : degErr3 X (d' + 1) = degErr2 X (d' + 1) + X * degErr3 X d' := rfl
            have ht_le : tailErrS3 X (d' + 1) rs ≤ (1 + X) * degErr3 X d' := by
              cases rs <;> simp [tailErrS3]
            have hle := Nat.mul_le_mul_left X (Nat.add_le_add_left ht_le (degErr2 X (d' + 1)))
            rw [h3]; nlinarith
      have hbr : ((degErr2 X d + X * (degErr2 X d + tailErrS3 X d rs) : Nat) : ℝ) / (pS48N : ℝ) ≤
          (((1 + X) * degErr3 X d : Nat) : ℝ) / (pS48N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hbound_nat) (le_of_lt pS48_pos)
      push_cast at hbr hmul ⊢
      have hsplit : ((degErr2 X d : ℝ) + (X : ℝ) * ((degErr2 X d : ℝ) + (tailErrS3 X d rs : ℝ))) /
        (pS48N : ℝ) =
          (degErr2 X d : ℝ) / (pS48N : ℝ) + (X : ℝ) * (((degErr2 X d : ℝ) + (tailErrS3 X d rs : ℝ))
            / (pS48N : ℝ)) := by ring
      linarith

private theorem evalL_map_lin_err {α} {ev : α → ℝ} {hd : Nat → α → Bool} {f : α → α}
    {de deOut : Nat → Nat} (K : ℝ) (X : Nat) (u : ℝ) (hu : |u| ≤ (X : ℝ))
    (hde0 : de 0 ≤ deOut 0) (hdeS : ∀ d, deOut (d + 1) = de (d + 1) + X * deOut d)
    (hf : ∀ d a, hd d a = true → |ev (f a) - K * ev a| ≤ (de d : ℝ) / (pS48N : ℝ)) :
    ∀ d (xs : List α), hasDegL hd d xs = true →
      |evalL ev u (xs.map f) - K * evalL ev u xs| ≤ (deOut d : ℝ) / (pS48N : ℝ)
  | d, [], _ => by
      simp only [List.map_nil, evalL, mul_zero, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, x :: xs, h => by
      simp only [hasDegL, Bool.and_eq_true] at h
      cases xs with
      | nil =>
          simp only [List.map, evalL, mul_zero, add_zero]
          exact le_trans (hf 0 x h.1)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hde0) (le_of_lt pS48_pos))
      | cons _ _ => simp at h
  | d + 1, x :: xs, h => by
      simp only [hasDegL, List.map, evalL, Bool.and_eq_true] at h ⊢
      have h1 := hf (d + 1) x h.1
      have h2 := evalL_map_lin_err K X u hu hde0 hdeS hf d xs h.2
      have hrew : ev (f x) + u * evalL ev u (xs.map f) - K * (ev x + u * evalL ev u xs) =
          (ev (f x) - K * ev x) + u * (evalL ev u (xs.map f) - K * evalL ev u xs) := by ring
      rw [hrew, hdeS d]; push_cast
      have htri := abs_add_le (ev (f x) - K * ev x) (u * (evalL ev u (xs.map f) - K * evalL ev u
        xs))
      have hm : |u * (evalL ev u (xs.map f) - K * evalL ev u xs)| ≤ (X : ℝ) * ((deOut d : ℝ) /
        (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hu h2 (abs_nonneg _) (Nat.cast_nonneg X)
      have hadd_div : ((de (d + 1) : ℝ) + (X : ℝ) * (deOut d : ℝ)) / (pS48N : ℝ) =
          (de (d + 1) : ℝ) / (pS48N : ℝ) + (X : ℝ) * ((deOut d : ℝ) / (pS48N : ℝ)) := by ring
      linarith

theorem evalS6_mulLinS3_err (a b X d : Nat) {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : |x1| ≤ X) (h2 : |x2| ≤ X) (h3 : |x3| ≤ X) (h4 : |x4| ≤ X) (h5 : |x5| ≤ X) (h6 : |x6| ≤ X)
    (p : S6) (hp : hasDegS6 d p = true) :
    |evalS6 x1 x2 x3 x4 x5 x6 (mulLinS3 a b p) -
      (((a : ℝ) / (pS48N : ℝ)) + ((b : ℝ) / (pS48N : ℝ)) * x4) * evalS6 x1 x2 x3 x4 x5 x6 p| ≤
      (((1 + X) * degErr6 X d : Nat) : ℝ) / (pS48N : ℝ) := by
  have hS4 : ∀ d4 (q : S4), hasDegS4 d4 q = true →
      |evalS4 x3 x4 x5 x6 (mulLinS3At4 a b q) - (((a : ℝ) / (pS48N : ℝ)) + ((b : ℝ) / (pS48N : ℝ)) *
        x4) * evalS4 x3 x4 x5 x6 q| ≤
        (((1 + X) * degErr4 X d4 : Nat) : ℝ) / (pS48N : ℝ) := by
    intro d4 q hq; rw [mulLinS3_4_eq_map]
    exact evalL_map_lin_err (de := fun k => (1 + X) * degErr3 X k) (deOut := fun k => (1 + X) *
      degErr4 X k)
      _ X x3 h3 (by simp [degErr3, degErr4])
      (fun k => by rw [show degErr4 X (k + 1) = degErr3 X (k + 1) + X * degErr4 X k from rfl]; ring)
      (fun d' r hr => evalS3_mulLinS3Aux_err a b X d' h4 h5 h6 r hr) d4 q hq
  have hS5 : ∀ d5 (q : S5), hasDegS5 d5 q = true →
      |evalS5 x2 x3 x4 x5 x6 (mulLinS3At5 a b q) - (((a : ℝ) / (pS48N : ℝ)) +
        ((b : ℝ) / (pS48N : ℝ))
        * x4) * evalS5 x2 x3 x4 x5 x6 q| ≤
        (((1 + X) * degErr5 X d5 : Nat) : ℝ) / (pS48N : ℝ) := by
    intro d5 q hq; rw [mulLinS3_5_eq_map]
    exact evalL_map_lin_err (de := fun k => (1 + X) * degErr4 X k) (deOut := fun k => (1 + X) *
      degErr5 X k)
      _ X x2 h2 (by simp [degErr4, degErr5])
      (fun k => by rw [show degErr5 X (k + 1) = degErr4 X (k + 1) + X * degErr5 X k from rfl]; ring)
      hS4 d5 q hq
  rw [mulLinS3_eq_map]
  exact evalL_map_lin_err (de := fun k => (1 + X) * degErr5 X k) (deOut := fun k => (1 + X) *
    degErr6 X k)
    _ X x1 h1 (by simp [degErr5, degErr6])
    (fun k => by rw [show degErr6 X (k + 1) = degErr5 X (k + 1) + X * degErr6 X k from rfl]; ring)
    hS5 d p hp

/-! ### Translation Shift Error (`sh1T..sh6T`, `eval1T`, `eval2T`, `mapSh1_6`, `shift5Only`) -/

private theorem evalL_shStep_err {α} {ev : α → ℝ} {hd : Nat → α → Bool} {addSc : α → α → α}
    {de deOut : Nat → Nat} (c X : Nat) (u : ℝ) (hu : |u| ≤ (X : ℝ))
    (hde0 : de 0 ≤ deOut 0) (hdeS : ∀ d, deOut (d + 1) = de (d + 1) + X * deOut d)
    (hadd : ∀ d a b, hd d b = true → |ev (addSc a b) - (ev a + ((c : ℝ) / (pS48N : ℝ)) * ev b)| ≤
      (de d : ℝ) / (pS48N : ℝ))
    (shStep : α → List α → List α)
    (hstep_nil : ∀ p, shStep p [] = [p]) (hstep_cons : ∀ p r rs, shStep p (r :: rs) = addSc p r ::
      shStep r rs) :
    ∀ d (prev : α) (rs : List α), hasDegL hd d rs = true →
      |evalL ev u (shStep prev rs) - (ev prev + (((c : ℝ) / (pS48N : ℝ)) + u) * evalL ev u rs)| ≤
        (deOut d : ℝ) / (pS48N : ℝ)
  | d, prev, [], _ => by
      rw [hstep_nil]
      simp only [evalL, mul_zero, add_zero, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, prev, r :: rs, hr => by
      rw [hstep_cons]; simp only [hasDegL, Bool.and_eq_true] at hr
      cases rs with
      | nil =>
          rw [hstep_nil]; simp only [evalL, mul_zero, add_zero]
          have hrew : ev (addSc prev r) + u * ev r - (ev prev + ((c : ℝ) / (pS48N : ℝ) + u) * ev r)
            =
              ev (addSc prev r) - (ev prev + (c : ℝ) / (pS48N : ℝ) * ev r) := by ring
          rw [hrew]; exact le_trans (hadd 0 prev r hr.1) (div_le_div_of_nonneg_right
            (Nat.cast_le.mpr hde0) (le_of_lt pS48_pos))
      | cons _ _ => simp at hr
  | d + 1, prev, r :: rs, hr => by
      rw [hstep_cons]; simp only [hasDegL, Bool.and_eq_true] at hr
      have h1 := hadd (d + 1) prev r hr.1
      have h2 := evalL_shStep_err c X u hu hde0 hdeS hadd shStep hstep_nil hstep_cons d r rs hr.2
      simp only [evalL]
      have hrew : ev (addSc prev r) + u * evalL ev u (shStep r rs) -
            (ev prev + ((c : ℝ) / (pS48N : ℝ) + u) * (ev r + u * evalL ev u rs)) =
          (ev (addSc prev r) - (ev prev + (c : ℝ) / (pS48N : ℝ) * ev r)) +
          u * (evalL ev u (shStep r rs) - (ev r + ((c : ℝ) / (pS48N : ℝ) + u) * evalL ev u rs)) :=
            by ring
      rw [hrew, hdeS d]; push_cast
      have htri := abs_add_le (ev (addSc prev r) - (ev prev + (c : ℝ) / (pS48N : ℝ) * ev r))
        (u * (evalL ev u (shStep r rs) - (ev r + ((c : ℝ) / (pS48N : ℝ) + u) * evalL ev u rs)))
      have hm : |u * (evalL ev u (shStep r rs) - (ev r + ((c : ℝ) / (pS48N : ℝ) + u) * evalL ev u
        rs))| ≤
          (X : ℝ) * ((deOut d : ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hu h2 (abs_nonneg _) (Nat.cast_nonneg X)
      have hadd_div : ((de (d + 1) : ℝ) + (X : ℝ) * (deOut d : ℝ)) / (pS48N : ℝ) =
          (de (d + 1) : ℝ) / (pS48N : ℝ) + (X : ℝ) * ((deOut d : ℝ) / (pS48N : ℝ)) := by ring
      linarith

private theorem evalL_shT_err {α} {ev : α → ℝ} {hd : Nat → α → Bool} {addSc : α → α → α}
    {de deOut : Nat → Nat} (c X : Nat) (u : ℝ) (hu : |u| ≤ (X : ℝ)) (hcu : |((c : ℝ) / (pS48N : ℝ))
      + u| ≤ (X : ℝ))
    (hde0 : de 0 ≤ deOut 0) (hdeS : ∀ d, deOut (d + 1) = de (d + 1) + X * deOut d)
    (hdeMono : ∀ d, de d ≤ deOut d)
    (hadd : ∀ d a b, hd d b = true → |ev (addSc a b) - (ev a + ((c : ℝ) / (pS48N : ℝ)) * ev b)| ≤
      (de d : ℝ) / (pS48N : ℝ))
    (shStep : α → List α → List α) (shT : List α → List α)
    (hstep_nil : ∀ p, shStep p [] = [p]) (hstep_cons : ∀ p r rs, shStep p (r :: rs) = addSc p r ::
      shStep r rs)
    (hsh_nil : shT [] = []) (hsh_one : ∀ a, shT [a] = [a]) (hsh_two : ∀ a b, shT [a, b] = [addSc a
      b, b])
    (hsh_cons : ∀ a b c' qs, shT (a :: b :: c' :: qs) = shStep a (shT (b :: c' :: qs)))
    (hsh_deg : ∀ d xs, hasDegL hd d xs = true → hasDegL hd d (shT xs) = true) :
    ∀ d (xs : List α), hasDegL hd d xs = true →
      |evalL ev u (shT xs) - evalL ev (((c : ℝ) / (pS48N : ℝ)) + u) xs| ≤ (shErrAux deOut X d : ℝ) /
        (pS48N : ℝ)
  | d, [], _ => by
      rw [hsh_nil]
      simp only [evalL, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | d, [a], _ => by
      rw [hsh_one]
      simp only [evalL, mul_zero, add_zero, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, _ :: _ :: _, h => by simp [hasDegL] at h
  | d + 1, [a, b], h => by
      rw [hsh_two]; simp only [evalL, mul_zero, add_zero, shErrAux]
      have hb : hd d b = true := by cases d <;> (simp only [hasDegL, Bool.and_eq_true] at h; exact
        h.2.1)
      have hrew : ev (addSc a b) + u * ev b - (ev a + ((c : ℝ) / (pS48N : ℝ) + u) * ev b) =
          ev (addSc a b) - (ev a + (c : ℝ) / (pS48N : ℝ) * ev b) := by ring
      rw [hrew]
      have hle : de d ≤ X * shErrAux deOut X d + deOut d := by have := hdeMono d; omega
      exact le_trans (hadd d a b hb) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt
        pS48_pos))
  | d + 1, a :: b :: c' :: qs, h => by
      rw [hsh_cons]; simp only [hasDegL, Bool.and_eq_true] at h
      have hdeg := hsh_deg d (b :: c' :: qs) h.2
      have hstep := evalL_shStep_err c X u hu hde0 hdeS hadd shStep hstep_nil hstep_cons d a (shT (b
        :: c' :: qs)) hdeg
      have ih := evalL_shT_err c X u hu hcu hde0 hdeS hdeMono hadd shStep shT hstep_nil hstep_cons
        hsh_nil hsh_one hsh_two hsh_cons hsh_deg d (b :: c' :: qs) h.2
      have hrew : evalL ev u (shStep a (shT (b :: c' :: qs))) -
            (ev a + ((c : ℝ) / (pS48N : ℝ) + u) * evalL ev ((c : ℝ) / (pS48N : ℝ) + u) (b :: c' ::
              qs)) =
          (evalL ev u (shStep a (shT (b :: c' :: qs))) - (ev a + ((c : ℝ) / (pS48N : ℝ) + u) * evalL
            ev u (shT (b :: c' :: qs)))) +
          ((c : ℝ) / (pS48N : ℝ) + u) * (evalL ev u (shT (b :: c' :: qs)) - evalL ev ((c : ℝ) /
            (pS48N : ℝ) + u) (b :: c' :: qs)) := by ring
      change |evalL ev u (shStep a (shT (b :: c' :: qs))) -
            (ev a + ((c : ℝ) / (pS48N : ℝ) + u) * evalL ev ((c : ℝ) / (pS48N : ℝ) + u) (b :: c' ::
              qs))| ≤ _
      rw [hrew]; simp only [shErrAux]; push_cast
      have htri := abs_add_le
        (evalL ev u (shStep a (shT (b :: c' :: qs))) - (ev a + ((c : ℝ) / (pS48N : ℝ) + u) * evalL
          ev u (shT (b :: c' :: qs))))
        (((c : ℝ) / (pS48N : ℝ) + u) * (evalL ev u (shT (b :: c' :: qs)) - evalL ev ((c : ℝ) /
          (pS48N : ℝ) + u) (b :: c' :: qs)))
      have hm : |((c : ℝ) / (pS48N : ℝ) + u) * (evalL ev u (shT (b :: c' :: qs)) - evalL ev ((c : ℝ)
        / (pS48N : ℝ) + u) (b :: c' :: qs))| ≤
          (X : ℝ) * ((shErrAux deOut X d : ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hcu ih (abs_nonneg _) (Nat.cast_nonneg X)
      have hadd_div : ((X : ℝ) * (shErrAux deOut X d : ℝ) + (deOut d : ℝ)) / (pS48N : ℝ) =
          (X : ℝ) * ((shErrAux deOut X d : ℝ) / (pS48N : ℝ)) + (deOut d : ℝ) / (pS48N : ℝ) := by
            ring
      linarith

private theorem de_le_degErr (f g : Nat → Nat) (X : Nat) (h0 : f 0 ≤ g 0) (hS : ∀ d, g (d + 1) = f
  (d + 1) + X * g d) :
    ∀ d, f d ≤ g d | 0 => h0 | d + 1 => by rw [hS d]; omega

private theorem evalS1_sh1T_err (c X d : Nat) {u5 : ℝ} (hu : |u5| ≤ X) (hcu : |((c : ℝ) / (pS48N :
  ℝ)) + u5| ≤ X)
    (p : S1) (hp : hasDegS1 d p = true) :
    |evalS1 u5 (sh1T c p) - evalS1 (((c : ℝ) / (pS48N : ℝ)) + u5) p| ≤ (shErrAux (degErr1 X) X d :
      ℝ) / (pS48N : ℝ) :=
  evalL_shT_err (de := fun _ => 1) (deOut := degErr1 X) c X u5 hu hcu (le_refl 1) (fun _ => rfl)
    (fun d' => degErr1_pos X d')
    (fun _ x y _ => by
      rw [snVal_add]; have h := snVal_mulC_err c y
      have hrew : snVal x + snVal (snMulC c y) - (snVal x + (c : ℝ) / (pS48N : ℝ) * snVal y) =
          snVal (snMulC c y) - (c : ℝ) / (pS48N : ℝ) * snVal y := by ring
      rw [hrew]; simpa [Nat.cast_one] using h)
    (sh1Step c) (sh1T c) (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun
      _ _ _ _ => rfl)
    (hasDegS1_sh1T c) d p hp

private theorem evalS1_eval1T_err (c X : Nat) (hc : ((c : ℝ) / (pS48N : ℝ)) ≤ X) :
    ∀ d (p : S1), hasDegS1 d p = true →
      |snVal (eval1T c p) - evalS1 ((c : ℝ) / (pS48N : ℝ)) p| ≤ (shErrAux (degErr1 X) X d : ℝ) /
        (pS48N : ℝ)
  | d, [], _ => by
      simp only [eval1T, snVal_zero, evalS1, evalL, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | d, [a], _ => by
      simp only [eval1T, evalS1, evalL, mul_zero, add_zero, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, _ :: _ :: _, h => by simp [hasDegS1, hasDegL] at h
  | d + 1, a :: b :: qs, h => by
      simp only [hasDegS1, hasDegL, Bool.and_eq_true] at h
      have ih := evalS1_eval1T_err c X hc d (b :: qs) h.2
      unfold evalS1 at ih
      have hmul := snVal_mulC_err c (eval1T c (b :: qs))
      change |snVal (snAdd a (snMulC c (eval1T c (b :: qs)))) -
              (snVal a + (c : ℝ) / (pS48N : ℝ) * evalL snVal ((c : ℝ) / (pS48N : ℝ)) (b :: qs))| ≤ _
      rw [snVal_add]
      have hrew : snVal a + snVal (snMulC c (eval1T c (b :: qs))) -
            (snVal a + (c : ℝ) / (pS48N : ℝ) * evalL snVal ((c : ℝ) / (pS48N : ℝ)) (b :: qs)) =
          (snVal (snMulC c (eval1T c (b :: qs))) - (c : ℝ) / (pS48N : ℝ) * snVal (eval1T c (b ::
            qs))) +
          ((c : ℝ) / (pS48N : ℝ)) * (snVal (eval1T c (b :: qs)) - evalL snVal ((c : ℝ) / (pS48N :
            ℝ)) (b :: qs)) := by ring
      rw [hrew]; simp only [shErrAux]; push_cast
      have htri := abs_add_le
        (snVal (snMulC c (eval1T c (b :: qs))) - (c : ℝ) / (pS48N : ℝ) * snVal (eval1T c (b :: qs)))
        (((c : ℝ) / (pS48N : ℝ)) * (snVal (eval1T c (b :: qs)) - evalL snVal ((c : ℝ) / (pS48N : ℝ))
          (b :: qs)))
      have hc_abs : |(c : ℝ) / (pS48N : ℝ)| ≤ (X : ℝ) := by
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos))]
        exact hc
      have hm : |((c : ℝ) / (pS48N : ℝ)) * (snVal (eval1T c (b :: qs)) - evalL snVal ((c : ℝ) /
        (pS48N : ℝ)) (b :: qs))| ≤
          (X : ℝ) * ((shErrAux (degErr1 X) X d : ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hc_abs ih (abs_nonneg _) (Nat.cast_nonneg X)
      have h1le : (1 : ℝ) / (pS48N : ℝ) ≤ (degErr1 X d : ℝ) / (pS48N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast degErr1_pos X d) (le_of_lt pS48_pos)
      have hadd_div : ((X : ℝ) * (shErrAux (degErr1 X) X d : ℝ) + (degErr1 X d : ℝ)) / (pS48N : ℝ) =
          (X : ℝ) * ((shErrAux (degErr1 X) X d : ℝ) / (pS48N : ℝ)) + (degErr1 X d : ℝ) / (pS48N : ℝ)
            := by ring
      linarith

private theorem evalS1_axis5_err (c5 w5 X d : Nat) {u5 : ℝ}
    (hu5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) (h5X : |u5| ≤ X) (hcu5 : |((c5 : ℝ) / (pS48N : ℝ)) + u5| ≤
      X)
    (p : S1) (hp : hasDegS1 d p = true) :
    |evalS1 u5 (sh1Axis c5 w5 p) -
      evalS1 (((c5 : ℝ) / (pS48N : ℝ)) + u5) p| ≤ (shiftAllErr1 X d : ℝ) / (pS48N : ℝ) := by
  unfold sh1Axis shiftAllErr1
  split_ifs with hw0
  · have hwz : w5 = 0 := Nat.beq_eq.mp hw0
    have hu0 : u5 = 0 := by
      rw [hwz] at hu5
      simpa only [Nat.cast_zero, zero_div, abs_nonpos_iff] using hu5
    subst hu0; rw [add_zero] at hcu5 ⊢
    have hcX : (c5 : ℝ) / (pS48N : ℝ) ≤ X := by rwa [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (le_of_lt pS48_pos))] at hcu5
    cases p with
    | nil =>
        simp only [evalS1, evalL, sub_self, abs_zero, ge_iff_le]
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
    | cons a ps => simpa [evalS1, evalL] using evalS1_eval1T_err c5 X hcX d (a :: ps) hp
  · exact evalS1_sh1T_err c5 X d h5X hcu5 p hp

private theorem evalS2_sh2T_err (c X d : Nat) {u4 u5 : ℝ} (hu4 : |u4| ≤ X) (hcu4 : |((c : ℝ) /
  (pS48N : ℝ)) + u4| ≤ X) (hu5 : |u5| ≤ X)
    (p : S2) (hp : hasDegS2 d p = true) :
    |evalS2 u4 u5 (sh2T c p) - evalS2 (((c : ℝ) / (pS48N : ℝ)) + u4) u5 p| ≤ (shErrAux (degErr2 X) X
      d : ℝ) / (pS48N : ℝ) :=
  evalL_shT_err (de := degErr1 X) (deOut := degErr2 X) c X u4 hu4 hcu4 (le_refl 1) (fun _ => rfl)
    (de_le_degErr (degErr1 X) (degErr2 X) X (le_refl 1) (fun _ => rfl))
    (fun d' x y hy => evalS1_addSc_err c X d' hu5 x y hy)
    (sh2Step c) (sh2T c) (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun
      _ _ _ _ => rfl)
    (hasDegS2_sh2T c) d p hp

private theorem evalS2_eval2T_err (c X : Nat) {u5 : ℝ} (hc : ((c : ℝ) / (pS48N : ℝ)) ≤ X) (hu5 :
  |u5| ≤ X) :
    ∀ d (p : S2), hasDegS2 d p = true →
      |evalS1 u5 (eval2T c p) - evalS2 ((c : ℝ) / (pS48N : ℝ)) u5 p| ≤ (shErrAux (degErr2 X) X d :
        ℝ) / (pS48N : ℝ)
  | d, [], _ => by
      simp only [evalS1, eval2T, evalL, evalS2, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | d, [a], _ => by
      simp only [eval2T, evalS2, evalL, mul_zero, add_zero, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, _ :: _ :: _, h => by simp [hasDegS2, hasDegL] at h
  | d + 1, a :: b :: qs, h => by
      simp only [hasDegS2, hasDegL, Bool.and_eq_true] at h
      have ih := evalS2_eval2T_err c X hc hu5 d (b :: qs) h.2
      unfold evalS2 at ih
      have hdeg := hasDegS1_eval2T c d (b :: qs) h.2
      have hadd := evalS1_addSc_err c X d hu5 a (eval2T c (b :: qs)) hdeg
      change |evalS1 u5 (addSc1 c a (eval2T c (b :: qs))) -
              (evalS1 u5 a + (c : ℝ) / (pS48N : ℝ) * evalL (evalS1 u5) ((c : ℝ) / (pS48N : ℝ)) (b ::
                qs))| ≤ _
      have hrew : evalS1 u5 (addSc1 c a (eval2T c (b :: qs))) -
            (evalS1 u5 a + (c : ℝ) / (pS48N : ℝ) * evalL (evalS1 u5) ((c : ℝ) / (pS48N : ℝ)) (b ::
              qs)) =
          (evalS1 u5 (addSc1 c a (eval2T c (b :: qs))) - (evalS1 u5 a + (c : ℝ) / (pS48N : ℝ) *
            evalS1 u5 (eval2T c (b :: qs)))) +
          ((c : ℝ) / (pS48N : ℝ)) * (evalS1 u5 (eval2T c (b :: qs)) - evalL (evalS1 u5) ((c : ℝ) /
            (pS48N : ℝ)) (b :: qs)) := by ring
      rw [hrew]; simp only [shErrAux]; push_cast
      have htri := abs_add_le
        (evalS1 u5 (addSc1 c a (eval2T c (b :: qs))) - (evalS1 u5 a + (c : ℝ) / (pS48N : ℝ) * evalS1
          u5 (eval2T c (b :: qs))))
        (((c : ℝ) / (pS48N : ℝ)) * (evalS1 u5 (eval2T c (b :: qs)) - evalL (evalS1 u5) ((c : ℝ) /
          (pS48N : ℝ)) (b :: qs)))
      have hc_abs : |(c : ℝ) / (pS48N : ℝ)| ≤ (X : ℝ) := by
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos))]
        exact hc
      have hm : |((c : ℝ) / (pS48N : ℝ)) * (evalS1 u5 (eval2T c (b :: qs)) - evalL (evalS1 u5) ((c :
        ℝ) / (pS48N : ℝ)) (b :: qs))| ≤
          (X : ℝ) * ((shErrAux (degErr2 X) X d : ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hc_abs ih (abs_nonneg _) (Nat.cast_nonneg X)
      have hle : (degErr1 X d : ℝ) / (pS48N : ℝ) ≤ (degErr2 X d : ℝ) / (pS48N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (de_le_degErr (degErr1 X) (degErr2 X) X (le_refl
          1) (fun _ => rfl) d)) (le_of_lt pS48_pos)
      have hadd_div : ((X : ℝ) * (shErrAux (degErr2 X) X d : ℝ) + (degErr2 X d : ℝ)) / (pS48N : ℝ) =
          (X : ℝ) * ((shErrAux (degErr2 X) X d : ℝ) / (pS48N : ℝ)) + (degErr2 X d : ℝ) / (pS48N : ℝ)
            := by ring
      linarith

private theorem evalS2_sh2Axis_err (c4 w4 X d : Nat) {u4 u5 : ℝ}
    (hu4w : |u4| ≤ (w4 : ℝ) / (pS48N : ℝ)) (hu4 : |u4| ≤ X) (hcu4 : |((c4 : ℝ) / (pS48N : ℝ)) + u4|
      ≤ X) (hu5 : |u5| ≤ X)
    (p : S2) (hp : hasDegS2 d p = true) :
    |evalS2 u4 u5 (sh2Axis c4 w4 p) - evalS2 (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 p| ≤ (shErrAux
      (degErr2 X) X d : ℝ) / (pS48N : ℝ) := by
  unfold sh2Axis; split_ifs with hw0
  · have hwz : w4 = 0 := Nat.beq_eq.mp hw0
    have hu0 : u4 = 0 := by
      rw [hwz] at hu4w
      simpa only [Nat.cast_zero, zero_div, abs_nonpos_iff] using hu4w
    subst hu0; rw [add_zero] at hcu4 ⊢
    have hcX : (c4 : ℝ) / (pS48N : ℝ) ≤ X := by rwa [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
      (le_of_lt pS48_pos))] at hcu4
    cases p with
    | nil =>
        simp only [evalS2, evalL, sub_self, abs_zero, ge_iff_le]
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
    | cons a ps => simpa [evalS2, evalL] using evalS2_eval2T_err c4 X hcX hu5 d (a :: ps) hp
  · exact evalS2_sh2T_err c4 X d hu4 hcu4 hu5 p hp

private theorem evalS3_sh3T_err (c X d : Nat) {u3 u4 u5 : ℝ} (hu3 : |u3| ≤ X) (hcu3 : |((c : ℝ) /
  (pS48N : ℝ)) + u3| ≤ X) (hu4 : |u4| ≤ X) (hu5 : |u5| ≤ X)
    (p : S3) (hp : hasDegS3 d p = true) :
    |evalS3 u3 u4 u5 (sh3T c p) - evalS3 (((c : ℝ) / (pS48N : ℝ)) + u3) u4 u5 p| ≤ (shErrAux
      (degErr3 X) X d : ℝ) / (pS48N : ℝ) :=
  evalL_shT_err (de := degErr2 X) (deOut := degErr3 X) c X u3 hu3 hcu3 (le_refl 1) (fun _ => rfl)
    (de_le_degErr (degErr2 X) (degErr3 X) X (le_refl 1) (fun _ => rfl))
    (fun d' x y hy => evalS2_addSc_err c X d' hu4 hu5 x y hy)
    (sh3Step c) (sh3T c) (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun
      _ _ _ _ => rfl)
    (hasDegS3_sh3T c) d p hp

private theorem evalS4_sh4T_err (c X d : Nat) {u2 u3 u4 u5 : ℝ} (hu2 : |u2| ≤ X) (hcu2 : |((c : ℝ) /
  (pS48N : ℝ)) + u2| ≤ X) (hu3 : |u3| ≤ X) (hu4 : |u4| ≤ X) (hu5 : |u5| ≤ X)
    (p : S4) (hp : hasDegS4 d p = true) :
    |evalS4 u2 u3 u4 u5 (sh4T c p) - evalS4 (((c : ℝ) / (pS48N : ℝ)) + u2) u3 u4 u5 p| ≤ (shErrAux
      (degErr4 X) X d : ℝ) / (pS48N : ℝ) :=
  evalL_shT_err (de := degErr3 X) (deOut := degErr4 X) c X u2 hu2 hcu2 (le_refl 1) (fun _ => rfl)
    (de_le_degErr (degErr3 X) (degErr4 X) X (le_refl 1) (fun _ => rfl))
    (fun d' x y hy => evalS3_addSc_err c X d' hu3 hu4 hu5 x y hy)
    (sh4Step c) (sh4T c) (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun
      _ _ _ _ => rfl)
    (hasDegS4_sh4T c) d p hp

private theorem evalS5_sh5T_err (c X d : Nat) {u1 u2 u3 u4 u5 : ℝ} (hu1 : |u1| ≤ X) (hcu1 : |((c :
  ℝ) / (pS48N : ℝ)) + u1| ≤ X) (hu2 : |u2| ≤ X) (hu3 : |u3| ≤ X) (hu4 : |u4| ≤ X) (hu5 : |u5| ≤ X)
    (p : S5) (hp : hasDegS5 d p = true) :
    |evalS5 u1 u2 u3 u4 u5 (sh5T c p) - evalS5 (((c : ℝ) / (pS48N : ℝ)) + u1) u2 u3 u4 u5 p| ≤
      (shErrAux (degErr5 X) X d : ℝ) / (pS48N : ℝ) :=
  evalL_shT_err (de := degErr4 X) (deOut := degErr5 X) c X u1 hu1 hcu1 (le_refl 1) (fun _ => rfl)
    (de_le_degErr (degErr4 X) (degErr5 X) X (le_refl 1) (fun _ => rfl))
    (fun d' x y hy => evalS4_addSc_err c X d' hu2 hu3 hu4 hu5 x y hy)
    (sh5Step c) (sh5T c) (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun
      _ _ _ _ => rfl)
    (hasDegS5_sh5T c) d p hp

private theorem evalS6_sh6T_err (c X d : Nat) {u0 u1 u2 u3 u4 u5 : ℝ} (hu0 : |u0| ≤ X) (hcu0 : |((c
  : ℝ) / (pS48N : ℝ)) + u0| ≤ X)
    (hu1 : |u1| ≤ X) (hu2 : |u2| ≤ X) (hu3 : |u3| ≤ X) (hu4 : |u4| ≤ X) (hu5 : |u5| ≤ X)
    (p : S6) (hp : hasDegS6 d p = true) :
    |evalS6 u0 u1 u2 u3 u4 u5 (sh6T c p) - evalS6 (((c : ℝ) / (pS48N : ℝ)) + u0) u1 u2 u3 u4 u5 p| ≤
      (shErrAux (degErr6 X) X d : ℝ) / (pS48N : ℝ) :=
  evalL_shT_err (de := degErr5 X) (deOut := degErr6 X) c X u0 hu0 hcu0 (le_refl 1) (fun _ => rfl)
    (de_le_degErr (degErr5 X) (degErr6 X) X (le_refl 1) (fun _ => rfl))
    (fun d' x y hy => evalS5_addSc_err c X d' hu1 hu2 hu3 hu4 hu5 x y hy)
    (sh6Step c) (sh6T c) (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl) (fun
      _ _ _ _ => rfl)
    (hasDegS6_sh6T c) d p hp

private theorem evalL_map_sub_err {α} {ev1 ev2 : α → ℝ} {hd : Nat → α → Bool} {f : α → α} {errF :
  Nat → Nat}
    (X : Nat) (x : ℝ) (hx : |x| ≤ (X : ℝ))
    (hf : ∀ d a, hd d a = true → |ev1 (f a) - ev2 a| ≤ (errF d : ℝ) / (pS48N : ℝ)) :
    ∀ d (xs : List α), hasDegL hd d xs = true →
      |evalL ev1 x (xs.map f) - evalL ev2 x xs| ≤ (sumShiftSub errF X d : ℝ) / (pS48N : ℝ)
  | d, [], _ => by
      simp only [List.map_nil, evalL, sub_self, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  | 0, a :: xs, h => by
      simp only [hasDegL, Bool.and_eq_true] at h
      cases xs with
      | nil => simpa [List.map, evalL, sumShiftSub] using hf 0 a h.1
      | cons _ _ => simp at h
  | d + 1, a :: xs, h => by
      simp only [hasDegL, List.map, evalL, sumShiftSub, Bool.and_eq_true] at h ⊢
      have h1 := hf (d + 1) a h.1
      have h2 := evalL_map_sub_err X x hx hf d xs h.2
      have hrew : ev1 (f a) + x * evalL ev1 x (xs.map f) - (ev2 a + x * evalL ev2 x xs) =
          (ev1 (f a) - ev2 a) + x * (evalL ev1 x (xs.map f) - evalL ev2 x xs) := by ring
      rw [hrew]; push_cast
      have htri := abs_add_le (ev1 (f a) - ev2 a) (x * (evalL ev1 x (xs.map f) - evalL ev2 x xs))
      have hm : |x * (evalL ev1 x (xs.map f) - evalL ev2 x xs)| ≤ (X : ℝ) * ((sumShiftSub errF X d :
        ℝ) / (pS48N : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hx h2 (abs_nonneg _) (Nat.cast_nonneg X)
      have hadd_div : ((errF (d + 1) : ℝ) + (X : ℝ) * (sumShiftSub errF X d : ℝ)) / (pS48N : ℝ) =
          (errF (d + 1) : ℝ) / (pS48N : ℝ) + (X : ℝ) * ((sumShiftSub errF X d : ℝ) / (pS48N : ℝ)) :=
            by ring
      linarith

private theorem sumShiftSub_add (f g : Nat → Nat) (X : Nat) :
    ∀ d, sumShiftSub (fun k => f k + g k) X d = sumShiftSub f X d + sumShiftSub g X d
  | 0 => rfl
  | d + 1 => by simp only [sumShiftSub, sumShiftSub_add f g X d]; ring

/-- Propagate the rounding bound for simultaneous shifts in a 2-variable polynomial. -/
def sh5Err2 (X d : Nat) : Nat := shErrAux (degErr2 X) X d
/-- Propagate the rounding bound for simultaneous shifts in a 3-variable polynomial. -/
def sh5Err3 (X d : Nat) : Nat := shErrAux (degErr3 X) X d + sumShiftSub (sh5Err2 X) X d
/-- Propagate the rounding bound for simultaneous shifts in a 4-variable polynomial. -/
def sh5Err4 (X d : Nat) : Nat := shErrAux (degErr4 X) X d + sumShiftSub (sh5Err3 X) X d
/-- Propagate the rounding bound for simultaneous shifts in a 5-variable polynomial. -/
def sh5Err5 (X d : Nat) : Nat := shErrAux (degErr5 X) X d + sumShiftSub (sh5Err4 X) X d
/-- Propagate the rounding bound for simultaneous shifts in a 6-variable polynomial. -/
def sh5Err6 (X d : Nat) : Nat := shErrAux (degErr6 X) X d + sumShiftSub (sh5Err5 X) X d

/-- Propagate the rounding bound for the last-axis shift in a 2-variable polynomial. -/
def ax5Err2 (X d : Nat) : Nat := sumShiftSub (shiftAllErr1 X) X d
/-- Propagate the rounding bound for the last-axis shift in a 3-variable polynomial. -/
def ax5Err3 (X d : Nat) : Nat := sumShiftSub (ax5Err2 X) X d
/-- Propagate the rounding bound for the last-axis shift in a 4-variable polynomial. -/
def ax5Err4 (X d : Nat) : Nat := sumShiftSub (ax5Err3 X) X d
/-- Propagate the rounding bound for the last-axis shift in a 5-variable polynomial. -/
def ax5Err5 (X d : Nat) : Nat := sumShiftSub (ax5Err4 X) X d
/-- Propagate the rounding bound for the last-axis shift in a 6-variable polynomial. -/
def ax5Err6 (X d : Nat) : Nat := sumShiftSub (ax5Err5 X) X d

theorem sh5_add_ax5_eq (X : Nat) : ∀ d, sh5Err6 X d + ax5Err6 X d = shiftAllErr6 X d := by
  have h2 : ∀ d, sh5Err2 X d + ax5Err2 X d = shiftAllErr2 X d := fun _ => rfl
  have h3 : ∀ d, sh5Err3 X d + ax5Err3 X d = shiftAllErr3 X d := fun d => by
    unfold sh5Err3 ax5Err3 shiftAllErr3; rw [add_assoc, ← sumShiftSub_add]
    exact congrArg (shErrAux (degErr3 X) X d + ·) (congrArg (fun f => sumShiftSub f X d) (funext
      h2))
  have h4 : ∀ d, sh5Err4 X d + ax5Err4 X d = shiftAllErr4 X d := fun d => by
    unfold sh5Err4 ax5Err4 shiftAllErr4; rw [add_assoc, ← sumShiftSub_add]
    exact congrArg (shErrAux (degErr4 X) X d + ·) (congrArg (fun f => sumShiftSub f X d) (funext
      h3))
  have h5 : ∀ d, sh5Err5 X d + ax5Err5 X d = shiftAllErr5 X d := fun d => by
    unfold sh5Err5 ax5Err5 shiftAllErr5; rw [add_assoc, ← sumShiftSub_add]
    exact congrArg (shErrAux (degErr5 X) X d + ·) (congrArg (fun f => sumShiftSub f X d) (funext
      h4))
  intro d; unfold sh5Err6 ax5Err6 shiftAllErr6; rw [add_assoc, ← sumShiftSub_add]
  exact congrArg (shErrAux (degErr6 X) X d + ·) (congrArg (fun f => sumShiftSub f X d) (funext h5))

theorem evalS6_mapSh1_6_err (c5 w5 X d : Nat) {x0 x1 x2 x3 x4 u5 : ℝ}
    (hx0 : |x0| ≤ X) (hx1 : |x1| ≤ X) (hx2 : |x2| ≤ X) (hx3 : |x3| ≤ X) (hx4 : |x4| ≤ X)
    (hu5w : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) (hu5 : |u5| ≤ X) (hcu5 : |((c5 : ℝ) / (pS48N : ℝ)) + u5|
      ≤ X)
    (p : S6) (hp : hasDegS6 d p = true) :
    |evalS6 x0 x1 x2 x3 x4 u5 (mapSh1At6 c5 w5 p) - evalS6 x0 x1 x2 x3 x4 (((c5 : ℝ) /
      (pS48N : ℝ)) +
      u5) p| ≤
      (ax5Err6 X d : ℝ) / (pS48N : ℝ) := by
  have h2 : ∀ d2 (q : S2), hasDegS2 d2 q = true →
      |evalS2 x4 u5 (mapSh1_2 c5 w5 q) - evalS2 x4 (((c5 : ℝ) / (pS48N : ℝ)) + u5) q| ≤ (ax5Err2 X
        d2 : ℝ) / (pS48N : ℝ) := by
    intro d2 q hq; rw [mapSh1_2_eq]
    exact evalL_map_sub_err (errF := shiftAllErr1 X) X x4 hx4
      (fun d1 a ha => evalS1_axis5_err c5 w5 X d1 hu5w hu5 hcu5 a ha) d2 q hq
  have h3 : ∀ d3 (q : S3), hasDegS3 d3 q = true →
      |evalS3 x3 x4 u5 (mapSh1At3 c5 w5 q) - evalS3 x3 x4 (((c5 : ℝ) / (pS48N : ℝ)) + u5) q| ≤
        (ax5Err3 X d3 : ℝ) / (pS48N : ℝ) := by
    intro d3 q hq; rw [mapSh1_3_eq]; exact evalL_map_sub_err (errF := ax5Err2 X) X x3 hx3 h2 d3 q hq
  have h4 : ∀ d4 (q : S4), hasDegS4 d4 q = true →
      |evalS4 x2 x3 x4 u5 (mapSh1At4 c5 w5 q) - evalS4 x2 x3 x4 (((c5 : ℝ) / (pS48N : ℝ)) + u5) q| ≤
        (ax5Err4 X d4 : ℝ) / (pS48N : ℝ) := by
    intro d4 q hq; rw [mapSh1_4_eq]; exact evalL_map_sub_err (errF := ax5Err3 X) X x2 hx2 h3 d4 q hq
  have h5 : ∀ d5 (q : S5), hasDegS5 d5 q = true →
      |evalS5 x1 x2 x3 x4 u5 (mapSh1At5 c5 w5 q) - evalS5 x1 x2 x3 x4 (((c5 : ℝ) /
        (pS48N : ℝ)) + u5)
        q| ≤ (ax5Err5 X d5 : ℝ) / (pS48N : ℝ) := by
    intro d5 q hq; rw [mapSh1_5_eq]; exact evalL_map_sub_err (errF := ax5Err4 X) X x1 hx1 h4 d5 q hq
  rw [mapSh1_6_eq]; exact evalL_map_sub_err (errF := ax5Err5 X) X x0 hx0 h5 d p hp

private theorem mapSh2_3_eq (c4 w4 : Nat) : ∀ p : S3, mapSh2At3 c4 w4 p = p.map (sh2Axis c4 w4)
  | [] => rfl | _ :: ps => congrArg _ (mapSh2_3_eq c4 w4 ps)
private theorem mapSh3_4_eq (c3 c4 w4 : Nat) : ∀ p : S4, mapSh3At4 c3 c4 w4 p = p.map (fun q => sh3T
  c3 (mapSh2At3 c4 w4 q))
  | [] => rfl | _ :: ps => congrArg _ (mapSh3_4_eq c3 c4 w4 ps)
private theorem mapSh4_5_eq (c2 c3 c4 w4 : Nat) : ∀ p : S5, mapSh4At5 c2 c3 c4 w4 p =
    p.map (fun q =>
  sh4T c2 (mapSh3At4 c3 c4 w4 q))
  | [] => rfl | _ :: ps => congrArg _ (mapSh4_5_eq c2 c3 c4 w4 ps)
private theorem mapSh5_6_eq (c1 c2 c3 c4 w4 : Nat) : ∀ p : S6, mapSh5At6 c1 c2 c3 c4 w4 p = p.map
  (fun q => sh5T c1 (mapSh4At5 c2 c3 c4 w4 q))
  | [] => rfl | _ :: ps => congrArg _ (mapSh5_6_eq c1 c2 c3 c4 w4 ps)

theorem evalS6_shift5Only_err (c0 c1 c2 c3 c4 w4 X d : Nat)
    {u0 u1 u2 u3 u4 u5 : ℝ}
    (hu0 : |u0| ≤ X) (hcu0 : |((c0 : ℝ) / (pS48N : ℝ)) + u0| ≤ X)
    (hu1 : |u1| ≤ X) (hcu1 : |((c1 : ℝ) / (pS48N : ℝ)) + u1| ≤ X)
    (hu2 : |u2| ≤ X) (hcu2 : |((c2 : ℝ) / (pS48N : ℝ)) + u2| ≤ X)
    (hu3 : |u3| ≤ X) (hcu3 : |((c3 : ℝ) / (pS48N : ℝ)) + u3| ≤ X)
    (hu4w : |u4| ≤ (w4 : ℝ) / (pS48N : ℝ)) (hu4 : |u4| ≤ X) (hcu4 : |((c4 : ℝ) / (pS48N : ℝ)) + u4|
      ≤ X)
    (hu5 : |u5| ≤ X)
    (p : S6) (hp : hasDegS6 d p = true) :
    |evalS6 u0 u1 u2 u3 u4 u5 (shift5Only c0 c1 c2 c3 c4 w4 p) -
      evalS6 (((c0 : ℝ) / (pS48N : ℝ)) + u0) (((c1 : ℝ) / (pS48N : ℝ)) + u1)
             (((c2 : ℝ) / (pS48N : ℝ)) + u2) (((c3 : ℝ) / (pS48N : ℝ)) + u3)
             (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 p| ≤ (sh5Err6 X d : ℝ) / (pS48N : ℝ) := by
  have h3_deg : ∀ d3 (q : S3), hasDegS3 d3 q = true → hasDegS3 d3 (sh3T c3 (mapSh2At3 c4 w4 q)) =
    true := fun d3 q hq =>
    hasDegS3_sh3T c3 d3 _ (by rw [mapSh2_3_eq]; exact hasDegL_map (hasDegS2_sh2Axis c4 w4) d3 q hq)
  have h3 : ∀ d3 (q : S3), hasDegS3 d3 q = true →
      |evalS3 u3 u4 u5 (sh3T c3 (mapSh2At3 c4 w4 q)) - evalS3 (((c3 : ℝ) /
        (pS48N : ℝ)) + u3) (((c4 :
        ℝ) / (pS48N : ℝ)) + u4) u5 q| ≤
        (sh5Err3 X d3 : ℝ) / (pS48N : ℝ) := by
    intro d3 q hq
    have hm_deg : hasDegS3 d3 (mapSh2At3 c4 w4 q) = true := by
      rw [mapSh2_3_eq]
      exact hasDegL_map (hasDegS2_sh2Axis c4 w4) d3 q hq
    have ha := evalS3_sh3T_err c3 X d3 hu3 hcu3 hu4 hu5 _ hm_deg
    have hb : |evalS3 (((c3 : ℝ) / (pS48N : ℝ)) + u3) u4 u5 (mapSh2At3 c4 w4 q) -
        evalS3 (((c3 : ℝ) / (pS48N : ℝ)) + u3) (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 q| ≤ (sumShiftSub
          (sh5Err2 X) X d3 : ℝ) / (pS48N : ℝ) := by
      rw [mapSh2_3_eq]
      exact evalL_map_sub_err (errF := sh5Err2 X) X _ hcu3 (fun d2 r hr => evalS2_sh2Axis_err c4 w4
        X d2 hu4w hu4 hcu4 hu5 r hr) d3 q hq
    have htri := abs_sub_le (evalS3 u3 u4 u5 (sh3T c3 (mapSh2At3 c4 w4 q)))
      (evalS3 (((c3 : ℝ) / (pS48N : ℝ)) + u3) u4 u5 (mapSh2At3 c4 w4 q))
      (evalS3 (((c3 : ℝ) / (pS48N : ℝ)) + u3) (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 q)
    unfold sh5Err3; push_cast; rw [add_div]; linarith
  have h4_deg : ∀ d4 (q : S4), hasDegS4 d4 q = true → hasDegS4 d4 (sh4T c2 (mapSh3At4 c3 c4 w4 q)) =
    true := fun d4 q hq =>
    hasDegS4_sh4T c2 d4 _ (by rw [mapSh3_4_eq]; exact hasDegL_map h3_deg d4 q hq)
  have h4 : ∀ d4 (q : S4), hasDegS4 d4 q = true →
      |evalS4 u2 u3 u4 u5 (sh4T c2 (mapSh3At4 c3 c4 w4 q)) -
        evalS4 (((c2 : ℝ) / (pS48N : ℝ)) + u2) (((c3 : ℝ) / (pS48N : ℝ)) + u3) (((c4 : ℝ) / (pS48N :
          ℝ)) + u4) u5 q| ≤
        (sh5Err4 X d4 : ℝ) / (pS48N : ℝ) := by
    intro d4 q hq
    have hm_deg : hasDegS4 d4 (mapSh3At4 c3 c4 w4 q) = true := by
      rw [mapSh3_4_eq]
      exact hasDegL_map h3_deg d4 q hq
    have ha := evalS4_sh4T_err c2 X d4 hu2 hcu2 hu3 hu4 hu5 _ hm_deg
    have hb : |evalS4 (((c2 : ℝ) / (pS48N : ℝ)) + u2) u3 u4 u5 (mapSh3At4 c3 c4 w4 q) -
        evalS4 (((c2 : ℝ) / (pS48N : ℝ)) + u2) (((c3 : ℝ) / (pS48N : ℝ)) + u3) (((c4 : ℝ) / (pS48N :
          ℝ)) + u4) u5 q| ≤
        (sumShiftSub (sh5Err3 X) X d4 : ℝ) / (pS48N : ℝ) := by
      rw [mapSh3_4_eq]; exact evalL_map_sub_err (errF := sh5Err3 X) X _ hcu2 h3 d4 q hq
    have htri := abs_sub_le (evalS4 u2 u3 u4 u5 (sh4T c2 (mapSh3At4 c3 c4 w4 q)))
      (evalS4 (((c2 : ℝ) / (pS48N : ℝ)) + u2) u3 u4 u5 (mapSh3At4 c3 c4 w4 q))
      (evalS4 (((c2 : ℝ) / (pS48N : ℝ)) + u2) (((c3 : ℝ) / (pS48N : ℝ)) + u3) (((c4 : ℝ) / (pS48N :
        ℝ)) + u4) u5 q)
    unfold sh5Err4; push_cast; rw [add_div]; linarith
  have h5_deg : ∀ d5 (q : S5), hasDegS5 d5 q = true →
    hasDegS5 d5 (sh5T c1 (mapSh4At5 c2 c3 c4 w4 q))
    = true := fun d5 q hq =>
    hasDegS5_sh5T c1 d5 _ (by rw [mapSh4_5_eq]; exact hasDegL_map h4_deg d5 q hq)
  have h5 : ∀ d5 (q : S5), hasDegS5 d5 q = true →
      |evalS5 u1 u2 u3 u4 u5 (sh5T c1 (mapSh4At5 c2 c3 c4 w4 q)) -
        evalS5 (((c1 : ℝ) / (pS48N : ℝ)) + u1) (((c2 : ℝ) / (pS48N : ℝ)) + u2) (((c3 : ℝ) / (pS48N :
          ℝ)) + u3) (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 q| ≤
        (sh5Err5 X d5 : ℝ) / (pS48N : ℝ) := by
    intro d5 q hq
    have hm_deg : hasDegS5 d5 (mapSh4At5 c2 c3 c4 w4 q) = true := by
      rw [mapSh4_5_eq]
      exact hasDegL_map h4_deg d5 q hq
    have ha := evalS5_sh5T_err c1 X d5 hu1 hcu1 hu2 hu3 hu4 hu5 _ hm_deg
    have hb : |evalS5 (((c1 : ℝ) / (pS48N : ℝ)) + u1) u2 u3 u4 u5 (mapSh4At5 c2 c3 c4 w4 q) -
        evalS5 (((c1 : ℝ) / (pS48N : ℝ)) + u1) (((c2 : ℝ) / (pS48N : ℝ)) + u2) (((c3 : ℝ) / (pS48N :
          ℝ)) + u3) (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 q| ≤
        (sumShiftSub (sh5Err4 X) X d5 : ℝ) / (pS48N : ℝ) := by
      rw [mapSh4_5_eq]; exact evalL_map_sub_err (errF := sh5Err4 X) X _ hcu1 h4 d5 q hq
    have htri := abs_sub_le (evalS5 u1 u2 u3 u4 u5 (sh5T c1 (mapSh4At5 c2 c3 c4 w4 q)))
      (evalS5 (((c1 : ℝ) / (pS48N : ℝ)) + u1) u2 u3 u4 u5 (mapSh4At5 c2 c3 c4 w4 q))
      (evalS5 (((c1 : ℝ) / (pS48N : ℝ)) + u1) (((c2 : ℝ) / (pS48N : ℝ)) + u2) (((c3 : ℝ) / (pS48N :
        ℝ)) + u3) (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 q)
    unfold sh5Err5; push_cast; rw [add_div]; linarith
  have hm6_deg : hasDegS6 d (mapSh5At6 c1 c2 c3 c4 w4 p) = true := by
    rw [mapSh5_6_eq]
    exact hasDegL_map h5_deg d p hp
  have ha := evalS6_sh6T_err c0 X d hu0 hcu0 hu1 hu2 hu3 hu4 hu5 _ hm6_deg
  have hb : |evalS6 (((c0 : ℝ) / (pS48N : ℝ)) + u0) u1 u2 u3 u4 u5 (mapSh5At6 c1 c2 c3 c4 w4 p) -
      evalS6 (((c0 : ℝ) / (pS48N : ℝ)) + u0) (((c1 : ℝ) / (pS48N : ℝ)) + u1) (((c2 : ℝ) / (pS48N :
        ℝ)) + u2)
             (((c3 : ℝ) / (pS48N : ℝ)) + u3) (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 p| ≤
      (sumShiftSub (sh5Err5 X) X d : ℝ) / (pS48N : ℝ) := by
    rw [mapSh5_6_eq]; exact evalL_map_sub_err (errF := sh5Err5 X) X _ hcu0 h5 d p hp
  unfold shift5Only
  have htri := abs_sub_le (evalS6 u0 u1 u2 u3 u4 u5 (sh6T c0 (mapSh5At6 c1 c2 c3 c4 w4 p)))
    (evalS6 (((c0 : ℝ) / (pS48N : ℝ)) + u0) u1 u2 u3 u4 u5 (mapSh5At6 c1 c2 c3 c4 w4 p))
    (evalS6 (((c0 : ℝ) / (pS48N : ℝ)) + u0) (((c1 : ℝ) / (pS48N : ℝ)) + u1) (((c2 : ℝ) / (pS48N :
      ℝ)) + u2)
           (((c3 : ℝ) / (pS48N : ℝ)) + u3) (((c4 : ℝ) / (pS48N : ℝ)) + u4) u5 p)
  unfold sh5Err6; push_cast; rw [add_div]; linarith

/-! ### `splitHT6` Soundness (Tiny-`w5` 5D Head/Tail Split) -/

private theorem sumTail1_acc (w5 : Nat) (bs : S1) : ∀ (curW acc : Nat),
    sumTail1 w5 bs curW acc = acc + sumTail1 w5 bs curW 0 := by
  induction bs with
  | nil => intro _ acc; simp [sumTail1]
  | cons v vs ih =>
      intro curW acc
      cases vs with
      | nil => simp [sumTail1]
      | cons w bs =>
        change sumTail1 w5 (w :: bs) (mulCeil48 curW w5) (Nat.add acc (mulCeil48 (snAbs v) curW)) =
          acc + sumTail1 w5 (w :: bs) (mulCeil48 curW w5) (Nat.add 0 (mulCeil48 (snAbs v) curW))
        simp only [nat_add_eq]
        rw [ih (mulCeil48 curW w5) (acc + mulCeil48 (snAbs v) curW),
            ih (mulCeil48 curW w5) (0 + mulCeil48 (snAbs v) curW)]; omega

private theorem sumTail1_bound (w5 : Nat) {u5 : ℝ} (hu5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) (bs : S1) :
    ∀ (curW : Nat) (m : ℝ), |m| ≤ (curW : ℝ) / (pS48N : ℝ) →
      |m * evalS1 u5 bs| ≤ (sumTail1 w5 bs curW 0 : ℝ) / (pS48N : ℝ) := by
  induction bs with
  | nil => intro _ _ _; simp [evalS1, evalL, sumTail1]
  | cons v vs ih =>
      intro curW m hm
      cases vs with
      | nil =>
        simp only [evalS1, evalL, mul_zero, add_zero, sumTail1, nat_add_eq, Nat.zero_add]
        rw [abs_mul, snVal_abs]
        have h1 : |m| * ((snAbs v : ℝ) / (pS48N : ℝ)) ≤ ((snAbs v : ℝ) / (pS48N : ℝ)) * ((curW : ℝ)
          / (pS48N : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm (div_nonneg (Nat.cast_nonneg _)
            (le_of_lt pS48_pos))
        exact le_trans h1 (le_mulCeil48 (snAbs v) curW)
      | cons w bs =>
        change |m * (snVal v + u5 * evalS1 u5 (w :: bs))| ≤
          (sumTail1 w5 (w :: bs) (mulCeil48 curW w5) (Nat.add 0 (mulCeil48 (snAbs v) curW)) : ℝ) /
            (pS48N : ℝ)
        simp only [nat_add_eq, Nat.zero_add]
        rw [sumTail1_acc w5 (w :: bs) (mulCeil48 curW w5) (mulCeil48 (snAbs v) curW)]
        have hrew : m * (snVal v + u5 * evalS1 u5 (w :: bs)) =
            m * snVal v + (m * u5) * evalS1 u5 (w :: bs) := by ring
        rw [hrew]
        have h1 : |m * snVal v| ≤ (mulCeil48 (snAbs v) curW : ℝ) / (pS48N : ℝ) := by
          rw [abs_mul, snVal_abs]
          have := mul_le_mul_of_nonneg_left hm (div_nonneg (Nat.cast_nonneg (snAbs v)) (le_of_lt
            pS48_pos))
          rw [mul_comm] at this; exact le_trans this (le_mulCeil48 (snAbs v) curW)
        have hmu : |m * u5| ≤ (mulCeil48 curW w5 : ℝ) / (pS48N : ℝ) := by
          rw [abs_mul]; exact le_trans (mul_le_mul hm hu5 (abs_nonneg _) (div_nonneg
            (Nat.cast_nonneg _) (le_of_lt pS48_pos))) (le_mulCeil48 curW w5)
        have h2 := ih (mulCeil48 curW w5) (m * u5) hmu
        have htri := abs_add_le (m * snVal v) ((m * u5) * evalS1 u5 (w :: bs))
        push_cast; rw [add_div]; linarith

private theorem splitHT1_bound (w5 : Nat) {u5 : ℝ} (hu5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ))
    (p : S1) (xp : Nat) (m : ℝ) (hm : |m| ≤ (xp : ℝ) / (pS48N : ℝ)) :
    |m * (evalS1 u5 p - evalS1 0 (splitHT1 w5 p xp).1)| ≤ ((splitHT1 w5 p xp).2 : ℝ) / (pS48N : ℝ)
      := by
  cases p with
  | nil => simp [splitHT1, evalS1, evalL]
  | cons b0 bs =>
      simp only [splitHT1, evalS1, evalL, mul_zero, add_zero]
      have hrew : m * (snVal b0 + u5 * evalL snVal u5 bs - snVal b0) = (m * u5) * evalS1 u5 bs := by
        unfold evalS1; ring
      rw [hrew]
      have hmu : |m * u5| ≤ (mulCeil48 xp w5 : ℝ) / (pS48N : ℝ) := by
        rw [abs_mul]; exact le_trans (mul_le_mul hm hu5 (abs_nonneg _) (div_nonneg (Nat.cast_nonneg
          _) (le_of_lt pS48_pos))) (le_mulCeil48 xp w5)
      exact sumTail1_bound w5 hu5 bs (mulCeil48 xp w5) (m * u5) hmu

private theorem splitHT_lift {α} {ev1 ev2 : α → ℝ} {sp1 : α → Nat → α × Nat} (xk : Nat) {x : ℝ}
    (hx : |x| ≤ (xk : ℝ) / (pS48N : ℝ))
    (h1 : ∀ (p : α) (xp : Nat) (m : ℝ), |m| ≤ (xp : ℝ) / (pS48N : ℝ) →
      |m * (ev1 p - ev2 (sp1 p xp).1)| ≤ ((sp1 p xp).2 : ℝ) / (pS48N : ℝ))
    (sp : List α → Nat → List α × Nat)
    (hsp_nil : ∀ xp, sp [] xp = ([], 0))
    (hsp_one : ∀ p xp, sp [p] xp = ([(sp1 p xp).1], (sp1 p xp).2))
    (hsp_cons : ∀ p q ps xp, sp (p :: q :: ps) xp =
      let (h, e1) := sp1 p xp; let (hs, e2) := sp (q :: ps) (mulCeil48 xp xk); (h :: hs, Nat.add e1
        e2))
    (ps : List α) :
    ∀ (xp : Nat) (m : ℝ), |m| ≤ (xp : ℝ) / (pS48N : ℝ) →
      |m * (evalL ev1 x ps - evalL ev2 x (sp ps xp).1)| ≤ ((sp ps xp).2 : ℝ) / (pS48N : ℝ) := by
  induction ps with
  | nil => intro xp _ _; rw [hsp_nil]; simp [evalL]
  | cons p ps ih =>
      intro xp m hm
      cases ps with
      | nil => rw [hsp_one]; simpa [evalL] using h1 p xp m hm
      | cons q qs =>
        rw [hsp_cons]; dsimp only
        have ha := h1 p xp m hm
        have hmx : |m * x| ≤ (mulCeil48 xp xk : ℝ) / (pS48N : ℝ) := by
          rw [abs_mul]; exact le_trans (mul_le_mul hm hx (abs_nonneg _) (div_nonneg (Nat.cast_nonneg
            _) (le_of_lt pS48_pos))) (le_mulCeil48 xp xk)
        have hb := ih (mulCeil48 xp xk) (m * x) hmx
        change |m * ((ev1 p + x * evalL ev1 x (q :: qs)) -
                (ev2 (sp1 p xp).1 + x * evalL ev2 x (sp (q :: qs) (mulCeil48 xp xk)).1))| ≤ _
        have hrew : m * (ev1 p + x * evalL ev1 x (q :: qs) - (ev2 (sp1 p xp).1 + x * evalL ev2 x (sp
          (q :: qs) (mulCeil48 xp xk)).1)) =
            m * (ev1 p - ev2 (sp1 p xp).1) + (m * x) * (evalL ev1 x (q :: qs) - evalL ev2 x (sp (q
              :: qs) (mulCeil48 xp xk)).1) := by ring
        rw [hrew, nat_add_eq]; push_cast; rw [add_div]
        linarith [abs_add_le (m * (ev1 p - ev2 (sp1 p xp).1)) ((m * x) * (evalL ev1 x (q :: qs) -
          evalL ev2 x (sp (q :: qs) (mulCeil48 xp xk)).1))]

theorem evalS6_splitHT6_bound (x0N x1N x2N x3N x4N w5 : Nat) {x0 x1 x2 x3 x4 u5 : ℝ}
    (h0 : |x0| ≤ (x0N : ℝ) / (pS48N : ℝ)) (h1 : |x1| ≤ (x1N : ℝ) / (pS48N : ℝ))
    (h2 : |x2| ≤ (x2N : ℝ) / (pS48N : ℝ)) (h3 : |x3| ≤ (x3N : ℝ) / (pS48N : ℝ))
    (h4 : |x4| ≤ (x4N : ℝ) / (pS48N : ℝ)) (h5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) (p : S6) :
    |evalS6 x0 x1 x2 x3 x4 u5 p - evalS6 x0 x1 x2 x3 x4 0 (splitHT6 x0N x1N x2N x3N x4N w5 p
      pS48N).1| ≤
      ((splitHT6 x0N x1N x2N x3N x4N w5 p pS48N).2 : ℝ) / (pS48N : ℝ) := by
  have hb2 := splitHT_lift x4N h4 (splitHT1_bound w5 h5) (splitHT2 x4N w5) (fun _ => rfl) (fun _ _
    => rfl) (fun _ _ _ _ => rfl)
  have hb3 := splitHT_lift x3N h3 hb2 (splitHT3 x3N x4N w5) (fun _ => rfl) (fun _ _ => rfl) (fun _ _
    _ _ => rfl)
  have hb4 := splitHT_lift x2N h2 hb3 (splitHT4 x2N x3N x4N w5) (fun _ => rfl) (fun _ _ => rfl) (fun
    _ _ _ _ => rfl)
  have hb5 := splitHT_lift x1N h1 hb4 (splitHT5 x1N x2N x3N x4N w5) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl)
  have hb6 := splitHT_lift x0N h0 hb5 (splitHT6 x0N x1N x2N x3N x4N w5) (fun _ => rfl) (fun _ _ =>
    rfl) (fun _ _ _ _ => rfl)
  have h1m : |(1 : ℝ)| ≤ (pS48N : ℝ) / (pS48N : ℝ) := by rw [div_self (ne_of_gt pS48_pos)]; norm_num
  simpa [evalS6, evalS5, evalS4, evalS3, evalS2, evalS1] using hb6 p pS48N 1 h1m

end Kepler.Nli.Engines.FermatPoly
