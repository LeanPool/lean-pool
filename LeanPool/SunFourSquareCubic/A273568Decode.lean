/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Header
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Decode -/

@[expose] public section

namespace Sun273568.Batch

theorem half (a c : Bool) :
    (a ^^ c).toNat + 2 * (a && c).toNat = a.toNat + c.toNat := by
  cases a <;> cases c <;> decide

theorem fullAdd (a b c : Bool) :
    ((a ^^ b) ^^ c).toNat + 2 * ((a && b) || ((a ^^ b) && c)).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem read_carry (i : Nat) (xs : Planes) (c : Nat) :
    read i (carry xs c) = read i xs + (c.testBit i).toNat := by
  induction xs generalizing c with
  | nil => simp [carry,read]
  | cons a as ih =>
    rw [carry,read,read,ih,Nat.testBit_xor,Nat.testBit_and]
    have := half (a.testBit i) (c.testBit i)
    omega

theorem read_plus (i : Nat) (xs ys : Planes) (c : Nat) :
    read i (plus xs ys c) = read i xs + read i ys + (c.testBit i).toNat := by
  induction xs generalizing ys c with
  | nil => simp [plus,read_carry,read]
  | cons a as ih =>
    cases ys with
    | nil =>
      simp only [plus,read,ih,Nat.testBit_xor,Nat.testBit_and]
      have := half (a.testBit i) (c.testBit i)
      omega
    | cons b bs =>
      simp only [plus,read,ih,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
      have := fullAdd (a.testBit i) (b.testBit i) (c.testBit i)
      omega

theorem read_add (i : Nat) (xs ys : Planes) :
    read i (add xs ys) = read i xs + read i ys := by
  simp [add,read_plus]

theorem read_gate (i a : Nat) (xs : Planes) :
    read i (gate a xs) = (a.testBit i).toNat * read i xs := by
  unfold gate
  induction xs with
  | nil => simp [read]
  | cons b bs ih =>
    simp only [List.map_cons, read, Nat.testBit_and, ih]
    cases a.testBit i <;> simp

theorem read_twice (i : Nat) (xs : Planes) : read i (0::xs) = 2 * read i xs := by
  simp [read]

theorem read_mul (i : Nat) (xs ys : Planes) :
    read i (mul xs ys) = read i xs * read i ys := by
  induction ys with
  | nil => simp [mul,read]
  | cons a as ih =>
    rw [mul,read_add,read_twice,read_gate,ih,read]
    ring

theorem read_zero (xs : Planes) (i : Nat) (h : (anyBit xs).testBit i = false) :
    read i xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [anyBit,Nat.testBit_or,Bool.or_eq_false_iff] at h
    rw [read,h.1,ih h.2]
    rfl

theorem read_diff (xs ys : Planes) (i : Nat) (h : (diff xs ys).testBit i = false) :
    read i xs = read i ys := by
  induction xs generalizing ys with
  | nil => exact (read_zero ys i h).symm
  | cons a as ih =>
    cases ys with
    | nil =>
      simp only [diff,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rw [read,read,h.1,ih [] h.2]
      rfl
    | cons b bs =>
      simp only [diff,Nat.testBit_or,Nat.testBit_xor,Bool.or_eq_false_iff] at h
      have hab : a.testBit i = b.testBit i := by
        have := h.1
        revert this
        cases a.testBit i <;> cases b.testBit i <;> decide
      rw [read,read,hab,ih bs h.2]

theorem ones_bit (n i : Nat) (h : i < n) : (ones n).testBit i = true := by
  rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact h

theorem read_same {n : Nat} {xs ys : Planes} (h : same n xs ys = true)
    {i : Nat} (hi : i < n) : read i xs = read i ys := by
  have he : diff xs ys &&& ones n = 0 := eq_of_beq h
  have ht := congrArg (fun a : Nat => a.testBit i) he
  simp only [Nat.testBit_and,ones_bit n i hi,Bool.and_true,Nat.zero_testBit] at ht
  exact read_diff xs ys i ht

theorem read_num (n k d i : Nat) (hi : i < n) (hk : k < 2 ^ d) :
    read i (num n k d) = k := by
  induction d generalizing k with
  | zero => simp [num,read]; omega
  | succ d ih =>
    rw [pow_succ] at hk
    rw [num,read,ih _ (by omega)]
    split
    · simp; omega
    · rw [ones_bit _ _ hi]
      simp
      omega

theorem read_right (i j : Nat) (xs : Planes) :
    read i (xs.map (fun x => x >>> j)) = read (j + i) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [List.map_cons,read,read,Nat.testBit_shiftRight,ih]

theorem at_row (b : Block) (hb : test b = true) (i k : Nat)
    (hi : i < b.w) (hk : k < b.h) :
    read (i + b.w * k) (norm b) = read i b.first + 6463230 * k := by
  simp only [test,Bool.and_eq_true] at hb
  induction k with
  | zero => simpa using read_same hb.1.2 hi
  | succ k ih =>
    have hle : k + 1 ≤ b.h - 1 := by omega
    have hlt : i + b.w * k < b.w * (b.h - 1) := by
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left b.w hle)
      rw [Nat.mul_succ]
      omega
    have he := read_same hb.2 hlt
    rw [read_right,read_add,read_num _ _ _ _ hlt (by decide),ih (by omega)] at he
    rw [Nat.mul_succ,show i + (b.w * k + b.w) = b.w + (i + b.w * k) by omega]
    rw [he,Nat.mul_succ,Nat.add_assoc]

theorem verify_row (b : Block) (hb : test b = true) (i k : Nat)
    (hi : i < b.w) (hk : k < b.h) :
    ∃ m y z s d : Nat, s + y = m ^ 3 + 2 * z ∧
      read i b.first + 6463230 * k = 2 * s ^ 2 + y ^ 2 + z ^ 2 + 2 * d ^ 2 := by
  have he := at_row b hb i k hi hk
  simp only [test,Bool.and_eq_true] at hb
  let u := i + b.w * k
  have hu : u < b.w * b.h := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left b.w hk)
    rw [Nat.mul_succ]
    dsimp [u]; omega
  have eq := read_same hb.1.1 hu
  simp only [read_add,read_mul,read_twice] at eq
  refine ⟨read u b.m,read u b.y,read u b.z,read u b.s,read u b.d,?_,?_⟩
  · rw [eq]; ring
  · rw [← he]
    unfold u norm
    simp only [read_add,read_twice,read_mul]
    ring

end Sun273568.Batch
