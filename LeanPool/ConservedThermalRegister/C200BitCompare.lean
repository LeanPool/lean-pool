/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BinaryArithmetic

/-! # Exact bit comparators and modular address operations -/

@[expose] public section

namespace C200.Coding.InnerBits

/-- Consume low-order bits first, letting the first strictly different
*higher* bit override the incumbent. Charging six gates allows negation
and a comparison bit in addition to the Boolean operations. -/
def cmpStep (x y c : Bool) :=
  ((!x) && y) || ((x == y) && c)

/-- Lexicographic comparison of zero-extended words, with a tie bit c
(false gives strict comparison, true permits equality). -/
def compareWords : List Bool → List Bool → Bool → Bool × ℕ
  | [], [], c => (c, 0)
  | [], y :: ys, c =>
    let r := compareWords [] ys (cmpStep false y c);
    (r.1, r.2 + 6)
  | x :: xs, [], c =>
    let r := compareWords xs [] (cmpStep x false c);
    (r.1, r.2 + 6)
  | x :: xs, y :: ys, c =>
    let r := compareWords xs ys (cmpStep x y c);
    (r.1, r.2 + 6)

/-- Correct unsigned comparison on unequally sized operands, with every gate
counted and equality handled in the same direction as the native score sort. -/
theorem compareWords_spec (a b : List Bool) (c : Bool) :
    ((compareWords a b c).1 = true ↔ value a < value b ∨ (value a = value b ∧ c = true)) ∧
      (compareWords a b c).2 = 6 * max a.length b.length :=
  by
  induction a, b, c using compareWords.induct with
  | case1 c => simp [compareWords, value]
  | case2 y ys c ih =>
    rcases ih with ⟨v, g⟩; constructor
    · simp only [compareWords, v]; cases y <;> cases c <;> simp [cmpStep, value] <;> omega
    · simp [compareWords, g, Nat.mul_add]
  | case3 x xs c ih =>
    rcases ih with ⟨v, g⟩; constructor
    · simp only [compareWords, v]; cases x <;> cases c <;> simp [cmpStep, value]
    · simp [compareWords, g, Nat.mul_add]
  | case4 x xs y ys c ih =>
    rcases ih with ⟨v, g⟩; constructor
    · simp only [compareWords, v];
      cases x <;> cases y <;> cases c <;> simp [cmpStep, value] <;> omega
    · simp [compareWords, g, Nat.mul_add]

/-- Unsigned values are bounded by their actual stored word length. -/
theorem value_fits (a : List Bool) : value a < 2 ^ a.length := by
  induction a with
  | nil => simp [value]
  | cons x xs ih => cases x <;> simp [value, pow_succ] <;> omega

/-- Separating low and high bits is an exact radix expansion, including at a
cut beyond the high end of a short word. -/
theorem split_value (a : List Bool) (n : ℕ) :
    value a = value (a.take n) + 2 ^ n * value (a.drop n) := by
  induction n generalizing a with
  | zero => simp [value]
  | succ h ih =>
    cases a with
    | nil => simp [value]
    | cons x
      xs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, value, pow_succ]
      rw [ih xs]; ring

/-- Masking is literal list prefix selection, and implements modular reduction
without a costly integer-division oracle. -/
theorem mask_value (a : List Bool) (n : ℕ) : value (a.take n) = value a % 2 ^ n :=
  by
  have fit := value_fits (a.take n)
  have le : (a.take n).length ≤ n := by simp
  have less := fit.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [split_value a n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt less]

/-- Rotate every stored bit; its value is the one's complement for that precise width. -/
theorem not_value (a : List Bool) : value (a.map (!·)) + value a + 1 = 2 ^ a.length := by
  induction a with
  | nil => simp [value]
  | cons x xs ih => cases x <;> simp [value, pow_succ] <;> omega

end C200.Coding.InnerBits
