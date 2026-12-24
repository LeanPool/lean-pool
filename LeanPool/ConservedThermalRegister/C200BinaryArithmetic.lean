/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200InnerDepth

/-! # Bounded-width elementary bit arithmetic for actual inner-constructor integers
Little-endian bit lists; a cons/tail is a structural tape operation. Boolean
gate costs below charge XOR/AND/OR, not a primitive multiply on huge naturals. -/

@[expose] public section

namespace C200.Coding.InnerBits

/-- Unsigned value of a little-endian Boolean word, allowing redundant high zeros. -/
def value : List Bool → ℕ
  | [] => 0
  | a :: xs => a.toNat + 2 * value xs

/-- Little-endian concatenation shifts the upper word by the lower word's width. -/
theorem value_append (a b : List Bool) : value (a ++ b) = value a + 2 ^ a.length * value b := by
  induction a with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, value, ih, pow_succ]
    ring

/-- An all-zero bit word represents zero at any width. -/
theorem value_replicate_false (width : ℕ) : value (List.replicate width false) = 0 := by
  induction width with
  | zero => rfl
  | succ width ih => simp [List.replicate_succ, value, ih]

/-- Boolean full-adder sum bit. -/
def addBit (a b c : Bool) :=
  xor (xor a b) c

/-- Boolean full-adder outgoing carry. Shares the first xor with the sum bit. -/
def carryBit (a b c : Bool) :=
  (a && b) || (xor a b && c)

/-- Binary full add, including its outgoing carry, realizes ordinary integer addition. -/
theorem bit_sum (a b c : Bool) :
    (addBit a b c).toNat + 2 * (carryBit a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Ripple over the longer input, padding the shorter with zeros. Count six
Boolean gates per column even if the shared xor is evaluated twice. -/
def plus : List Bool → List Bool → Bool → List Bool × ℕ
  | [], [], c => ([c], 0)
  | [], y :: ys, c =>
    let z := plus [] ys (carryBit false y c);
    (addBit false y c :: z.1, z.2 + 6)
  | x :: xs, [], c =>
    let z := plus xs [] (carryBit x false c);
    (addBit x false c :: z.1, z.2 + 6)
  | x :: xs, y :: ys, c =>
    let z := plus xs ys (carryBit x y c);
    (addBit x y c :: z.1, z.2 + 6)

/-- Arithmetic correctness, exact output length and gate count of the ripple adder. -/
theorem plus_spec (a b : List Bool) (c : Bool) :
    value (plus a b c).1 = value a + value b + c.toNat ∧
      (plus a b c).1.length = max a.length b.length + 1 ∧
        (plus a b c).2 = 6 * (max a.length b.length) :=
  by
  induction a, b, c using plus.induct with
  | case1 c => simp [plus, value]
  | case2 y ys c ih =>
    obtain ⟨v, l, g⟩ := ih
    simp [plus, value, v, l, g]; have z := bit_sum false y c; simp at z; omega
  | case3 x xs c ih =>
    obtain ⟨v, l, g⟩ := ih
    simp [plus, value, v, l, g]; have z := bit_sum x false c; simp at z; omega
  | case4 x xs y ys c ih =>
    obtain ⟨v, l, g⟩ := ih
    simp [plus, value, v, l, g, Nat.mul_add]; have z := bit_sum x y c; omega

/-- Shift-and-add multiplication on explicit bit lists. Each column branches
on the actual bit; a zero column never triggers a full integer addition. -/
def times : List Bool → List Bool → List Bool × ℕ
  | [], _ => ([], 0)
  | x :: xs, ys =>
    let p := times xs ys
    if x then
      let z := plus ys (false :: p.1) false
      (z.1, p.2 + z.2 + 1)
    else (false :: p.1, p.2 + 1)

/-- Every intermediate bit list stays linearly bounded in the input widths,
even though padding high zeros is allowed. -/
theorem times_value_width (a b : List Bool) :
    value (times a b).1 = value a * value b ∧
      (times a b).1.length ≤ b.length + 2 * a.length :=
  by
  induction a with
  | nil => simp [times, value]
  | cons x xs ih =>
    have z := plus_spec b (false :: (times xs b).1) false
    have bnd := ih.2
    cases x <;> constructor
    · simp only [times, Bool.false_eq_true, ↓reduceIte, value, Bool.toNat_false, ih.1, zero_add]
      ring
    · simp only [times, Bool.false_eq_true, ↓reduceIte, List.length_cons, Order.add_one_le_iff]
      omega
    · simp only [times, ↓reduceIte, z.1, value, Bool.toNat_false, ih.1, zero_add, add_zero,
        Bool.toNat_true]
      ring
    · simp only [times, ↓reduceIte, z.2.1, List.length_cons, Order.add_one_le_iff, max_lt_iff,
        lt_add_iff_pos_right, Order.lt_two_iff, zero_le, mul_pos_iff_of_pos_left,
        Order.lt_add_one_iff, true_and]
      omega

/-- A quadratic, input-width-only gate bound for the *executed* shift-and-add
run. It also applies to multiplying each normalized native numerator. -/
theorem times_gates (a b : List Bool) :
    (times a b).2 ≤ a.length * (6 * (b.length + 2 * a.length) + 1) := by
  induction a with
  | nil => simp [times]
  | cons x xs ih =>
    have h := (times_value_width xs b).2
    have pay := (plus_spec b (false :: (times xs b).1) false).2.2
    have mx : max b.length ((times xs b).1.length + 1) ≤ b.length + 2 * (xs.length + 1) := by
      omega
    cases x <;> simp [times, pay] <;> nlinarith only [ih, Nat.mul_le_mul_left 6 mx, h]

/-- Read a fixed-width input from least to most significant bit. -/
def word : ℕ → ℕ → List Bool
  | 0, _ => []
  | h + 1, n => decide (n % 2 = 1) :: word h (n / 2)

/-- Exact representability on all values known to fit in the chosen width. -/
theorem word_spec (h n : ℕ) (fits : n < 2 ^ h) :
    value (word h n) = n ∧ (word h n).length = h := by
  induction h generalizing n with
  | zero => simp at fits; subst n; simp [word, value]
  | succ h ih =>
    rw [pow_succ] at fits
    have lo : n / 2 < 2 ^ h := by omega
    have step := ih (n / 2) lo
    simp only [word, value, step.1, step.2, List.length_cons, and_true]
    by_cases E : n % 2 = 1 <;> simp [E] <;> omega

end C200.Coding.InnerBits
