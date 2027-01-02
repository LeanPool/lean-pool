/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune17
public import LeanPool.SunFourSquareCubic.A273568FamilyArithmetic
public import LeanPool.SunFourSquareCubic.A273568EvenDone
public import LeanPool.SunFourSquareCubic.A273568Counts

/-! # Odd17 -/

@[expose] public section

namespace Sun273568.Prune17

theorem odd17 (n m : ℕ) (ho : n % 2 = 1)
    (hl : 131205 + 4 * m ^ 6 < 22 * n) (hb : 260 * m ^ 6 ≤ 22 * n) (hu : m % 11 ≠ 0)
    (h3 : Root n m 3 true) (h5 : Root n m 5 true) (h17 : Root n m 17 true) :
    Rotation273568.Good n :=
  use17 first_family n m ho hl hb hu h3 h5 h17

theorem odd_multiples_three (n : ℕ) (ho : n % 2 = 1) (hd : 3 ∣ n)
    (hn : 21724957386 < n) : Rotation273568.Good n :=
  large first_family n ho hd hn

theorem odd_two (n : ℕ) (ho : n % 2 = 1) (hd : n % 3 = 2)
    (hn : 551389090909 < n) : Rotation273568.Good n :=
  large60 first_family n ho hd hn

theorem scaled (n k : ℕ) (hn : 551389090909 < n) (hd : ¬64 ∣ n) (hr : n % 3 ≠ 1) :
    Rotation273568.Good (64 ^ k * n) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    by_cases he : n % 2 = 0
    · exact Panels.all_even_unscaled n hd he
    by_cases h : 3 ∣ n
    · exact odd_multiples_three n (by omega) h (by omega)
    exact odd_two n (by omega) (by omega) hn
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact Rotation273568.scale _ ih

theorem conditional (h : Remaining) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Twins.conditional Panels.all_rotations (Lines.sufficient (combine h))

end Sun273568.Prune17
