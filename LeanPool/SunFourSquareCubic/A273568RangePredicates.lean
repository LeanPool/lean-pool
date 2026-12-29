/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Mathlib.Tactic.LinearCombination

/-! # Arithmetic predicates for the finite range -/

@[expose] public section

namespace Sun273568

/-- A four-square representation with the specified cubic linear combination. -/
def Direct (n : ℕ) : Prop :=
  ∃ (m y z d : ℕ) (s : ℤ), s = (m : ℤ) ^ 3 - y + 2 * z ∧ 0 ≤ s + d ∧
    (n : ℤ) = 2 * s ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + 2 * (d : ℤ) ^ 2


theorem direct_sixteen (a m y z d : ℕ) (s : ℤ)
    (hs : s = 2 * (m : ℤ) ^ 3 - y + 2 * z) (hx : 0 ≤ s + d)
    (ha : (a : ℤ) = 2 * s ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + 2 * (d : ℤ) ^ 2) :
    Direct (16 * a) := by
  refine ⟨2 * m,4 * y,4 * z,4 * d,4 * s,?_,?_,?_⟩
  · push_cast
    linear_combination 4 * hs
  · omega
  · push_cast
    linear_combination 16 * ha


/-- The extra condition used in the range predicates argument. -/
def Extra (n : ℕ) : Prop :=
  ∃ a : ℕ, n = 16 * a ∧
   (((a % 240 = 2 ∨ a % 240 = 194) ∧ a ≤ 142000000) ∨
    ((a % 240 = 26 ∨ a % 240 = 218) ∧ a ≤ 26000000) ∨ (a % 240 = 234 ∧ a ≤ 6000000))

/- Explicit remaining obligations. None is declared as an axiom. -/
/-- Direct representations for the finite ranges used in the reduction. -/
def DirectCoverage : Prop :=
  ∀ n : ℕ, ¬ 64 ∣ n → (n ≤ 36000000 ∨ Extra n) → Direct n


end Sun273568
