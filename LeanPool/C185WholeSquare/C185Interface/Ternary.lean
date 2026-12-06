/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Data.Fin.Basic

/-! The three observation labels and bounds used by the square scan indexing. -/

@[expose] public section

namespace C185Ternary

theorem blankBound : 0 < (3 : ℕ) := Nat.zero_lt_succ 2
theorem firstBound : 1 < (3 : ℕ) := Nat.one_lt_succ_succ 1
theorem secondBound : 2 < (3 : ℕ) := Nat.lt_succ_self 2

/-- The turn code when neither endpoint is below the threshold times the other. -/
abbrev blank : Fin 3 := (0 : Fin 3)
/-- The turn code for a first endpoint below the threshold times the second. -/
abbrev first : Fin 3 := (1 : Fin 3)
/-- The turn code for a second endpoint below the threshold times the first. -/
abbrev second : Fin 3 := (2 : Fin 3)

@[simp] theorem blank_eq : blank = 0 := rfl
theorem blank_constructor : blank = ⟨0, blankBound⟩ := rfl
@[simp] theorem first_eq : first = 1 := rfl
theorem first_constructor : first = ⟨1, firstBound⟩ := rfl
@[simp] theorem second_eq : second = 2 := rfl
theorem second_constructor : second = ⟨2, secondBound⟩ := rfl

theorem padBound {n : ℕ} (d L : ℕ) (j : Fin n) (inside : d ≤ j.val ∧ j.val < d + L) :
    j.val - d < L :=
  Nat.sub_lt_left_of_lt_add inside.1 inside.2

theorem leftBound {m : ℕ} (e : Fin m) (k : Fin e.val) : k.val < m :=
  Nat.lt_trans k.isLt e.isLt

theorem rightBound {m : ℕ} (e : Fin m) (k : Fin (m - e.val - 1)) : e.val + 1 + k.val < m :=
  Nat.lt_of_lt_of_eq
    (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_eq k.isLt (Nat.sub_sub m e.val 1)) (e.val + 1))
    (Nat.add_sub_of_le (Nat.succ_le_of_lt e.isLt))

theorem readXBound (N m : ℕ) (a : Fin (N + 1 - m) × Fin (N + 1 - m)) (j : Fin m) :
    a.1.val + j.val < N :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left j.isLt a.1.val)
    (Nat.le_of_lt_succ (Nat.add_lt_of_lt_sub (b := m) a.1.isLt))

theorem readYBound (N m : ℕ) (a : Fin (N + 1 - m) × Fin (N + 1 - m)) (j : Fin m) :
    a.2.val + (m - (j.val + 1)) < N :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left
      (Nat.sub_lt_of_pos_le (Nat.zero_lt_succ j.val) (Nat.succ_le_of_lt j.isLt)) a.2.val)
    (Nat.le_of_lt_succ (Nat.add_lt_of_lt_sub (b := m) a.2.isLt))

end C185Ternary
