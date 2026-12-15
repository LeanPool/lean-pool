/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Algebra.Order.Field.Rat

/-! # Length and mass bounds for neighboring intervals -/

@[expose] public section

namespace Burnside495

private theorem rat_add {a b c : ℕ} (h : a + b = c) :
    (a : ℚ) + b = c := (Nat.cast_add a b).symm.trans (congrArg Nat.cast h)

/-- Charge two disjoint parts of an overlap, each in its own period units. -/
theorem split_overlap {left right p q : ℚ} (hl : 0 ≤ left) (hr : 0 ≤ right)
    (hp : 0 < p) (hq : 0 < q) (h₁ : left + right ≤ 16 * p)
    (h₂ : left + right ≤ 16 * q) : left / p + right / q ≤ 16 := by
  rcases le_total p q with h | h
  · calc
      _ ≤ left / p + right / p :=
        add_le_add_right (div_le_div_of_nonneg_left hr hp h) _
      _ = (left + right) / p := (add_div _ _ _).symm
      _ ≤ 16 := (div_le_iff₀ hp).mpr h₁
  · calc
      _ ≤ left / q + right / q :=
        add_le_add_left (div_le_div_of_nonneg_left hl hq h) _
      _ = (left + right) / q := (add_div _ _ _).symm
      _ ≤ 16 := (div_le_iff₀ hq).mpr h₂

/-- Two marks meeting both sides of a seam in endpoint order. The trailing
part of the first and the leading part of the second lie in their overlap. -/
theorem two_crossing_charge {a b c d p q : ℚ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q)
    (ha : a / p ≤ 15) (hd : d / q ≤ 15)
    (h₁ : b + c ≤ 16 * p) (h₂ : b + c ≤ 16 * q) :
    (a + b) / p + (c + d) / q ≤ 46 := by
  have hbc := split_overlap hb hc hp hq h₁ h₂
  rw [add_div, add_div c d]
  calc
    _ = (a / p + (b / p + c / q)) + d / q := by ac_rfl
    _ ≤ (15 + 16 : ℚ) + 15 := add_le_add (add_le_add ha hbc) hd
    _ = 46 := (congrArg (· + (15 : ℚ)) (rat_add (show 15 + 16 = 31 from rfl))).trans
      (rat_add (show 31 + 15 = 46 from rfl))

/-- A middle mark bridges both free pieces. Its portions outside the pair
occupy part of the overlap with each exterior mark. -/
theorem three_crossing_charge {a l u v r b p q s : ℚ}
    (ha : 0 ≤ a) (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (h₁ : a + l ≤ 16 * p) (h₂ : a + l ≤ 16 * q)
    (h₃ : r + b ≤ 16 * q) (h₄ : r + b ≤ 16 * s)
    (hu : u / q ≤ 15) (hv : v / q ≤ 15)
    (hlen : 47 ≤ (l + (u + v) + r) / q) :
    a / p + (u + v) / q + b / s ≤ 45 := by
  have hac := split_overlap ha hl hp hq h₁ h₂
  have hcb := split_overlap hr hb hq hs h₃ h₄
  have hmid : (u + v) / q ≤ (30 : ℚ) := by
    rw [add_div]
    exact (add_le_add hu hv).trans (rat_add (show 15 + 15 = 30 from rfl)).le
  apply le_of_add_le_add_left (a := (47 : ℚ))
  calc
    _ ≤ (l + (u + v) + r) / q + (a / p + (u + v) / q + b / s) :=
      add_le_add_left hlen _
    _ = (a / p + l / q) + (r / q + b / s) + ((u + v) / q + (u + v) / q) := by
      simp only [add_div, add_assoc, add_left_comm, add_comm]
    _ ≤ (16 + 16 : ℚ) + (30 + 30) := add_le_add (add_le_add hac hcb) (add_le_add hmid hmid)
    _ = 47 + 45 := by
      exact ((congrArg₂ (· + ·) (rat_add (show 16 + 16 = 32 from rfl))
        (rat_add (show 30 + 30 = 60 from rfl))).trans
        (rat_add (show 32 + 60 = 92 from rfl))).trans
        (rat_add (show 47 + 45 = 92 from rfl)).symm

end Burnside495
