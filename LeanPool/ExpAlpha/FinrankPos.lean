/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Ring

/-!
# Exponential approximation
-/

@[expose] public section

open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_pos_of_mem (S : Submodule K V) (v : V) (hv : v ∈ S) (h0 : v ≠ 0) :
    0 < finrank K S :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun h => h0 (congrArg Subtype.val h)⟩

theorem cross_of_div_le (a b c d : ℚ) (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    a * d ≤ b * c := by
  have e1 : a / c * c = a := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have e2 : b / d * d = b := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le) hd.le
  calc a * d = a / c * c * d := by rw [e1]
    _ ≤ b / d * c * d := h1
    _ = b / d * d * c := by ring
    _ = b * c := by rw [e2]

theorem le_div_mul_of_cross (a b c d : ℚ) (hd : 0 < d) (h : a * d ≤ b * c) : a ≤ b / d * c := by
  have e2 : b / d * d = b := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  have h1 : a * d ≤ b / d * c * d := by
    calc a * d ≤ b * c := h
      _ = b / d * d * c := by rw [e2]
      _ = b / d * c * d := by ring
  exact le_of_mul_le_mul_right h1 hd

end ExpAlpha
