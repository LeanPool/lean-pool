/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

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
    a * d ≤ b * c :=
  (div_le_div_iff₀ hc hd).mp h

theorem le_div_mul_of_cross (a b c d : ℚ) (hd : 0 < d) (h : a * d ≤ b * c) : a ≤ b / d * c := by
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hd).mpr h

end ExpAlpha
