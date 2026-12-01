/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Balanced exponents at a rank-one multiplication seam

These are elementary arithmetic ingredients for the paper's balanced rank-one
normal forms. They use existing integers and `ZMod.valMinAbs`; they do not define
canonical words or assert any selected-triangle provenance.
-/

@[expose] public section

namespace ART.BalancedExponents

/-- A balanced integer is already mathlib's representative modulo an odd n. -/
theorem valMinAbs_intCast_of_balanced (n : ℕ) (hn : Odd n) (x : ℤ)
    (hlo : -((n / 2 : ℕ) : ℤ) ≤ x) (hhi : x ≤ ((n / 2 : ℕ) : ℤ)) :
    (x : ZMod n).valMinAbs = x := by
  have hhalf : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by
    have h := Nat.two_mul_div_two_add_one_of_odd hn
    omega
  have hnzero : n ≠ 0 := by
    intro hz
    rw [hz] at hhalf
    omega
  let : NeZero n := ⟨hnzero⟩
  apply (ZMod.valMinAbs_spec (x : ZMod n) x).mpr
  refine ⟨rfl, ?_⟩
  change -(n : ℤ) < x * 2 ∧ x * 2 ≤ (n : ℤ)
  omega

end ART.BalancedExponents
