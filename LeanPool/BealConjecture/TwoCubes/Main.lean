/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.ReducedPowers
public import LeanPool.BealConjecture.Cyclic.Global
public import LeanPool.BealConjecture.Cyclic.Local
import LeanPool.BealConjecture.TwoCubes.Height
import LeanPool.BealConjecture.TwoCubes.Finite
import Mathlib.RingTheory.Int.Basic

/-! # Two Cubes main estimates -/

namespace OAI.NumberTheory.Beal

open TwoCubes Cyclic

private theorem exclude (global : Global Shape.Local)
    {k : ℕ} (hp : k.Prime) (hk : 5 ≤ k)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x ^ 3 + y ^ 3 = z ^ k) : False := by
  obtain ⟨S⟩ := exists_solution hp hk hx hy hz hc eq
  obtain ⟨T,a,b⟩ := S.normalized
  exact Sieve.impossible T a b (T.bound_norm global)

-- Compare the permutations in `exclude333` in `OAI.NumberTheory.Beal.SmallSignatures`.
public theorem exclude33k (global : Global Shape.Local)
    ⦃k : ℕ⦄ (hp : k.Prime) (hk : 5 ≤ k) : Exclude 3 3 k := by
  intro a b c h
  have odd3 : Odd 3 := by decide
  have a0 : (a:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.a_pos).ne'
  have b0 : (b:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.b_pos).ne'
  have cp : 0 < (c:ℤ) := Nat.cast_pos.mpr
    ((hp.odd_of_ne_two (by omega)).pow_pos_iff.mp h.c_pos)
  have ab := h.ab
  rw [Nat.coprime_pow_left_iff odd3.pos, Nat.coprime_pow_right_iff odd3.pos] at ab
  rcases h.eqn with e | e | e
  · apply exclude global hp hk a0 (neg_ne_zero.mpr b0) cp ab.isCoprime.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · apply exclude global hp hk b0 (neg_ne_zero.mpr a0) cp ab.isCoprime.symm.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · exact exclude global hp hk a0 b0 cp ab.isCoprime (by exact_mod_cast e.symm)

end OAI.NumberTheory.Beal
