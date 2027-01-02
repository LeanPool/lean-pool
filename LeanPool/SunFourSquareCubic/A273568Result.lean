/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Verified
public import LeanPool.SunFourSquareCubic.A273568Odd
public import LeanPool.SunFourSquareCubic.A273568Transport

/-! # Result -/

@[expose] public section

namespace Sun273568.D
open Rotation273568

/-- Unconditional inputs, with all powers of 64 restored. -/
theorem verified_families (n k : ℕ)
    (h : n ≤ 36000000 ∨ (n % 2 = 1 ∧ n ≤ 100000000) ∨ Extra n ∨ n ∈ records.map wn) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ((64 ^ k * n : ℕ) : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by
  change Good (64 ^ k * n)
  rcases h with hs | ⟨ho,hn⟩ | he
  · exact certified_inputs n (.inl hs) k
  · have aux (j : ℕ) : Good (64 ^ j * n) := by
      induction j with
      | zero =>
        rw [pow_zero,one_mul]
        exact direct_good (odd_to_100M n ho hn)
      | succ j ih =>
        rw [pow_succ',mul_assoc]
        exact Rotation273568.scale _ ih
    exact aux k
  · exact certified_inputs n (.inr he) k

/-- The remaining representability obligation after the direct and modular reductions. -/
def Residual : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 100000000000 → n % 2 = 1 → ¬Eligible n → Direct n

theorem residual_suffices (h : Residual) : SparseCoverage := by
  intro n _ hB ho he
  by_cases small : n ≤ 100000000
  · exact odd_to_100M n ho small
  · exact h n (by omega) hB ho he

/-- This conditional theorem states the remaining obligations explicitly. -/
theorem conditional_result (residual : Residual) (even : EvenCoverage)
    (graph : LocalGraph) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  sparse_assembly (residual_suffices residual) even graph

end Sun273568.D
