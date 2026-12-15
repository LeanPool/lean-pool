/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductPrefix152539227136
public import LeanPool.TernaryGoldbachCompletion.ProductExtension152539227136To180456514560

/-! # ProductPrefix180456514560

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductPrefix180456514560
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 180456514560 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 ht
  by_cases small : n ≤ 152539227136
  · exact ProductPrefix152539227136.binaryGoldbachUpTo n he h4 small
  · obtain ⟨k, hk⟩ := he
    exact ProductExtension152539227136To180456514560.covered n (by omega) (by omega) (by omega)
end SmallGoldbach.ProductPrefix180456514560
