/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductPrefix126232552448
public import LeanPool.TernaryGoldbachCompletion.ProductExtension126232552448To138580583424

/-! # ProductPrefix138580583424

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductPrefix138580583424
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 138580583424 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 ht
  by_cases small : n ≤ 126232552448
  · exact ProductPrefix126232552448.binaryGoldbachUpTo n he h4 small
  · obtain ⟨k, hk⟩ := he
    exact ProductExtension126232552448To138580583424.covered n (by omega) (by omega) (by omega)
end SmallGoldbach.ProductPrefix138580583424
