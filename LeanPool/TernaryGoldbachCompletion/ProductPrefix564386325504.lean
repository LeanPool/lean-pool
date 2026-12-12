/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductPrefix257765925888
public import LeanPool.TernaryGoldbachCompletion.ProductExtension257765925888To564386325504

/-! # ProductPrefix564386325504

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductPrefix564386325504
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 564386325504 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 ht
  by_cases small : n ≤ 257765925888
  · exact ProductPrefix257765925888.binaryGoldbachUpTo n he h4 small
  · obtain ⟨k, hk⟩ := he
    exact ProductExtension257765925888To564386325504.covered n (by omega) (by omega) (by omega)
end SmallGoldbach.ProductPrefix564386325504
