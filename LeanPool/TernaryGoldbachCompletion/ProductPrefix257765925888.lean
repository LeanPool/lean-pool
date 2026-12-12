/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductPrefix180456514560
public import LeanPool.TernaryGoldbachCompletion.ProductExtension180456514560To257765925888

/-! # ProductPrefix257765925888

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductPrefix257765925888
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 257765925888 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 ht
  by_cases small : n ≤ 180456514560
  · exact ProductPrefix180456514560.binaryGoldbachUpTo n he h4 small
  · obtain ⟨k, hk⟩ := he
    exact ProductExtension180456514560To257765925888.covered n (by omega) (by omega) (by omega)
end SmallGoldbach.ProductPrefix257765925888
