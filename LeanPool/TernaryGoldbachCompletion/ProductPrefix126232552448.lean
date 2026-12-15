/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand06Prefix
public import LeanPool.TernaryGoldbachCompletion.ProductSuffix126232552448

/-! # ProductPrefix126232552448

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductPrefix126232552448

theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 126232552448 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 hh
  by_cases h : n ≤ 100328530944
  · exact GoldbachBand06.binaryGoldbachUpTo n he h4 h
  · obtain ⟨k, hk⟩ := he
    exact ProductSuffix126232552448.covered n (by omega) (by omega) (by omega)

end SmallGoldbach.ProductPrefix126232552448
