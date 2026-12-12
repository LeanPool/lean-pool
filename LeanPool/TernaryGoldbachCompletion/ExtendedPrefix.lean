/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Joined
public import LeanPool.TernaryGoldbachCompletion.Extension0
public import LeanPool.TernaryGoldbachCompletion.Extension1

/-! # ExtendedPrefix

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ContiguousExtension
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 10134217728 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 hh
  by_cases h : n ≤ 10 ^ 10
  · exact SmallGoldbach.Power10.binaryGoldbachUpTo n he h4 h
  · obtain ⟨k, hk⟩ := he
    exact (SmallGoldbach.join shard0 shard1) n (by omega) (by omega) (by omega)
end SmallGoldbach.ContiguousExtension
