/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ExtendedPrefix
public import LeanPool.TernaryGoldbachCompletion.ExtensionB0
public import LeanPool.TernaryGoldbachCompletion.ExtensionB1
public import LeanPool.TernaryGoldbachCompletion.ExtensionB2
public import LeanPool.TernaryGoldbachCompletion.ExtensionB3

/-! # ExtendedPrefixB

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ContiguousExtensionB
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 11207959552 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 hh
  by_cases h : n ≤ 10134217728
  · exact SmallGoldbach.ContiguousExtension.binaryGoldbachUpTo n he h4 h
  · obtain ⟨k, hk⟩ := he
    exact (SmallGoldbach.join (SmallGoldbach.join shard0 shard1) (SmallGoldbach.join shard2
      shard3)) n (by omega) (by omega) (by omega)
end SmallGoldbach.ContiguousExtensionB
