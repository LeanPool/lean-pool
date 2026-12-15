/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand01Prefix
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard0
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard1
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard2
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard3
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard4
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard5
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard6
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard7
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard8
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard9
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard10
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand02Shard11

/-! # GoldbachBand02Prefix

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand02
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 21945377792 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 hh
  by_cases h : n ≤ 15502926848
  · exact SmallGoldbach.GoldbachBand01.binaryGoldbachUpTo n he h4 h
  · obtain ⟨k, hk⟩ := he
    exact (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join shard0
      shard1) (SmallGoldbach.join shard2 shard3)) (SmallGoldbach.join (SmallGoldbach.join shard4
      shard5) (SmallGoldbach.join shard6 shard7))) (SmallGoldbach.join (SmallGoldbach.join shard8
      shard9) (SmallGoldbach.join shard10 shard11))) n (by omega) (by omega) (by omega)
end SmallGoldbach.GoldbachBand02
