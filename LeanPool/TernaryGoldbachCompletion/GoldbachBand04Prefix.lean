/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.GoldbachBand03Prefix
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard0
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard1
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard2
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard3
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard4
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard5
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard6
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard7
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard8
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard9
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard10
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard11
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard12
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard13
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard14
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard15
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard16
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard17
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard18
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard19
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard20
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard21
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard22
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard23
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard24
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard25
public import LeanPool.TernaryGoldbachCompletion.GoldbachBand04Shard26

/-! # GoldbachBand04Prefix

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.GoldbachBand04
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 46104568832 → ∃ p q : Nat, p.Prime ∧
  q.Prime ∧ p + q = n := by
  intro n he h4 hh
  by_cases h : n ≤ 31609054208
  · exact SmallGoldbach.GoldbachBand03.binaryGoldbachUpTo n he h4 h
  · obtain ⟨k, hk⟩ := he
    exact (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
      (SmallGoldbach.join shard0 shard1) (SmallGoldbach.join shard2 shard3)) (SmallGoldbach.join
      (SmallGoldbach.join shard4 shard5) (SmallGoldbach.join shard6 shard7))) (SmallGoldbach.join
      (SmallGoldbach.join (SmallGoldbach.join shard8 shard9) (SmallGoldbach.join shard10 shard11))
      (SmallGoldbach.join (SmallGoldbach.join shard12 shard13) (SmallGoldbach.join shard14
      shard15)))) (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
      shard16 shard17) (SmallGoldbach.join shard18 shard19)) (SmallGoldbach.join
      (SmallGoldbach.join shard20 shard21) (SmallGoldbach.join shard22 shard23)))
      (SmallGoldbach.join (SmallGoldbach.join shard24 shard25) shard26))) n (by omega) (by omega)
      (by omega)
end SmallGoldbach.GoldbachBand04
