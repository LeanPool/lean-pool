/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ExpLookup

/-! # LookupSamples

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace ExpLookup

structure Sample where
  n : Nat
  lo : Nat
  hi : Nat

def Sample.check (s : Sample) : Bool :=
  decide (s.n + 1 < 16 ^ 31 ∧ 0 < s.lo ∧ s.lo ≤ (RadixExp.eval RadixExp.arithmeticScale rows
    s.n).lo ∧
    (RadixExp.eval RadixExp.arithmeticScale rows (s.n + 1)).hi ≤ s.hi)

end ExpLookup
