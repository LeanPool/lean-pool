/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Header
public import LeanPool.SunFourSquareCubic.A273568Sieve

/-! # Criterion -/

@[expose] public section

namespace Sun273568.Batch

/-- The passes data for the criterion construction. -/
def passes (lo : Nat) : List Nat → Bool
  | [] => true
  | b::bs =>
    let hits := through (lo + 1) &&& full
    ((hits &&& (through lo ||| b)) == hits) && passes (lo + 1) bs

/-- A certified starting point for a residue-class progression. -/
def Ready (m a : Nat) : Prop :=
  ∀ r, a.testBit r = true → ∃ b : Block, ∃ i, test b = true ∧ i < b.w ∧
    read i b.first < 106463231 ∧ read i b.first % 2 = 1 ∧
    260 * m ^ 6 ≤ 22 * (read i b.first + 6463230 * b.h) ∧ read i b.first % 3231615 = r

/-- Readiness of every residue-class row at its indexed parameter. -/
def AllRows (lo : Nat) : List Nat → Prop
  | [] => True
  | b::bs => Ready (lo + 1) b ∧ AllRows (lo + 1) bs

end Sun273568.Batch
