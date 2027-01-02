/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Vector

/-! # Header -/

@[expose] public section

namespace Sun273568.Batch

/-- The mask data for the header construction. -/
abbrev Mask := Nat × Nat

/-- The merge data for the header construction. -/
def merge (a b : Mask) : Mask :=
  (a.1, if a.1 ≤ b.1 then a.2 ||| (b.2 <<< (b.1 - a.1)) else 0)

/-- The row data for the header construction. -/
def row (m : Nat) (b : Block) (i : Nat) : Mask :=
  let n := read i b.first
  if i < b.w && n < 106463231 && n % 2 == 1 &&
      260 * m ^ 6 ≤ 22 * (n + 6463230 * b.h) then (n % 3231615,1) else (3231615,0)

/-- The cover data for the header construction. -/
def cover (m : Nat) (b : Block) : Nat → Nat → Mask
  | 0, i => row m b i
  | k + 1, i =>
    if i < b.w then merge (cover m b k i) (cover m b k (i + 2 ^ k)) else (3231615,0)

/-- The move data for the header construction. -/
def move (a : Mask) := a.2 <<< a.1

/-- The union data for the header construction. -/
def union (m : Nat) : List Block → Nat
  | [] => 0
  | b::bs => move (cover m b 15 0) ||| union m bs

end Sun273568.Batch
