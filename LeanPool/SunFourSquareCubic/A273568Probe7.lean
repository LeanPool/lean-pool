/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7
public import LeanPool.SunFourSquareCubic.A273568Probes

/-! # Probe7 -/

@[expose] public section

namespace Sun273568.Panels


/-- The combined square-sum mask through cubic parameter 7. -/
def packed7 : Nat := 0x40201050401020301030501040501020401050301030201
/-- Packed numerical data `first7` for the probe7 case. -/
def first7 : Nat := 0x20103000704060500000000
/-- Ordered certificate data `hints7` for the probe7 case. -/
def hints7 : List (Nat × Nat) := [(0,0x70306010502040000000000),
(1,0x600050400000000030107020000),
(2,0x302000000000000000006040501),
(3,0x4020603000000000700),
(4,0x5000701000000000403),
(5,0x705000000000000000001000602),
(6,0x401020000000000070605030000)]
theorem proof7 : checkSupply 7 ds7 packed7 first7 hints7 = true := by decide +kernel
end Sun273568.Panels
