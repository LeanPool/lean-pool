/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568StripData22Part0
public import LeanPool.SunFourSquareCubic.A273568StripData22Part1
public import LeanPool.SunFourSquareCubic.A273568StripData22Part2
public import LeanPool.SunFourSquareCubic.A273568StripData22Part3
public import LeanPool.SunFourSquareCubic.A273568StripData22Part4

/-! # Strip Data22 -/

@[expose] public section

namespace Sun273568.Strips


theorem last3616 : scan (47, [4104, 7196, 5408, 4916, 5188, 5724]) 7166013653536 [] = true := by
  decide +kernel

theorem chain3616 : Chain (start 3616) := by
  change Chain 36003616
  apply stripChain3616Part0
  apply stripChain3616Part1
  apply stripChain3616Part2
  apply stripChain3616Part3
  apply stripChain3616Part4
  exact Chain.last last3616

end Sun273568.Strips
