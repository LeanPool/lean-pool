/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568StripData20Part0
public import LeanPool.SunFourSquareCubic.A273568StripData20Part1
public import LeanPool.SunFourSquareCubic.A273568StripData20Part2
public import LeanPool.SunFourSquareCubic.A273568StripData20Part3
public import LeanPool.SunFourSquareCubic.A273568StripData20Part4
public import LeanPool.SunFourSquareCubic.A273568StripData20Part5
public import LeanPool.SunFourSquareCubic.A273568StripData20Part6

/-! # Strip Data20 -/

@[expose] public section

namespace Sun273568.Strips


theorem last1696 : scan (47, [7426, 5414, 3642, 7230, 11602]) 3592806118816 [] = true := by
  decide +kernel

theorem chain1696 : Chain (start 1696) := by
  change Chain 36001696
  apply stripChain1696Part0
  apply stripChain1696Part1
  apply stripChain1696Part2
  apply stripChain1696Part3
  apply stripChain1696Part4
  apply stripChain1696Part5
  apply stripChain1696Part6
  exact Chain.last last1696

end Sun273568.Strips
