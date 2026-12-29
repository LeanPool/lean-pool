/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568StripData23Part0
public import LeanPool.SunFourSquareCubic.A273568StripData23Part1
public import LeanPool.SunFourSquareCubic.A273568StripData23Part2
public import LeanPool.SunFourSquareCubic.A273568StripData23Part3
public import LeanPool.SunFourSquareCubic.A273568StripData23Part4
public import LeanPool.SunFourSquareCubic.A273568StripData23Part5
public import LeanPool.SunFourSquareCubic.A273568StripData23Part6
public import LeanPool.SunFourSquareCubic.A273568StripData23Part7
public import LeanPool.SunFourSquareCubic.A273568StripData23Part8
public import LeanPool.SunFourSquareCubic.A273568StripData23Part9

/-! # Strip Data23 -/

@[expose] public section

namespace Sun273568.Strips


theorem last544 : scan (47, [5636, 3600, 7736, 1344, 6988, 4712]) 14953770221344 [] = true := by
  decide +kernel

theorem chain544 : Chain (start 544) := by
  change Chain 36000544
  apply stripChain544Part0
  apply stripChain544Part1
  apply stripChain544Part2
  apply stripChain544Part3
  apply stripChain544Part4
  apply stripChain544Part5
  apply stripChain544Part6
  apply stripChain544Part7
  apply stripChain544Part8
  apply stripChain544Part9
  exact Chain.last last544

end Sun273568.Strips
