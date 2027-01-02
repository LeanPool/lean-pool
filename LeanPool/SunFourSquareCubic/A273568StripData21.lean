/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568StripData21Part0
public import LeanPool.SunFourSquareCubic.A273568StripData21Part1
public import LeanPool.SunFourSquareCubic.A273568StripData21Part2
public import LeanPool.SunFourSquareCubic.A273568StripData21Part3
public import LeanPool.SunFourSquareCubic.A273568StripData21Part4
public import LeanPool.SunFourSquareCubic.A273568StripData21Part5
public import LeanPool.SunFourSquareCubic.A273568StripData21Part6
public import LeanPool.SunFourSquareCubic.A273568StripData21Part7
public import LeanPool.SunFourSquareCubic.A273568StripData21Part8
public import LeanPool.SunFourSquareCubic.A273568StripData21Part9
public import LeanPool.SunFourSquareCubic.A273568StripData21Part10
public import LeanPool.SunFourSquareCubic.A273568StripData21Part11

/-! # Strip Data21 -/

@[expose] public section

namespace Sun273568.Strips


theorem last2464 : scan (47, [4622, 5914, 3106, 9518, 11594, 4950]) 4781249144224 [] = true := by
  decide +kernel

theorem chain2464 : Chain (start 2464) := by
  change Chain 36002464
  apply stripChain2464Part0
  apply stripChain2464Part1
  apply stripChain2464Part2
  apply stripChain2464Part3
  apply stripChain2464Part4
  apply stripChain2464Part5
  apply stripChain2464Part6
  apply stripChain2464Part7
  apply stripChain2464Part8
  apply stripChain2464Part9
  apply stripChain2464Part10
  apply stripChain2464Part11
  exact Chain.last last2464

end Sun273568.Strips
