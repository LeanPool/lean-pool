/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight274Data

/-!
# Window rows for shift 274 starting at 192

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift274
open Letter

private theorem rawPart192 : Interval rawTest 192 8 := by decide +kernel

private theorem rawPart200 : Interval rawTest 200 8 := by decide +kernel

private theorem rawPart208 : Interval rawTest 208 8 := by decide +kernel

private theorem rawPart216 : Interval rawTest 216 8 := by decide +kernel

private theorem rawPart224 : Interval rawTest 224 8 := by decide +kernel

private theorem rawPart232 : Interval rawTest 232 8 := by decide +kernel

private theorem rawPart240 : Interval rawTest 240 8 := by decide +kernel

private theorem rawPart248 : Interval rawTest 248 8 := by decide +kernel

private theorem rawPart256 : Interval rawTest 256 8 := by decide +kernel

private theorem rawPart264 : Interval rawTest 264 8 := by decide +kernel

private theorem rawPart272 : Interval rawTest 272 8 := by decide +kernel

private theorem rawPart280 : Interval rawTest 280 8 := by decide +kernel

theorem rawGroup192 : Interval rawTest 192 96 :=
  (intervalJoin 192 48 48 (intervalJoin 192 24 24 (intervalJoin 192 8 16 rawPart192
    (intervalJoin 200 8 8 rawPart200 rawPart208)) (intervalJoin 216 8 16 rawPart216
    (intervalJoin 224 8 8 rawPart224 rawPart232))) (intervalJoin 240 24 24 (intervalJoin 240 8
    16 rawPart240 (intervalJoin 248 8 8 rawPart248 rawPart256)) (intervalJoin 264 8 16
    rawPart264 (intervalJoin 272 8 8 rawPart272 rawPart280))))

end Tribonacci.Shift274
