/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight274Data

/-!
# Window rows for shift 274 starting at 288

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift274
open Letter

private theorem rawPart288 : Interval rawTest 288 8 := by decide +kernel

private theorem rawPart296 : Interval rawTest 296 8 := by decide +kernel

private theorem rawPart304 : Interval rawTest 304 8 := by decide +kernel

private theorem rawPart312 : Interval rawTest 312 8 := by decide +kernel

private theorem rawPart320 : Interval rawTest 320 8 := by decide +kernel

private theorem rawPart328 : Interval rawTest 328 8 := by decide +kernel

private theorem rawPart336 : Interval rawTest 336 8 := by decide +kernel

private theorem rawPart344 : Interval rawTest 344 8 := by decide +kernel

private theorem rawPart352 : Interval rawTest 352 8 := by decide +kernel

private theorem rawPart360 : Interval rawTest 360 8 := by decide +kernel

private theorem rawPart368 : Interval rawTest 368 8 := by decide +kernel

private theorem rawPart376 : Interval rawTest 376 8 := by decide +kernel

theorem rawGroup288 : Interval rawTest 288 96 :=
  (intervalJoin 288 48 48 (intervalJoin 288 24 24 (intervalJoin 288 8 16 rawPart288
    (intervalJoin 296 8 8 rawPart296 rawPart304)) (intervalJoin 312 8 16 rawPart312
    (intervalJoin 320 8 8 rawPart320 rawPart328))) (intervalJoin 336 24 24 (intervalJoin 336 8
    16 rawPart336 (intervalJoin 344 8 8 rawPart344 rawPart352)) (intervalJoin 360 8 16
    rawPart360 (intervalJoin 368 8 8 rawPart368 rawPart376))))

end Tribonacci.Shift274
