/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight274Data

/-!
# Window rows for shift 274 starting at 480

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift274
open Letter

private theorem rawPart480 : Interval rawTest 480 8 := by decide +kernel

private theorem rawPart488 : Interval rawTest 488 8 := by decide +kernel

private theorem rawPart496 : Interval rawTest 496 8 := by decide +kernel

private theorem rawPart504 : Interval rawTest 504 8 := by decide +kernel

private theorem rawPart512 : Interval rawTest 512 8 := by decide +kernel

private theorem rawPart520 : Interval rawTest 520 8 := by decide +kernel

private theorem rawPart528 : Interval rawTest 528 8 := by decide +kernel

private theorem rawPart536 : Interval rawTest 536 8 := by decide +kernel

private theorem rawPart544 : Interval rawTest 544 7 := by decide +kernel

theorem rawGroup480 : Interval rawTest 480 71 :=
  (intervalJoin 480 32 39 (intervalJoin 480 16 16 (intervalJoin 480 8 8 rawPart480 rawPart488)
    (intervalJoin 496 8 8 rawPart496 rawPart504)) (intervalJoin 512 16 23 (intervalJoin 512 8 8
    rawPart512 rawPart520) (intervalJoin 528 8 15 rawPart528 (intervalJoin 536 8 7 rawPart536
    rawPart544))))

end Tribonacci.Shift274
