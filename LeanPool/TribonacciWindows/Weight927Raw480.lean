/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 480

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart480 : Interval rawTest 480 8 := by decide +kernel

private theorem rawPart488 : Interval rawTest 488 8 := by decide +kernel

private theorem rawPart496 : Interval rawTest 496 8 := by decide +kernel

private theorem rawPart504 : Interval rawTest 504 8 := by decide +kernel

private theorem rawPart512 : Interval rawTest 512 8 := by decide +kernel

private theorem rawPart520 : Interval rawTest 520 8 := by decide +kernel

private theorem rawPart528 : Interval rawTest 528 8 := by decide +kernel

private theorem rawPart536 : Interval rawTest 536 8 := by decide +kernel

private theorem rawPart544 : Interval rawTest 544 8 := by decide +kernel

private theorem rawPart552 : Interval rawTest 552 8 := by decide +kernel

private theorem rawPart560 : Interval rawTest 560 8 := by decide +kernel

private theorem rawPart568 : Interval rawTest 568 8 := by decide +kernel

theorem rawGroup480 : Interval rawTest 480 96 :=
  (intervalJoin 480 48 48 (intervalJoin 480 24 24 (intervalJoin 480 8 16 rawPart480
    (intervalJoin 488 8 8 rawPart488 rawPart496)) (intervalJoin 504 8 16 rawPart504
    (intervalJoin 512 8 8 rawPart512 rawPart520))) (intervalJoin 528 24 24 (intervalJoin 528 8
    16 rawPart528 (intervalJoin 536 8 8 rawPart536 rawPart544)) (intervalJoin 552 8 16
    rawPart552 (intervalJoin 560 8 8 rawPart560 rawPart568))))

end Tribonacci.Shift927
