/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight274Data

/-!
# Window rows for shift 274 starting at 0

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift274
open Letter

private theorem rawPart0 : Interval rawTest 0 8 := by decide +kernel

private theorem rawPart8 : Interval rawTest 8 8 := by decide +kernel

private theorem rawPart16 : Interval rawTest 16 8 := by decide +kernel

private theorem rawPart24 : Interval rawTest 24 8 := by decide +kernel

private theorem rawPart32 : Interval rawTest 32 8 := by decide +kernel

private theorem rawPart40 : Interval rawTest 40 8 := by decide +kernel

private theorem rawPart48 : Interval rawTest 48 8 := by decide +kernel

private theorem rawPart56 : Interval rawTest 56 8 := by decide +kernel

private theorem rawPart64 : Interval rawTest 64 8 := by decide +kernel

private theorem rawPart72 : Interval rawTest 72 8 := by decide +kernel

private theorem rawPart80 : Interval rawTest 80 8 := by decide +kernel

private theorem rawPart88 : Interval rawTest 88 8 := by decide +kernel

theorem rawGroup0 : Interval rawTest 0 96 :=
  (intervalJoin 0 48 48 (intervalJoin 0 24 24 (intervalJoin 0 8 16 rawPart0 (intervalJoin 8 8 8
    rawPart8 rawPart16)) (intervalJoin 24 8 16 rawPart24 (intervalJoin 32 8 8 rawPart32
    rawPart40))) (intervalJoin 48 24 24 (intervalJoin 48 8 16 rawPart48 (intervalJoin 56 8 8
    rawPart56 rawPart64)) (intervalJoin 72 8 16 rawPart72 (intervalJoin 80 8 8 rawPart80
    rawPart88))))

end Tribonacci.Shift274
