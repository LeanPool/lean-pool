/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1152

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1152 : Interval rawTest 1152 8 := by decide +kernel

private theorem rawPart1160 : Interval rawTest 1160 8 := by decide +kernel

private theorem rawPart1168 : Interval rawTest 1168 8 := by decide +kernel

private theorem rawPart1176 : Interval rawTest 1176 8 := by decide +kernel

private theorem rawPart1184 : Interval rawTest 1184 8 := by decide +kernel

private theorem rawPart1192 : Interval rawTest 1192 8 := by decide +kernel

private theorem rawPart1200 : Interval rawTest 1200 8 := by decide +kernel

private theorem rawPart1208 : Interval rawTest 1208 8 := by decide +kernel

private theorem rawPart1216 : Interval rawTest 1216 8 := by decide +kernel

private theorem rawPart1224 : Interval rawTest 1224 8 := by decide +kernel

private theorem rawPart1232 : Interval rawTest 1232 8 := by decide +kernel

private theorem rawPart1240 : Interval rawTest 1240 8 := by decide +kernel

theorem rawGroup1152 : Interval rawTest 1152 96 :=
  (intervalJoin 1152 48 48 (intervalJoin 1152 24 24 (intervalJoin 1152 8 16 rawPart1152
    (intervalJoin 1160 8 8 rawPart1160 rawPart1168)) (intervalJoin 1176 8 16 rawPart1176
    (intervalJoin 1184 8 8 rawPart1184 rawPart1192))) (intervalJoin 1200 24 24 (intervalJoin
    1200 8 16 rawPart1200 (intervalJoin 1208 8 8 rawPart1208 rawPart1216)) (intervalJoin 1224 8
    16 rawPart1224 (intervalJoin 1232 8 8 rawPart1232 rawPart1240))))

end Tribonacci.Shift927
