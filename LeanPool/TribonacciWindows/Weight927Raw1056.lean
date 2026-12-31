/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1056

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1056 : Interval rawTest 1056 8 := by decide +kernel

private theorem rawPart1064 : Interval rawTest 1064 8 := by decide +kernel

private theorem rawPart1072 : Interval rawTest 1072 8 := by decide +kernel

private theorem rawPart1080 : Interval rawTest 1080 8 := by decide +kernel

private theorem rawPart1088 : Interval rawTest 1088 8 := by decide +kernel

private theorem rawPart1096 : Interval rawTest 1096 8 := by decide +kernel

private theorem rawPart1104 : Interval rawTest 1104 8 := by decide +kernel

private theorem rawPart1112 : Interval rawTest 1112 8 := by decide +kernel

private theorem rawPart1120 : Interval rawTest 1120 8 := by decide +kernel

private theorem rawPart1128 : Interval rawTest 1128 8 := by decide +kernel

private theorem rawPart1136 : Interval rawTest 1136 8 := by decide +kernel

private theorem rawPart1144 : Interval rawTest 1144 8 := by decide +kernel

theorem rawGroup1056 : Interval rawTest 1056 96 :=
  (intervalJoin 1056 48 48 (intervalJoin 1056 24 24 (intervalJoin 1056 8 16 rawPart1056
    (intervalJoin 1064 8 8 rawPart1064 rawPart1072)) (intervalJoin 1080 8 16 rawPart1080
    (intervalJoin 1088 8 8 rawPart1088 rawPart1096))) (intervalJoin 1104 24 24 (intervalJoin
    1104 8 16 rawPart1104 (intervalJoin 1112 8 8 rawPart1112 rawPart1120)) (intervalJoin 1128 8
    16 rawPart1128 (intervalJoin 1136 8 8 rawPart1136 rawPart1144))))

end Tribonacci.Shift927
