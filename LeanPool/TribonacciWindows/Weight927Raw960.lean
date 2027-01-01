/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 960

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart960 : Interval rawTest 960 8 := by decide +kernel

private theorem rawPart968 : Interval rawTest 968 8 := by decide +kernel

private theorem rawPart976 : Interval rawTest 976 8 := by decide +kernel

private theorem rawPart984 : Interval rawTest 984 8 := by decide +kernel

private theorem rawPart992 : Interval rawTest 992 8 := by decide +kernel

private theorem rawPart1000 : Interval rawTest 1000 8 := by decide +kernel

private theorem rawPart1008 : Interval rawTest 1008 8 := by decide +kernel

private theorem rawPart1016 : Interval rawTest 1016 8 := by decide +kernel

private theorem rawPart1024 : Interval rawTest 1024 8 := by decide +kernel

private theorem rawPart1032 : Interval rawTest 1032 8 := by decide +kernel

private theorem rawPart1040 : Interval rawTest 1040 8 := by decide +kernel

private theorem rawPart1048 : Interval rawTest 1048 8 := by decide +kernel

theorem rawGroup960 : Interval rawTest 960 96 :=
  (intervalJoin 960 48 48 (intervalJoin 960 24 24 (intervalJoin 960 8 16 rawPart960
    (intervalJoin 968 8 8 rawPart968 rawPart976)) (intervalJoin 984 8 16 rawPart984
    (intervalJoin 992 8 8 rawPart992 rawPart1000))) (intervalJoin 1008 24 24 (intervalJoin 1008
    8 16 rawPart1008 (intervalJoin 1016 8 8 rawPart1016 rawPart1024)) (intervalJoin 1032 8 16
    rawPart1032 (intervalJoin 1040 8 8 rawPart1040 rawPart1048))))

end Tribonacci.Shift927
