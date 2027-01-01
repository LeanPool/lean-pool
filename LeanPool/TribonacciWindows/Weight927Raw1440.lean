/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1440

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1440 : Interval rawTest 1440 8 := by decide +kernel

private theorem rawPart1448 : Interval rawTest 1448 8 := by decide +kernel

private theorem rawPart1456 : Interval rawTest 1456 8 := by decide +kernel

private theorem rawPart1464 : Interval rawTest 1464 8 := by decide +kernel

private theorem rawPart1472 : Interval rawTest 1472 8 := by decide +kernel

private theorem rawPart1480 : Interval rawTest 1480 8 := by decide +kernel

private theorem rawPart1488 : Interval rawTest 1488 8 := by decide +kernel

private theorem rawPart1496 : Interval rawTest 1496 8 := by decide +kernel

private theorem rawPart1504 : Interval rawTest 1504 8 := by decide +kernel

private theorem rawPart1512 : Interval rawTest 1512 8 := by decide +kernel

private theorem rawPart1520 : Interval rawTest 1520 8 := by decide +kernel

private theorem rawPart1528 : Interval rawTest 1528 8 := by decide +kernel

theorem rawGroup1440 : Interval rawTest 1440 96 :=
  (intervalJoin 1440 48 48 (intervalJoin 1440 24 24 (intervalJoin 1440 8 16 rawPart1440
    (intervalJoin 1448 8 8 rawPart1448 rawPart1456)) (intervalJoin 1464 8 16 rawPart1464
    (intervalJoin 1472 8 8 rawPart1472 rawPart1480))) (intervalJoin 1488 24 24 (intervalJoin
    1488 8 16 rawPart1488 (intervalJoin 1496 8 8 rawPart1496 rawPart1504)) (intervalJoin 1512 8
    16 rawPart1512 (intervalJoin 1520 8 8 rawPart1520 rawPart1528))))

end Tribonacci.Shift927
