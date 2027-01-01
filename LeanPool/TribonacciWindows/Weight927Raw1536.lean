/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1536

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1536 : Interval rawTest 1536 8 := by decide +kernel

private theorem rawPart1544 : Interval rawTest 1544 8 := by decide +kernel

private theorem rawPart1552 : Interval rawTest 1552 8 := by decide +kernel

private theorem rawPart1560 : Interval rawTest 1560 8 := by decide +kernel

private theorem rawPart1568 : Interval rawTest 1568 8 := by decide +kernel

private theorem rawPart1576 : Interval rawTest 1576 8 := by decide +kernel

private theorem rawPart1584 : Interval rawTest 1584 8 := by decide +kernel

private theorem rawPart1592 : Interval rawTest 1592 8 := by decide +kernel

private theorem rawPart1600 : Interval rawTest 1600 8 := by decide +kernel

private theorem rawPart1608 : Interval rawTest 1608 8 := by decide +kernel

private theorem rawPart1616 : Interval rawTest 1616 8 := by decide +kernel

private theorem rawPart1624 : Interval rawTest 1624 8 := by decide +kernel

theorem rawGroup1536 : Interval rawTest 1536 96 :=
  (intervalJoin 1536 48 48 (intervalJoin 1536 24 24 (intervalJoin 1536 8 16 rawPart1536
    (intervalJoin 1544 8 8 rawPart1544 rawPart1552)) (intervalJoin 1560 8 16 rawPart1560
    (intervalJoin 1568 8 8 rawPart1568 rawPart1576))) (intervalJoin 1584 24 24 (intervalJoin
    1584 8 16 rawPart1584 (intervalJoin 1592 8 8 rawPart1592 rawPart1600)) (intervalJoin 1608 8
    16 rawPart1608 (intervalJoin 1616 8 8 rawPart1616 rawPart1624))))

end Tribonacci.Shift927
