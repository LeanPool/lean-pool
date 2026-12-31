/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1632

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1632 : Interval rawTest 1632 8 := by decide +kernel

private theorem rawPart1640 : Interval rawTest 1640 8 := by decide +kernel

private theorem rawPart1648 : Interval rawTest 1648 8 := by decide +kernel

private theorem rawPart1656 : Interval rawTest 1656 8 := by decide +kernel

private theorem rawPart1664 : Interval rawTest 1664 8 := by decide +kernel

private theorem rawPart1672 : Interval rawTest 1672 8 := by decide +kernel

private theorem rawPart1680 : Interval rawTest 1680 8 := by decide +kernel

private theorem rawPart1688 : Interval rawTest 1688 8 := by decide +kernel

private theorem rawPart1696 : Interval rawTest 1696 8 := by decide +kernel

private theorem rawPart1704 : Interval rawTest 1704 8 := by decide +kernel

private theorem rawPart1712 : Interval rawTest 1712 8 := by decide +kernel

private theorem rawPart1720 : Interval rawTest 1720 8 := by decide +kernel

theorem rawGroup1632 : Interval rawTest 1632 96 :=
  (intervalJoin 1632 48 48 (intervalJoin 1632 24 24 (intervalJoin 1632 8 16 rawPart1632
    (intervalJoin 1640 8 8 rawPart1640 rawPart1648)) (intervalJoin 1656 8 16 rawPart1656
    (intervalJoin 1664 8 8 rawPart1664 rawPart1672))) (intervalJoin 1680 24 24 (intervalJoin
    1680 8 16 rawPart1680 (intervalJoin 1688 8 8 rawPart1688 rawPart1696)) (intervalJoin 1704 8
    16 rawPart1704 (intervalJoin 1712 8 8 rawPart1712 rawPart1720))))

end Tribonacci.Shift927
