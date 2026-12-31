/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1728

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1728 : Interval rawTest 1728 8 := by decide +kernel

private theorem rawPart1736 : Interval rawTest 1736 8 := by decide +kernel

private theorem rawPart1744 : Interval rawTest 1744 8 := by decide +kernel

private theorem rawPart1752 : Interval rawTest 1752 8 := by decide +kernel

private theorem rawPart1760 : Interval rawTest 1760 8 := by decide +kernel

private theorem rawPart1768 : Interval rawTest 1768 8 := by decide +kernel

private theorem rawPart1776 : Interval rawTest 1776 8 := by decide +kernel

private theorem rawPart1784 : Interval rawTest 1784 8 := by decide +kernel

private theorem rawPart1792 : Interval rawTest 1792 8 := by decide +kernel

private theorem rawPart1800 : Interval rawTest 1800 8 := by decide +kernel

private theorem rawPart1808 : Interval rawTest 1808 8 := by decide +kernel

private theorem rawPart1816 : Interval rawTest 1816 8 := by decide +kernel

theorem rawGroup1728 : Interval rawTest 1728 96 :=
  (intervalJoin 1728 48 48 (intervalJoin 1728 24 24 (intervalJoin 1728 8 16 rawPart1728
    (intervalJoin 1736 8 8 rawPart1736 rawPart1744)) (intervalJoin 1752 8 16 rawPart1752
    (intervalJoin 1760 8 8 rawPart1760 rawPart1768))) (intervalJoin 1776 24 24 (intervalJoin
    1776 8 16 rawPart1776 (intervalJoin 1784 8 8 rawPart1784 rawPart1792)) (intervalJoin 1800 8
    16 rawPart1800 (intervalJoin 1808 8 8 rawPart1808 rawPart1816))))

end Tribonacci.Shift927
