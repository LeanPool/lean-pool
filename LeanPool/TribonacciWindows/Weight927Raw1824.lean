/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1824

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1824 : Interval rawTest 1824 8 := by decide +kernel

private theorem rawPart1832 : Interval rawTest 1832 8 := by decide +kernel

private theorem rawPart1840 : Interval rawTest 1840 8 := by decide +kernel

private theorem rawPart1848 : Interval rawTest 1848 8 := by decide +kernel

private theorem rawPart1856 : Interval rawTest 1856 1 := by decide +kernel

theorem rawGroup1824 : Interval rawTest 1824 33 :=
  (intervalJoin 1824 16 17 (intervalJoin 1824 8 8 rawPart1824 rawPart1832) (intervalJoin 1840 8
    9 rawPart1840 (intervalJoin 1848 8 1 rawPart1848 rawPart1856)))

end Tribonacci.Shift927
