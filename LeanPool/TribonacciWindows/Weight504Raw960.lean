/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight504Data

/-!
# Window rows for shift 504 starting at 960

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift504
open Letter

private theorem rawPart960 : Interval rawTest 960 8 := by decide +kernel

private theorem rawPart968 : Interval rawTest 968 8 := by decide +kernel

private theorem rawPart976 : Interval rawTest 976 8 := by decide +kernel

private theorem rawPart984 : Interval rawTest 984 8 := by decide +kernel

private theorem rawPart992 : Interval rawTest 992 8 := by decide +kernel

private theorem rawPart1000 : Interval rawTest 1000 8 := by decide +kernel

private theorem rawPart1008 : Interval rawTest 1008 3 := by decide +kernel

theorem rawGroup960 : Interval rawTest 960 51 :=
  (intervalJoin 960 24 27 (intervalJoin 960 8 16 rawPart960 (intervalJoin 968 8 8 rawPart968
    rawPart976)) (intervalJoin 984 16 11 (intervalJoin 984 8 8 rawPart984 rawPart992)
    (intervalJoin 1000 8 3 rawPart1000 rawPart1008)))

end Tribonacci.Shift504
