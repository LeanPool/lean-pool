/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1344

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1344 : Interval rawTest 1344 8 := by decide +kernel

private theorem rawPart1352 : Interval rawTest 1352 8 := by decide +kernel

private theorem rawPart1360 : Interval rawTest 1360 8 := by decide +kernel

private theorem rawPart1368 : Interval rawTest 1368 8 := by decide +kernel

private theorem rawPart1376 : Interval rawTest 1376 8 := by decide +kernel

private theorem rawPart1384 : Interval rawTest 1384 8 := by decide +kernel

private theorem rawPart1392 : Interval rawTest 1392 8 := by decide +kernel

private theorem rawPart1400 : Interval rawTest 1400 8 := by decide +kernel

private theorem rawPart1408 : Interval rawTest 1408 8 := by decide +kernel

private theorem rawPart1416 : Interval rawTest 1416 8 := by decide +kernel

private theorem rawPart1424 : Interval rawTest 1424 8 := by decide +kernel

private theorem rawPart1432 : Interval rawTest 1432 8 := by decide +kernel

theorem rawGroup1344 : Interval rawTest 1344 96 :=
  (intervalJoin 1344 48 48 (intervalJoin 1344 24 24 (intervalJoin 1344 8 16 rawPart1344
    (intervalJoin 1352 8 8 rawPart1352 rawPart1360)) (intervalJoin 1368 8 16 rawPart1368
    (intervalJoin 1376 8 8 rawPart1376 rawPart1384))) (intervalJoin 1392 24 24 (intervalJoin
    1392 8 16 rawPart1392 (intervalJoin 1400 8 8 rawPart1400 rawPart1408)) (intervalJoin 1416 8
    16 rawPart1416 (intervalJoin 1424 8 8 rawPart1424 rawPart1432))))

end Tribonacci.Shift927
