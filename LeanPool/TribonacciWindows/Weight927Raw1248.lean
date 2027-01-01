/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 1248

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart1248 : Interval rawTest 1248 8 := by decide +kernel

private theorem rawPart1256 : Interval rawTest 1256 8 := by decide +kernel

private theorem rawPart1264 : Interval rawTest 1264 8 := by decide +kernel

private theorem rawPart1272 : Interval rawTest 1272 8 := by decide +kernel

private theorem rawPart1280 : Interval rawTest 1280 8 := by decide +kernel

private theorem rawPart1288 : Interval rawTest 1288 8 := by decide +kernel

private theorem rawPart1296 : Interval rawTest 1296 8 := by decide +kernel

private theorem rawPart1304 : Interval rawTest 1304 8 := by decide +kernel

private theorem rawPart1312 : Interval rawTest 1312 8 := by decide +kernel

private theorem rawPart1320 : Interval rawTest 1320 8 := by decide +kernel

private theorem rawPart1328 : Interval rawTest 1328 8 := by decide +kernel

private theorem rawPart1336 : Interval rawTest 1336 8 := by decide +kernel

theorem rawGroup1248 : Interval rawTest 1248 96 :=
  (intervalJoin 1248 48 48 (intervalJoin 1248 24 24 (intervalJoin 1248 8 16 rawPart1248
    (intervalJoin 1256 8 8 rawPart1256 rawPart1264)) (intervalJoin 1272 8 16 rawPart1272
    (intervalJoin 1280 8 8 rawPart1280 rawPart1288))) (intervalJoin 1296 24 24 (intervalJoin
    1296 8 16 rawPart1296 (intervalJoin 1304 8 8 rawPart1304 rawPart1312)) (intervalJoin 1320 8
    16 rawPart1320 (intervalJoin 1328 8 8 rawPart1328 rawPart1336))))

end Tribonacci.Shift927
