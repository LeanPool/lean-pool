/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight504Data

/-!
# Window rows for shift 504 starting at 96

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift504
open Letter

private theorem rawPart96 : Interval rawTest 96 8 := by decide +kernel

private theorem rawPart104 : Interval rawTest 104 8 := by decide +kernel

private theorem rawPart112 : Interval rawTest 112 8 := by decide +kernel

private theorem rawPart120 : Interval rawTest 120 8 := by decide +kernel

private theorem rawPart128 : Interval rawTest 128 8 := by decide +kernel

private theorem rawPart136 : Interval rawTest 136 8 := by decide +kernel

private theorem rawPart144 : Interval rawTest 144 8 := by decide +kernel

private theorem rawPart152 : Interval rawTest 152 8 := by decide +kernel

private theorem rawPart160 : Interval rawTest 160 8 := by decide +kernel

private theorem rawPart168 : Interval rawTest 168 8 := by decide +kernel

private theorem rawPart176 : Interval rawTest 176 8 := by decide +kernel

private theorem rawPart184 : Interval rawTest 184 8 := by decide +kernel

theorem rawGroup96 : Interval rawTest 96 96 :=
  (intervalJoin 96 48 48 (intervalJoin 96 24 24 (intervalJoin 96 8 16 rawPart96 (intervalJoin
    104 8 8 rawPart104 rawPart112)) (intervalJoin 120 8 16 rawPart120 (intervalJoin 128 8 8
    rawPart128 rawPart136))) (intervalJoin 144 24 24 (intervalJoin 144 8 16 rawPart144
    (intervalJoin 152 8 8 rawPart152 rawPart160)) (intervalJoin 168 8 16 rawPart168
    (intervalJoin 176 8 8 rawPart176 rawPart184))))

end Tribonacci.Shift504
