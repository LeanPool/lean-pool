/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 384

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart384 : Interval rawTest 384 8 := by decide +kernel

private theorem rawPart392 : Interval rawTest 392 8 := by decide +kernel

private theorem rawPart400 : Interval rawTest 400 8 := by decide +kernel

private theorem rawPart408 : Interval rawTest 408 8 := by decide +kernel

private theorem rawPart416 : Interval rawTest 416 8 := by decide +kernel

private theorem rawPart424 : Interval rawTest 424 8 := by decide +kernel

private theorem rawPart432 : Interval rawTest 432 8 := by decide +kernel

private theorem rawPart440 : Interval rawTest 440 8 := by decide +kernel

private theorem rawPart448 : Interval rawTest 448 8 := by decide +kernel

private theorem rawPart456 : Interval rawTest 456 8 := by decide +kernel

private theorem rawPart464 : Interval rawTest 464 8 := by decide +kernel

private theorem rawPart472 : Interval rawTest 472 8 := by decide +kernel

theorem rawGroup384 : Interval rawTest 384 96 :=
  (intervalJoin 384 48 48 (intervalJoin 384 24 24 (intervalJoin 384 8 16 rawPart384
    (intervalJoin 392 8 8 rawPart392 rawPart400)) (intervalJoin 408 8 16 rawPart408
    (intervalJoin 416 8 8 rawPart416 rawPart424))) (intervalJoin 432 24 24 (intervalJoin 432 8
    16 rawPart432 (intervalJoin 440 8 8 rawPart440 rawPart448)) (intervalJoin 456 8 16
    rawPart456 (intervalJoin 464 8 8 rawPart464 rawPart472))))

end Tribonacci.Shift927
