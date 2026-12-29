/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight504Data

/-!
# Window rows for shift 504 starting at 576

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift504
open Letter

private theorem rawPart576 : Interval rawTest 576 8 := by decide +kernel

private theorem rawPart584 : Interval rawTest 584 8 := by decide +kernel

private theorem rawPart592 : Interval rawTest 592 8 := by decide +kernel

private theorem rawPart600 : Interval rawTest 600 8 := by decide +kernel

private theorem rawPart608 : Interval rawTest 608 8 := by decide +kernel

private theorem rawPart616 : Interval rawTest 616 8 := by decide +kernel

private theorem rawPart624 : Interval rawTest 624 8 := by decide +kernel

private theorem rawPart632 : Interval rawTest 632 8 := by decide +kernel

private theorem rawPart640 : Interval rawTest 640 8 := by decide +kernel

private theorem rawPart648 : Interval rawTest 648 8 := by decide +kernel

private theorem rawPart656 : Interval rawTest 656 8 := by decide +kernel

private theorem rawPart664 : Interval rawTest 664 8 := by decide +kernel

theorem rawGroup576 : Interval rawTest 576 96 :=
  (intervalJoin 576 48 48 (intervalJoin 576 24 24 (intervalJoin 576 8 16 rawPart576
    (intervalJoin 584 8 8 rawPart584 rawPart592)) (intervalJoin 600 8 16 rawPart600
    (intervalJoin 608 8 8 rawPart608 rawPart616))) (intervalJoin 624 24 24 (intervalJoin 624 8
    16 rawPart624 (intervalJoin 632 8 8 rawPart632 rawPart640)) (intervalJoin 648 8 16
    rawPart648 (intervalJoin 656 8 8 rawPart656 rawPart664))))

end Tribonacci.Shift504
