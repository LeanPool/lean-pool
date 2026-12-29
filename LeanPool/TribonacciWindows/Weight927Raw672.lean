/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 672

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart672 : Interval rawTest 672 8 := by decide +kernel

private theorem rawPart680 : Interval rawTest 680 8 := by decide +kernel

private theorem rawPart688 : Interval rawTest 688 8 := by decide +kernel

private theorem rawPart696 : Interval rawTest 696 8 := by decide +kernel

private theorem rawPart704 : Interval rawTest 704 8 := by decide +kernel

private theorem rawPart712 : Interval rawTest 712 8 := by decide +kernel

private theorem rawPart720 : Interval rawTest 720 8 := by decide +kernel

private theorem rawPart728 : Interval rawTest 728 8 := by decide +kernel

private theorem rawPart736 : Interval rawTest 736 8 := by decide +kernel

private theorem rawPart744 : Interval rawTest 744 8 := by decide +kernel

private theorem rawPart752 : Interval rawTest 752 8 := by decide +kernel

private theorem rawPart760 : Interval rawTest 760 8 := by decide +kernel

theorem rawGroup672 : Interval rawTest 672 96 :=
  (intervalJoin 672 48 48 (intervalJoin 672 24 24 (intervalJoin 672 8 16 rawPart672
    (intervalJoin 680 8 8 rawPart680 rawPart688)) (intervalJoin 696 8 16 rawPart696
    (intervalJoin 704 8 8 rawPart704 rawPart712))) (intervalJoin 720 24 24 (intervalJoin 720 8
    16 rawPart720 (intervalJoin 728 8 8 rawPart728 rawPart736)) (intervalJoin 744 8 16
    rawPart744 (intervalJoin 752 8 8 rawPart752 rawPart760))))

end Tribonacci.Shift927
