/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Window rows for shift 927 starting at 864

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem rawPart864 : Interval rawTest 864 8 := by decide +kernel

private theorem rawPart872 : Interval rawTest 872 8 := by decide +kernel

private theorem rawPart880 : Interval rawTest 880 8 := by decide +kernel

private theorem rawPart888 : Interval rawTest 888 8 := by decide +kernel

private theorem rawPart896 : Interval rawTest 896 8 := by decide +kernel

private theorem rawPart904 : Interval rawTest 904 8 := by decide +kernel

private theorem rawPart912 : Interval rawTest 912 8 := by decide +kernel

private theorem rawPart920 : Interval rawTest 920 8 := by decide +kernel

private theorem rawPart928 : Interval rawTest 928 8 := by decide +kernel

private theorem rawPart936 : Interval rawTest 936 8 := by decide +kernel

private theorem rawPart944 : Interval rawTest 944 8 := by decide +kernel

private theorem rawPart952 : Interval rawTest 952 8 := by decide +kernel

theorem rawGroup864 : Interval rawTest 864 96 :=
  (intervalJoin 864 48 48 (intervalJoin 864 24 24 (intervalJoin 864 8 16 rawPart864
    (intervalJoin 872 8 8 rawPart872 rawPart880)) (intervalJoin 888 8 16 rawPart888
    (intervalJoin 896 8 8 rawPart896 rawPart904))) (intervalJoin 912 24 24 (intervalJoin 912 8
    16 rawPart912 (intervalJoin 920 8 8 rawPart920 rawPart928)) (intervalJoin 936 8 16
    rawPart936 (intervalJoin 944 8 8 rawPart944 rawPart952))))

end Tribonacci.Shift927
