/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight504Data

/-!
# Window rows for shift 504 starting at 768

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift504
open Letter

private theorem rawPart768 : Interval rawTest 768 8 := by decide +kernel

private theorem rawPart776 : Interval rawTest 776 8 := by decide +kernel

private theorem rawPart784 : Interval rawTest 784 8 := by decide +kernel

private theorem rawPart792 : Interval rawTest 792 8 := by decide +kernel

private theorem rawPart800 : Interval rawTest 800 8 := by decide +kernel

private theorem rawPart808 : Interval rawTest 808 8 := by decide +kernel

private theorem rawPart816 : Interval rawTest 816 8 := by decide +kernel

private theorem rawPart824 : Interval rawTest 824 8 := by decide +kernel

private theorem rawPart832 : Interval rawTest 832 8 := by decide +kernel

private theorem rawPart840 : Interval rawTest 840 8 := by decide +kernel

private theorem rawPart848 : Interval rawTest 848 8 := by decide +kernel

private theorem rawPart856 : Interval rawTest 856 8 := by decide +kernel

theorem rawGroup768 : Interval rawTest 768 96 :=
  (intervalJoin 768 48 48 (intervalJoin 768 24 24 (intervalJoin 768 8 16 rawPart768
    (intervalJoin 776 8 8 rawPart776 rawPart784)) (intervalJoin 792 8 16 rawPart792
    (intervalJoin 800 8 8 rawPart800 rawPart808))) (intervalJoin 816 24 24 (intervalJoin 816 8
    16 rawPart816 (intervalJoin 824 8 8 rawPart824 rawPart832)) (intervalJoin 840 8 16
    rawPart840 (intervalJoin 848 8 8 rawPart848 rawPart856))))

end Tribonacci.Shift504
