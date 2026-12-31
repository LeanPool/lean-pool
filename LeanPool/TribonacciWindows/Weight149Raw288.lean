/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight149Data

/-!
# Window rows for shift 149 starting at 288

Check outputs, first letters, transitions and consistency of all child windows.
-/

@[expose] public section
namespace Tribonacci.Shift149
open Letter

private theorem rawPart288 : Interval rawTest 288 8 := by decide +kernel

private theorem rawPart296 : Interval rawTest 296 5 := by decide +kernel

theorem rawGroup288 : Interval rawTest 288 13 :=
  (intervalJoin 288 8 5 rawPart288 rawPart296)

end Tribonacci.Shift149
