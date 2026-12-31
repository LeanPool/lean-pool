/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight274Data

/-!
# Live states for shift 274 starting at 96

Check access words and recovery from distinguishing tests for these states.
-/

@[expose] public section
namespace Tribonacci.Shift274
open Letter

private theorem tailPart96 : Interval tailTest 96 8 := by decide +kernel

private theorem tailPart104 : Interval tailTest 104 2 := by decide +kernel

theorem tailGroup96 : Interval tailTest 96 10 :=
  (intervalJoin 96 8 2 tailPart96 tailPart104)

end Tribonacci.Shift274
