/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Live states for shift 927 starting at 192

Check access words and recovery from distinguishing tests for these states.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem tailPart192 : Interval tailTest 192 8 := by decide +kernel

theorem tailGroup192 : Interval tailTest 192 8 :=
  tailPart192

end Tribonacci.Shift927
