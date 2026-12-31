/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight504Data

/-!
# Live states for shift 504 starting at 96

Check access words and recovery from distinguishing tests for these states.
-/

@[expose] public section
namespace Tribonacci.Shift504
open Letter

private theorem tailPart96 : Interval tailTest 96 8 := by decide +kernel

private theorem tailPart104 : Interval tailTest 104 8 := by decide +kernel

private theorem tailPart112 : Interval tailTest 112 8 := by decide +kernel

private theorem tailPart120 : Interval tailTest 120 8 := by decide +kernel

private theorem tailPart128 : Interval tailTest 128 8 := by decide +kernel

private theorem tailPart136 : Interval tailTest 136 8 := by decide +kernel

private theorem tailPart144 : Interval tailTest 144 6 := by decide +kernel

theorem tailGroup96 : Interval tailTest 96 54 :=
  (intervalJoin 96 24 30 (intervalJoin 96 8 16 tailPart96 (intervalJoin 104 8 8 tailPart104
    tailPart112)) (intervalJoin 120 16 14 (intervalJoin 120 8 8 tailPart120 tailPart128)
    (intervalJoin 136 8 6 tailPart136 tailPart144)))

end Tribonacci.Shift504
