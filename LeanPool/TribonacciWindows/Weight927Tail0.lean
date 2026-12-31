/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Live states for shift 927 starting at 0

Check access words and recovery from distinguishing tests for these states.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem tailPart0 : Interval tailTest 0 8 := by decide +kernel

private theorem tailPart8 : Interval tailTest 8 8 := by decide +kernel

private theorem tailPart16 : Interval tailTest 16 8 := by decide +kernel

private theorem tailPart24 : Interval tailTest 24 8 := by decide +kernel

private theorem tailPart32 : Interval tailTest 32 8 := by decide +kernel

private theorem tailPart40 : Interval tailTest 40 8 := by decide +kernel

private theorem tailPart48 : Interval tailTest 48 8 := by decide +kernel

private theorem tailPart56 : Interval tailTest 56 8 := by decide +kernel

private theorem tailPart64 : Interval tailTest 64 8 := by decide +kernel

private theorem tailPart72 : Interval tailTest 72 8 := by decide +kernel

private theorem tailPart80 : Interval tailTest 80 8 := by decide +kernel

private theorem tailPart88 : Interval tailTest 88 8 := by decide +kernel

theorem tailGroup0 : Interval tailTest 0 96 :=
  (intervalJoin 0 48 48 (intervalJoin 0 24 24 (intervalJoin 0 8 16 tailPart0 (intervalJoin 8 8 8
    tailPart8 tailPart16)) (intervalJoin 24 8 16 tailPart24 (intervalJoin 32 8 8 tailPart32
    tailPart40))) (intervalJoin 48 24 24 (intervalJoin 48 8 16 tailPart48 (intervalJoin 56 8 8
    tailPart56 tailPart64)) (intervalJoin 72 8 16 tailPart72 (intervalJoin 80 8 8 tailPart80
    tailPart88))))

end Tribonacci.Shift927
