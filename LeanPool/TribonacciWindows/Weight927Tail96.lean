/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Data

/-!
# Live states for shift 927 starting at 96

Check access words and recovery from distinguishing tests for these states.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem tailPart96 : Interval tailTest 96 8 := by decide +kernel

private theorem tailPart104 : Interval tailTest 104 8 := by decide +kernel

private theorem tailPart112 : Interval tailTest 112 8 := by decide +kernel

private theorem tailPart120 : Interval tailTest 120 8 := by decide +kernel

private theorem tailPart128 : Interval tailTest 128 8 := by decide +kernel

private theorem tailPart136 : Interval tailTest 136 8 := by decide +kernel

private theorem tailPart144 : Interval tailTest 144 8 := by decide +kernel

private theorem tailPart152 : Interval tailTest 152 8 := by decide +kernel

private theorem tailPart160 : Interval tailTest 160 8 := by decide +kernel

private theorem tailPart168 : Interval tailTest 168 8 := by decide +kernel

private theorem tailPart176 : Interval tailTest 176 8 := by decide +kernel

private theorem tailPart184 : Interval tailTest 184 8 := by decide +kernel

theorem tailGroup96 : Interval tailTest 96 96 :=
  (intervalJoin 96 48 48 (intervalJoin 96 24 24 (intervalJoin 96 8 16 tailPart96 (intervalJoin
    104 8 8 tailPart104 tailPart112)) (intervalJoin 120 8 16 tailPart120 (intervalJoin 128 8 8
    tailPart128 tailPart136))) (intervalJoin 144 24 24 (intervalJoin 144 8 16 tailPart144
    (intervalJoin 152 8 8 tailPart152 tailPart160)) (intervalJoin 168 8 16 tailPart168
    (intervalJoin 176 8 8 tailPart176 tailPart184))))

end Tribonacci.Shift927
