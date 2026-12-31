/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight274Raw0
public import LeanPool.TribonacciWindows.Weight274Raw96
public import LeanPool.TribonacciWindows.Weight274Raw192
public import LeanPool.TribonacciWindows.Weight274Raw288
public import LeanPool.TribonacciWindows.Weight274Raw384
public import LeanPool.TribonacciWindows.Weight274Raw480
public import LeanPool.TribonacciWindows.Weight274Tail0
public import LeanPool.TribonacciWindows.Weight274Tail96

/-!
# Tribonacci shift 274

Join the kernel-checked intervals for the window and reachability tables.
The resulting machine has the least possible number of live states.
-/

@[expose] public section
namespace Tribonacci.Shift274
open Letter

private theorem consistent : Consistent data 274 :=
  consistentOfRows data (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (intervalAll (Q := RowOK data 274) (intervalJoin 0 288 263 (intervalJoin 0 96 192 rawGroup0
      (intervalJoin 96 96 96 rawGroup96 rawGroup192)) (intervalJoin 288 96 167 rawGroup288
      (intervalJoin 384 96 71 rawGroup384 rawGroup480))))

private theorem tail_all (q : Option (Fin 106)) : tailOK q := by
  cases q with
  | none => decide +kernel
  | some i => exact intervalAll (Q := fun t => tailOK (some t)) (intervalJoin 0 96 10 tailGroup0
    tailGroup96) i

/-- Shift 274 requires exactly 106 live states, excluding the undefined state. -/
theorem exact_count : Exact 274 106 := by
  apply optimal machine (data.correct consistent) access tests
  · exact fun q => (tail_all q).1
  · exact Function.LeftInverse.injective (fun q => (tail_all q).2)

end Tribonacci.Shift274
