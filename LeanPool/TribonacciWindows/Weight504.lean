/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight504Raw0
public import LeanPool.TribonacciWindows.Weight504Raw96
public import LeanPool.TribonacciWindows.Weight504Raw192
public import LeanPool.TribonacciWindows.Weight504Raw288
public import LeanPool.TribonacciWindows.Weight504Raw384
public import LeanPool.TribonacciWindows.Weight504Raw480
public import LeanPool.TribonacciWindows.Weight504Raw576
public import LeanPool.TribonacciWindows.Weight504Raw672
public import LeanPool.TribonacciWindows.Weight504Raw768
public import LeanPool.TribonacciWindows.Weight504Raw864
public import LeanPool.TribonacciWindows.Weight504Raw960
public import LeanPool.TribonacciWindows.Weight504Tail0
public import LeanPool.TribonacciWindows.Weight504Tail96

/-!
# Tribonacci shift 504

Join the kernel-checked intervals for the window and reachability tables.
The resulting machine has the least possible number of live states.
-/

@[expose] public section
namespace Tribonacci.Shift504
open Letter

private theorem consistent : Consistent data 504 :=
  consistentOfRows data (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (intervalAll (Q := RowOK data 504) (intervalJoin 0 480 531 (intervalJoin 0 192 288
      (intervalJoin 0 96 96 rawGroup0 rawGroup96) (intervalJoin 192 96 192 rawGroup192
      (intervalJoin 288 96 96 rawGroup288 rawGroup384))) (intervalJoin 480 288 243 (intervalJoin
      480 96 192 rawGroup480 (intervalJoin 576 96 96 rawGroup576 rawGroup672)) (intervalJoin 768
      96 147 rawGroup768 (intervalJoin 864 96 51 rawGroup864 rawGroup960)))))

private theorem tail_all (q : Option (Fin 150)) : tailOK q := by
  cases q with
  | none => decide +kernel
  | some i => exact intervalAll (Q := fun t => tailOK (some t)) (intervalJoin 0 96 54 tailGroup0
    tailGroup96) i

/-- Shift 504 requires exactly 150 live states, excluding the undefined state. -/
theorem exact_count : Exact 504 150 := by
  apply optimal machine (data.correct consistent) access tests
  · exact fun q => (tail_all q).1
  · exact Function.LeftInverse.injective (fun q => (tail_all q).2)

end Tribonacci.Shift504
