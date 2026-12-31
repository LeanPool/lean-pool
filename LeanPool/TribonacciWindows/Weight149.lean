/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight149Raw0
public import LeanPool.TribonacciWindows.Weight149Raw96
public import LeanPool.TribonacciWindows.Weight149Raw192
public import LeanPool.TribonacciWindows.Weight149Raw288
public import LeanPool.TribonacciWindows.Weight149Tail0

/-!
# Tribonacci shift 149

Join the kernel-checked intervals for the window and reachability tables.
The resulting machine has the least possible number of live states.
-/

@[expose] public section
namespace Tribonacci.Shift149
open Letter

private theorem consistent : Consistent data 149 :=
  consistentOfRows data (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (intervalAll (Q := RowOK data 149) (intervalJoin 0 192 109 (intervalJoin 0 96 96 rawGroup0
      rawGroup96) (intervalJoin 192 96 13 rawGroup192 rawGroup288)))

private theorem tail_all (q : Option (Fin 90)) : tailOK q := by
  cases q with
  | none => decide +kernel
  | some i => exact intervalAll (Q := fun t => tailOK (some t)) tailGroup0 i

/-- Shift 149 requires exactly 90 live states, excluding the undefined state. -/
theorem exact_count : Exact 149 90 := by
  apply optimal machine (data.correct consistent) access tests
  · exact fun q => (tail_all q).1
  · exact Function.LeftInverse.injective (fun q => (tail_all q).2)

end Tribonacci.Shift149
