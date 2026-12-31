/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Weight927Raw0
public import LeanPool.TribonacciWindows.Weight927Raw96
public import LeanPool.TribonacciWindows.Weight927Raw192
public import LeanPool.TribonacciWindows.Weight927Raw288
public import LeanPool.TribonacciWindows.Weight927Raw384
public import LeanPool.TribonacciWindows.Weight927Raw480
public import LeanPool.TribonacciWindows.Weight927Raw576
public import LeanPool.TribonacciWindows.Weight927Raw672
public import LeanPool.TribonacciWindows.Weight927Raw768
public import LeanPool.TribonacciWindows.Weight927Raw864
public import LeanPool.TribonacciWindows.Weight927Raw960
public import LeanPool.TribonacciWindows.Weight927Raw1056
public import LeanPool.TribonacciWindows.Weight927Raw1152
public import LeanPool.TribonacciWindows.Weight927Raw1248
public import LeanPool.TribonacciWindows.Weight927Raw1344
public import LeanPool.TribonacciWindows.Weight927Raw1440
public import LeanPool.TribonacciWindows.Weight927Raw1536
public import LeanPool.TribonacciWindows.Weight927Raw1632
public import LeanPool.TribonacciWindows.Weight927Raw1728
public import LeanPool.TribonacciWindows.Weight927Raw1824
public import LeanPool.TribonacciWindows.Weight927Tail0
public import LeanPool.TribonacciWindows.Weight927Tail96
public import LeanPool.TribonacciWindows.Weight927Tail192

/-!
# Tribonacci shift 927

Join the kernel-checked intervals for the window and reachability tables.
The resulting machine has the least possible number of live states.
-/

@[expose] public section
namespace Tribonacci.Shift927
open Letter

private theorem consistent : Consistent data 927 :=
  consistentOfRows data (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (intervalAll (Q := RowOK data 927) (intervalJoin 0 960 897 (intervalJoin 0 480 480
      (intervalJoin 0 192 288 (intervalJoin 0 96 96 rawGroup0 rawGroup96) (intervalJoin 192 96
      192 rawGroup192 (intervalJoin 288 96 96 rawGroup288 rawGroup384))) (intervalJoin 480 192
      288 (intervalJoin 480 96 96 rawGroup480 rawGroup576) (intervalJoin 672 96 192 rawGroup672
      (intervalJoin 768 96 96 rawGroup768 rawGroup864)))) (intervalJoin 960 480 417
      (intervalJoin 960 192 288 (intervalJoin 960 96 96 rawGroup960 rawGroup1056) (intervalJoin
      1152 96 192 rawGroup1152 (intervalJoin 1248 96 96 rawGroup1248 rawGroup1344)))
      (intervalJoin 1440 192 225 (intervalJoin 1440 96 96 rawGroup1440 rawGroup1536)
      (intervalJoin 1632 96 129 rawGroup1632 (intervalJoin 1728 96 33 rawGroup1728
      rawGroup1824))))))

private theorem tail_all (q : Option (Fin 200)) : tailOK q := by
  cases q with
  | none => decide +kernel
  | some i => exact intervalAll (Q := fun t => tailOK (some t)) (intervalJoin 0 96 104
    tailGroup0 (intervalJoin 96 96 8 tailGroup96 tailGroup192)) i

/-- Shift 927 requires exactly 200 live states, excluding the undefined state. -/
theorem exact_count : Exact 927 200 := by
  apply optimal machine (data.correct consistent) access tests
  · exact fun q => (tail_all q).1
  · exact Function.LeftInverse.injective (fun q => (tail_all q).2)

end Tribonacci.Shift927
