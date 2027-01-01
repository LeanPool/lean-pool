/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.Shift0
public import LeanPool.TribonacciWindows.Shift1
public import LeanPool.TribonacciWindows.Shift2
public import LeanPool.TribonacciWindows.Shift3
public import LeanPool.TribonacciWindows.Shift4
public import LeanPool.TribonacciWindows.Shift5
public import LeanPool.TribonacciWindows.Shift6
public import LeanPool.TribonacciWindows.Shift7
public import LeanPool.TribonacciWindows.Shift8
public import LeanPool.TribonacciWindows.Shift9
public import LeanPool.TribonacciWindows.Shift10
public import LeanPool.TribonacciWindows.Shift11
public import LeanPool.TribonacciWindows.Shift12
public import LeanPool.TribonacciWindows.Shift13
public import LeanPool.TribonacciWindows.Shift14
public import LeanPool.TribonacciWindows.Shift15
public import LeanPool.TribonacciWindows.Shift16
public import LeanPool.TribonacciWindows.Shift17
public import LeanPool.TribonacciWindows.Shift18
public import LeanPool.TribonacciWindows.Shift19
public import LeanPool.TribonacciWindows.Shift20
public import LeanPool.TribonacciWindows.Shift21
public import LeanPool.TribonacciWindows.Shift22
public import LeanPool.TribonacciWindows.Shift23
public import LeanPool.TribonacciWindows.Shift24
public import LeanPool.TribonacciWindows.Shift25
public import LeanPool.TribonacciWindows.Shift26
public import LeanPool.TribonacciWindows.Shift27
public import LeanPool.TribonacciWindows.Shift28
public import LeanPool.TribonacciWindows.Shift29
public import LeanPool.TribonacciWindows.Shift30
public import LeanPool.TribonacciWindows.Shift31
public import LeanPool.TribonacciWindows.Shift32
import Mathlib.Tactic.FinCases

/-!
# Exact minima for the first 33 shifts

The counts come from the individual window certificates. Uniqueness of the
minimum lets us compare the values at shifts 13 and 14.
-/

namespace Tribonacci
open Letter

/-- The lengths of the substituted blocks are the standard Tribonacci digit weights. -/
public theorem numeral_weights : weight 0 = 1 ∧ weight 1 = 2 ∧ weight 2 = 4 ∧
    ∀ k, weight (k+3) = weight (k+2) + weight (k+1) + weight k := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro k
  simp [weight, block, subst]
  omega

/-- Exact state counts for all shifts from zero through thirty-two, on words of any length. -/
public theorem exact_first_33 (c : Fin 33) : Exact c.val (counts.getD c.val 0) := by
  fin_cases c
  · exact Shift0.exact_count
  · exact Shift1.exact_count
  · exact Shift2.exact_count
  · exact Shift3.exact_count
  · exact Shift4.exact_count
  · exact Shift5.exact_count
  · exact Shift6.exact_count
  · exact Shift7.exact_count
  · exact Shift8.exact_count
  · exact Shift9.exact_count
  · exact Shift10.exact_count
  · exact Shift11.exact_count
  · exact Shift12.exact_count
  · exact Shift13.exact_count
  · exact Shift14.exact_count
  · exact Shift15.exact_count
  · exact Shift16.exact_count
  · exact Shift17.exact_count
  · exact Shift18.exact_count
  · exact Shift19.exact_count
  · exact Shift20.exact_count
  · exact Shift21.exact_count
  · exact Shift22.exact_count
  · exact Shift23.exact_count
  · exact Shift24.exact_count
  · exact Shift25.exact_count
  · exact Shift26.exact_count
  · exact Shift27.exact_count
  · exact Shift28.exact_count
  · exact Shift29.exact_count
  · exact Shift30.exact_count
  · exact Shift31.exact_count
  · exact Shift32.exact_count

private theorem unique {c m n : Nat} (hm : Exact c m) (hn : Exact c n) : m = n := by
  obtain ⟨M, hM⟩ := hm.1
  obtain ⟨N, hN⟩ := hn.1
  exact le_antisymm (hm.2 _ N hN) (hn.2 _ M hM)

/-- Every minimal machine for shift fourteen has fewer states than one for shift thirteen. -/
public theorem strict_drop {m n : Nat} (hm : Exact 13 m) (hn : Exact 14 n) : n < m := by
  have h13 := unique hm Shift13.exact_count
  have h14 := unique hn Shift14.exact_count
  omega

end Tribonacci
