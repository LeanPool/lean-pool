/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.FirstCounts
public import LeanPool.TribonacciWindows.Shift33
public import LeanPool.TribonacciWindows.Shift34
public import LeanPool.TribonacciWindows.Shift43
public import LeanPool.TribonacciWindows.Shift44
public import LeanPool.TribonacciWindows.Shift45
public import LeanPool.TribonacciWindows.Shift80
public import LeanPool.TribonacciWindows.Shift81
public import LeanPool.TribonacciWindows.Shift82
public import LeanPool.TribonacciWindows.TotalShift
public import LeanPool.TribonacciWindows.Weight149
public import LeanPool.TribonacciWindows.Weight274
public import LeanPool.TribonacciWindows.Weight504
public import LeanPool.TribonacciWindows.Weight927
meta import LeanPoolLinters.Challenge

/-!
# Exact live-state counts for 45 Tribonacci shifts

The first three statements concern digit weights, shifts from 0 through 32 and
the drop from shift 13 to shift 14. Twelve more shifts use the same machine model.
The inputs range over all finite binary words, including invalid and padded words.
The last two statements count all states when rejection is a fourth output.
They give a general conversion and the resulting minima for six of the same shifts.
-/

challenge_pair

open Tribonacci

public theorem problem_numeral_weights :
    weight 0 = 1 ∧ weight 1 = 2 ∧ weight 2 = 4 ∧
    ∀ k, weight (k+3) = weight (k+2) + weight (k+1) + weight k :=
  Tribonacci.numeral_weights

public theorem problem_exact_first_33 :
    ∀ (c : Fin 33), Exact c.val (counts.getD c.val 0) :=
  Tribonacci.exact_first_33

public theorem problem_strict_drop :
    ∀ {m n : Nat}, Exact 13 m → Exact 14 n → n < m :=
  Tribonacci.strict_drop

public theorem problem_shift33 :
    Exact 33 37 :=
  Tribonacci.Shift33.exact_count

public theorem problem_shift34 :
    Exact 34 44 :=
  Tribonacci.Shift34.exact_count

public theorem problem_shift43 :
    Exact 43 55 :=
  Tribonacci.Shift43.exact_count

public theorem problem_shift45 :
    Exact 45 55 :=
  Tribonacci.Shift45.exact_count

public theorem problem_shift80 :
    Exact 80 78 :=
  Tribonacci.Shift80.exact_count

public theorem problem_shift82 :
    Exact 82 60 :=
  Tribonacci.Shift82.exact_count

public theorem problem_shift44 :
    Exact 44 44 :=
  Tribonacci.Shift44.exact_count

public theorem problem_shift81 :
    Exact 81 65 :=
  Tribonacci.Shift81.exact_count

public theorem problem_shift149 :
    Exact 149 90 :=
  Tribonacci.Shift149.exact_count

public theorem problem_shift274 :
    Exact 274 106 :=
  Tribonacci.Shift274.exact_count

public theorem problem_shift504 :
    Exact 504 150 :=
  Tribonacci.Shift504.exact_count

public theorem problem_shift927 :
    Exact 927 200 :=
  Tribonacci.Shift927.exact_count

public theorem problem_complete :
    ∀ {s n : Nat}, Exact s n → ExactTotal s (n + 1) :=
  Tribonacci.Exact.complete

public theorem problem_six_total :
    ExactTotal 33 38 ∧ ExactTotal 34 45 ∧ ExactTotal 43 56 ∧
      ExactTotal 45 56 ∧ ExactTotal 80 79 ∧ ExactTotal 82 61 :=
  Tribonacci.six_total
