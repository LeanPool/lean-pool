/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Solution
meta import LeanPoolLinters.Challenge

/-!
# Five statements on Fibonacci shifts

The two files in this pair differ only in the proof terms. The common dependency contains
the definitions of legal words, machines and runs as well as the five original proofs.
-/

challenge_pair

open Nat FibShift

public theorem problem_exact_msd :
    ∀ (s : ℕ) (_hs : 2 ≤ s),
    let k := s.greatestFib - 1
    let d := fib (k + 2) - 1 - s
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A s}
      (k + d.zeckendorf.getLast?.getD k) :=
  FibShift.exact_msd

public theorem problem_small_msd :
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A 0} 2 ∧
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A 1} 3 :=
  FibShift.small_msd

public theorem problem_fibonacci_regular :
    ∃ (M : Bool → Fin 10 → Fin 10 → ℕ) (v t : Fin 10 → ℕ),
      ∀ w, OK w → IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)}
        (∑ j, t j * act M v w j) :=
  FibShift.fibonacci_regular

public theorem problem_exact_domain :
    ∀ (s : ℕ),
    ∃ n : ℕ, IsLeast {k : ℕ | ∃ A : Machine k, Generates A s} n ∧
      IsLeast {k : ℕ | ∃ A : Machine k, Generates A s ∧ ∀ w, ¬ OK w → run A w = none} n :=
  FibShift.exact_domain

public theorem problem_morphic_word :
    ∀ (r : ℕ),
    (fibPrefix r).length = fib (r + 2) ∧
    ∀ i : ℕ, i < fib (r + 2) →
      (fibPrefix r)[i]? = some (decide (i.zeckendorf.getLast? = some 2)) :=
  FibShift.morphic_word
