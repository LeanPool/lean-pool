/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Solution
public import LeanPool.FibonacciShifts.OverRing
public import LeanPool.FibonacciShifts.Aggregate
public import LeanPool.FibonacciShifts.SharpCount
meta import LeanPoolLinters.Challenge

/-!
# State counts, linear dimensions and distributions of Fibonacci shifts

The first five statements concern the machines and the Fibonacci word. Four give
linear dimensions over the natural numbers and rings. Nine describe whole blocks
and inclusive cutoffs. The last five concern commutative semirings. The two files
differ only in the proof terms.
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

public theorem problem_zero_minimal_dimension :
    IsLeast FibShift.ZeroExtension.Dimensions 9 :=
  FibShift.ZeroExtension.minimal_dimension

public theorem problem_legal_minimal_dimension :
    IsLeast FibShift.LegalSeries.Dimensions 6 :=
  FibShift.LegalSeries.minimal_dimension

public theorem problem_minimal_zero :
    ∀ (R : Type*) [CommRing R] [Nontrivial R],
    IsLeast (FibShift.Over.ZeroDimensions R) 9 :=
  FibShift.Over.minimal_zero

public theorem problem_minimal_legal :
    ∀ (R : Type*) [CommRing R] [Nontrivial R],
    IsLeast (FibShift.Over.LegalDimensions R) 6 :=
  FibShift.Over.minimal_legal

open Finset (Ico)
open FibShift.Distribution (states counts mass)

public theorem problem_bounds :
    ∀ (k s : ℕ) (_hk : 2 ≤ k) (_hs : s ∈ Ico (fib (k + 1)) (fib (k + 2))),
    k + 2 ≤ states s ∧ states s ≤ 2 * k :=
  FibShift.Distribution.bounds

public theorem problem_endpoints :
    ∀ (k : ℕ) (_hk : 2 ≤ k),
    (∃ s ∈ Ico (fib (k + 1)) (fib (k + 2)), states s = k + 2) ∧
    states (fib (k + 2) - 1) = 2 * k :=
  FibShift.Distribution.endpoints

public theorem problem_last_iff :
    ∀ (k s : ℕ) (_hk : 2 ≤ k) (_hs : s ∈ Ico (fib (k + 1)) (fib (k + 2))),
    states s = 2 * k ↔ s = fib (k + 2) - 1 :=
  FibShift.Distribution.last_iff

public theorem problem_tail :
    ∀ (k j : ℕ) (_hj : 2 ≤ j) (_le : j ≤ k),
    ((Ico (fib (k + 1)) (fib (k + 2))).filter (fun s => k + j ≤ states s)).card =
    fib (k - j + 2) :=
  FibShift.Distribution.tail

public theorem problem_frequency :
    ∀ (k j : ℕ) (_hj : 2 ≤ j) (_lt : j < k),
    ((Ico (fib (k + 1)) (fib (k + 2))).filter (fun s => states s = k + j)).card =
    fib (k - j) :=
  FibShift.Distribution.frequency

public theorem problem_total :
    ∀ (k : ℕ) (_hk : 2 ≤ k),
    (∑ s ∈ Ico (fib (k + 1)) (fib (k + 2)), states s) + 2 =
    (k + 2) * fib k + fib (k + 1) :=
  FibShift.Distribution.total

public theorem problem_all_prefixes :
    ∀ (X : ℕ) (_l : 2 ≤ X),
    let K := X.greatestFib - 1
    (X + 1 = fib (K + 2) ∧
      (∀ j, 2 ≤ j → j ≤ K → counts (X + 1) j + 2 = fib (K - j + 4)) ∧
      mass X + 2 * K + 1 = 2 * (X - 1) + fib (K + 3)) ∨
    (∃ z : Word, OK z ∧ z.length = K - 2 ∧ X + 2 + value z = fib (K + 2) ∧
      (∀ j, 2 ≤ j → j ≤ K → counts (X + 1) j + 3 + value (z.drop (j - 2)) = fib (K - j + 4)) ∧
      mass X + 3 * (K - 2) + ev 3 z + 5 =
        2 * (X - 1) + fib (K + 3) + 2 * (z.filter id).length) :=
  FibShift.Distribution.all_prefixes

public theorem problem_outside :
    ∀ (X j : ℕ) (_l : 2 ≤ X) (_hj : X.greatestFib - 1 < j),
    counts (X + 1) j = 0 :=
  FibShift.Distribution.outside

public theorem problem_cutoff_weights :
    ∀ (k h : ℕ) (_hk : 3 ≤ k),
    (∃ X ∈ Ico (fib (k + 1)) (fib (k + 2)), ∃ z : Word, OK z ∧ z.length = k - 2 ∧
        X + 2 + value z = fib (k + 2) ∧ (z.filter id).length = h) ↔ 2 * h + 2 ≤ k :=
  FibShift.Distribution.cutoff_weights

public theorem problem_zero_separated :
    ∀ (R : Type*) [CommSemiring R]
      (_sep : ∀ z : ℕ, ((z + 1 : ℕ) : R) ≠ (z : R)),
    IsLeast (FibShift.Over.ZeroDimensions R) 9 :=
  FibShift.Over.zero_separated

public theorem problem_legal_separated :
    ∀ (R : Type*) [CommSemiring R]
      (_sep : ∀ z : ℕ, ((z + 1 : ℕ) : R) ≠ (z : R)),
    IsLeast (FibShift.Over.LegalDimensions R) 6 :=
  FibShift.Over.legal_separated

public theorem problem_one_iff :
    ∀ (R : Type*) [CommSemiring R] [Nontrivial R],
    IsLeast (FibShift.Over.LegalDimensions R) 1 ↔ (3 : R) = 4 :=
  FibShift.Over.one_iff

public theorem problem_legal_two :
    ∀ (R : Type*) [CommSemiring R] [Nontrivial R]
      (_e : (4 : R) = 5) (_ne : (3 : R) ≠ 4),
    IsLeast (FibShift.Over.LegalDimensions R) 2 :=
  FibShift.Over.legal_two

public theorem problem_zero_low :
    ∀ (R : Type*) [CommSemiring R] [Nontrivial R]
      (_e : (4 : R) = 5),
    IsLeast (FibShift.Over.ZeroDimensions R) 2 :=
  FibShift.Over.zero_low
