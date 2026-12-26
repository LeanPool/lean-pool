/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Logic.Function.Iterate
public import LeanPool.FibonacciShifts.Linear

/-!
# Exact state complexity of Fibonacci shifts

Five results cover the formula, the exceptional shifts, a linear representation,
the exact input domain and the substitution description of the Fibonacci word.
-/

@[expose] public section

namespace FibShift
open Nat

/-- Every valid padded input, including the empty word. On invalid words no condition is imposed. -/
def Generates {n : ℕ} (A : Machine n) (s : ℕ) : Prop :=
  ∀ w, OK w → ∃ q, run A w = some q ∧
    (A.output q = true ↔ (value w + s).zeckendorf.getLast? = some 2)

/-- The actual minimum over partial machines for each shift. -/
theorem exact_msd (s : ℕ) (hs : 2 ≤ s) :
    let k := s.greatestFib - 1
    let d := fib (k + 2) - 1 - s
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A s}
      (k + d.zeckendorf.getLast?.getD k) := by
  have aux {n : ℕ} (A : Machine n) : Computes A s ↔ Generates A s := by
    simp only [Computes, Generates, isWord]
  obtain ⟨⟨A, h⟩, e⟩ := conjecture_6_4 s hs
  refine ⟨⟨A, (aux A).mp h⟩, ?_⟩
  rintro n ⟨M, t⟩
  exact e M ((aux M).mpr t)

/-- The two small shifts, including the obstruction to extending the formula to 1. -/
theorem small_msd :
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A 0} 2 ∧
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A 1} 3 := by
  have transfer {s t : ℕ} (x : Exact s t) :
      IsLeast {n : ℕ | ∃ A : Machine n, Generates A s} t := by
    have aux {n : ℕ} (A : Machine n) : Computes A s ↔ Generates A s := by
      simp only [Computes, Generates, isWord]
    obtain ⟨⟨A, h⟩, e⟩ := x
    refine ⟨⟨A, (aux A).mp h⟩, ?_⟩
    rintro n ⟨M, t⟩
    exact e M ((aux M).mpr t)
  exact ⟨transfer shift_zero, transfer shift_one⟩

/-- A nonnegative ten-dimensional representation, including every leading-zero padding. -/
theorem fibonacci_regular :
    ∃ (M : Bool → Fin 10 → Fin 10 → ℕ) (v t : Fin 10 → ℕ),
      ∀ w, OK w → IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)}
        (∑ j, t j * act M v w j) := by
  refine ⟨digitM, startV, terminal, ?_⟩
  intro w hw
  have aux {n : ℕ} (A : Machine n) : Computes A (value w) ↔ Generates A (value w) := by
    simp only [Computes, Generates, isWord]
  obtain ⟨⟨A, h⟩, e⟩ := linear_exact w hw
  refine ⟨⟨A, (aux A).mp h⟩, ?_⟩
  rintro n ⟨M, t⟩
  exact e M ((aux M).mpr t)

/-- Requiring that every illegal word have undefined run leaves every minimum unchanged. -/
theorem exact_domain (s : ℕ) :
    ∃ n : ℕ, IsLeast {k : ℕ | ∃ A : Machine k, Generates A s} n ∧
      IsLeast {k : ℕ | ∃ A : Machine k, Generates A s ∧ ∀ w, ¬ OK w → run A w = none} n := by
  have liftStrict {i t : ℕ} (x : Exact i t)
      (u : ∃ A : Machine t, Computes A i ∧ Rejects A) :
      ∃ n : ℕ, IsLeast {k : ℕ | ∃ A : Machine k, Generates A i} n ∧
        IsLeast {k : ℕ | ∃ A : Machine k, Generates A i ∧ ∀ w, ¬ OK w → run A w = none} n := by
    have aux {k : ℕ} (A : Machine k) : Computes A i ↔ Generates A i := by
      simp only [Computes, Generates, isWord]
    obtain ⟨A, h, r⟩ := u
    have low : ∀ {k : ℕ}, ∀ M : Machine k, Generates M i → t ≤ k :=
      fun M y => x.2 M ((aux M).mpr y)
    exact ⟨t, ⟨⟨A, (aux A).mp h⟩, fun _ ⟨M, y⟩ => low M y⟩,
      ⟨⟨A, (aux A).mp h, r⟩, fun _ ⟨M, y, _⟩ => low M y⟩⟩
  cases s with
  | zero => exact liftStrict shift_zero strict_zero
  | succ m =>
    have u := upper_orbit_strict m
    by_cases hm : 1 ≤ m
    · exact liftStrict (minimum_orbit m hm) u
    · have h : m = 0 := by omega
      subst m
      have f : (cuts 0).card + 1 = 3 := by
        have t : orbit 1 = insert 1 (orbit (T 1)) := by rw [orbit]
        rw [cuts, zero_add, t, tone, orbit]; decide
      rw [f] at u
      exact liftStrict shift_one u

/-- Apply the substitution 0 ↦ 01 and 1 ↦ 0 to each digit. -/
def expandFib (w : Word) : Word :=
  w.flatMap (fun b => if b then [false] else [false, true])

/-- Iterate the substitution starting with the single symbol zero. -/
def fibPrefix (r : ℕ) : Word := (expandFib^[r]) [false]

lemma prefixStep (r : ℕ) : fibPrefix (r + 1) = expandFib (fibPrefix r) :=
  Function.iterate_succ_apply' _ _ _

lemma prefixPlus (r : ℕ) : fibPrefix (r + 2) = fibPrefix (r + 1) ++ fibPrefix r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [prefixStep (r + 2)]
    conv_lhs => rw [ih]
    refine Eq.trans ?_ (congrArg₂ (· ++ ·) (prefixStep (r + 1)).symm (prefixStep r).symm)
    simp [expandFib]

lemma highDigit (r i : ℕ) (h : i < fib (r + 2)) :
    ((i + fib (r + 3)).zeckendorf.getLast? = some 2) ↔
      i.zeckendorf.getLast? = some 2 := by
  obtain ⟨w, hw, l, e⟩ := repr r i h
  have h' := extend w [false, true] hw (by simp [OK, last]) rfl
  have j : value (w ++ [false, true]) = i + fib (r + 3) := by
    simp only [value, high, l, show ev 2 w = _ from e, ev, digit, Bool.false_eq_true,
      ite_false, ite_true, zero_mul, one_mul, zero_add, add_zero]
    rw [show 2 + r + 1 = r + 3 by omega]
  rw [← isWord, ← isWord, ← j, read_end _ h', ← e, read_end _ hw]
  cases w <;> rfl

/-- Every finite iterate of 0 → 01, 1 → 0 agrees with the digit definition. -/
theorem morphic_word (r : ℕ) :
    (fibPrefix r).length = fib (r + 2) ∧
    ∀ i : ℕ, i < fib (r + 2) →
      (fibPrefix r)[i]? = some (decide (i.zeckendorf.getLast? = some 2)) := by
  have z : zeckendorf 0 = [] := convert [] trivial
  have o : zeckendorf 1 = [2] := convert [true] (by simp [OK, last])
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 =>
      refine ⟨rfl, fun i hi => ?_⟩
      have t : i = 0 := by change i < 1 at hi; omega
      subst i; rw [z]; rfl
    | 1 =>
      refine ⟨rfl, fun i hi => ?_⟩
      have t : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases t with rfl | rfl
      · rw [z]; rfl
      · rw [o]; rfl
    | r + 2 =>
      obtain ⟨ls, hs⟩ := ih (r + 1) (by omega)
      obtain ⟨lt, ht⟩ := ih r (by omega)
      rw [prefixPlus]
      constructor
      · rw [List.length_append, ls, lt, fib_add_two (n := r + 2), add_comm]
      intro i hi
      by_cases hn : i < (fibPrefix (r + 1)).length
      · rw [List.getElem?_append_left hn]
        exact hs i (ls ▸ hn)
      rw [List.getElem?_append_right (le_of_not_gt hn), ls]
      rw [ls] at hn
      rw [fib_add_two (n := r + 2)] at hi
      change i < fib (r + 2) + fib (r + 3) at hi
      change ¬ i < fib (r + 3) at hn
      have hi' : i - fib (r + 3) < fib (r + 2) := by omega
      rw [ht _ hi']
      have p := highDigit r _ hi'
      rw [Nat.sub_add_cancel (le_of_not_gt hn)] at p
      simp only [p]

end FibShift
