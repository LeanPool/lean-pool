/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WB
public import Mathlib.Tactic.Linarith

/-! # Field-operation budget for the C200 outer linear solve
One equality-to-zero, +, -, *, or / in the field is one unit. The reference
charges every coordinate of every materialized row, even if its coefficient
is zero; container traversal, indexing and finite-field bit costs are separate. -/

@[expose] public section

namespace C200.Coding.Resource
variable {F : Type*} [Field F] [DecidableEq F]

/-- Earliest true predicate result paired with the actual number of tests run. -/
def findMeter {A : Type*} (test : A → Bool) : List A → Option A × ℕ
  | [] => (none, 0)
  | a :: l => if test a then (some a, 1) else
    let z := findMeter test l
    (z.1, z.2 + 1)

theorem findMeter_value {A : Type*} (test : A → Bool) (l : List A) :
    (findMeter test l).1 = l.find? test := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : test a <;> simp [findMeter, h, ih]

theorem findMeter_cost {A : Type*} (test : A → Bool) (l : List A) :
    (findMeter test l).2 ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : test a <;> simp [findMeter, h]; omega

/-- Native dense solve, instrumented using the pivot scan and the actual
arithmetic loop widths. At a pivot with j remaining columns each row uses one
division and 2(j+1) multiply/subtract operations including its new RHS.
Back substitution uses at most 2j+2 field operations. Dropping a zero column
does no field arithmetic. -/
def solveMeter : {n : ℕ} → List (Row F n) → Vector F n × ℕ
  | 0, _ => (#v[], 0)
  | j + 1, rs =>
    let (pick, tests) := findMeter (fun p => decide (p.coef[0] ≠ 0)) rs
    match pick with
    | none =>
      let (x, tailCost) := solveMeter (rs.map drop)
      (prepend 0 x, tests + tailCost)
    | some p =>
      let (x, tailCost) := solveMeter (rs.map (reduce p))
      (prepend ((p.rhs - dot (tail p.coef) x) / p.coef[0]) x,
       tests + rs.length * (2 * (j + 1) + 1) + (2 * j + 2) + tailCost)

/-- Instrumentation preserves the actual finite-field answer. -/
theorem solveMeter_value {n : ℕ} (rs : List (Row F n)) :
    (solveMeter rs).1 = solve rs := by
  induction n with
  | zero => rfl
  | succ j ih =>
    simp only [solveMeter, solve, findMeter_value]
    cases rs.find? (fun p => decide (p.coef[0] ≠ 0)) <;> simp [ih]

/-- At most a quadratic number of field operations per input row for n
unknowns, independently of singular pivots and the received error vector. -/
theorem solveMeter_bound {n : ℕ} (rs : List (Row F n)) :
    (solveMeter rs).2 ≤ 2 * (rs.length + 1) * n * (n + 1) := by
  induction n with
  | zero => simp [solveMeter]
  | succ j ih =>
    have cost := findMeter_cost (fun (p : Row F (j + 1)) => decide (p.coef[0] ≠ 0)) rs
    simp only [solveMeter, findMeter_value]
    cases h : rs.find? (fun p => decide (p.coef[0] ≠ 0)) with
    | none =>
      have rest := ih (rs.map drop)
      simp only [List.length_map] at rest
      nlinarith [Nat.zero_le (rs.length * j)]
    | some p =>
      have rest := ih (rs.map (reduce p))
      simp only [List.length_map] at rest
      nlinarith [Nat.zero_le (rs.length * j)]

/-- For a real received length-n word the solver needs at most this many
unit-cost field operations/tests, counting all its n equation rows. -/
theorem wbSolveMeter_bound {n : ℕ} (k t : ℕ) (a y : Fin n → F) :
    (solveMeter (wbRows k t a y)).2 ≤ 2 * (n + 1) * (k + t + t) * (k + t + t + 1) := by
  simpa [wbRows] using solveMeter_bound (wbRows k t a y)

end C200.Coding.Resource
