/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RS
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

/-! # Materialized finite-field elimination for C200's native outer decoder
The pivot is chosen by scanning actual received equations, never by trying messages
or error sets. Remaining rows are rebuilt as arrays rather than deferred closures. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- One affine equation in `n` unknown field elements. -/
structure Row (F : Type*) (n : ℕ) where
  /-- Coefficients in the order used by the dot product with the unknown vector. -/
  coef : Vector F n
  /-- The required value of the dot product for this equation. -/
  rhs : F

/-- Scalar product from actual finite vectors. -/
def dot {n : ℕ} (a x : Vector F n) : F := ∑ i : Fin n, a[i] * x[i]

/-- All listed equations hold for this vector. -/
def Solves {n : ℕ} (r : List (Row F n)) (x : Vector F n) : Prop :=
  ∀ a ∈ r, dot a.coef x = a.rhs

/-- Prepend the recovered variable, storing the whole new vector. -/
def prepend {n : ℕ} (v : F) (x : Vector F n) : Vector F (n + 1) :=
  Vector.ofFn (Fin.cases v (fun i => x[i]))

/-- Remaining coefficients after the first column. -/
def tail {n : ℕ} (x : Vector F (n + 1)) : Vector F n := Vector.ofFn fun i => x[i.succ]

omit [DecidableEq F] in
theorem dot_split {n : ℕ} (a x : Vector F (n + 1)) :
    dot a x = a[0] * x[0] + dot (tail a) (tail x) := by
  simp [dot, Fin.sum_univ_succ, tail]

omit [DecidableEq F] in
@[simp] theorem dot_prepend {n : ℕ} (a : Vector F (n + 1)) (v : F) (x : Vector F n) :
    dot a (prepend v x) = a[0] * v + dot (tail a) x := by
  simp [dot, Fin.sum_univ_succ, prepend, tail]

/-- Remove an unused zero column. -/
def drop {n : ℕ} (r : Row F (n + 1)) : Row F n := ⟨tail r.coef, r.rhs⟩

/-- Subtract the pivot multiple and remove the leading column; the scalar is
computed once per row. Eager vector materialization prevents repeated elimination. -/
def reduce {n : ℕ} (p r : Row F (n + 1)) : Row F n :=
  let c := r.coef[0] / p.coef[0]
  ⟨Vector.ofFn (fun i => r.coef[i.succ] - c * p.coef[i.succ]), r.rhs - c * p.rhs⟩

omit [DecidableEq F] in
theorem reduced_dot {n : ℕ} (p r : Row F (n + 1)) (x : Vector F n) :
    dot (reduce p r).coef x =
      dot (tail r.coef) x - (r.coef[0] / p.coef[0]) * dot (tail p.coef) x := by
  simp [dot, reduce, tail, Finset.mul_sum, ←Finset.sum_sub_distrib, sub_mul, mul_assoc]

/-- An executable dense affine-system solver; free variables are zeroed.
Only its answer on consistent input is specified. -/
def solve : {n : ℕ} → List (Row F n) → Vector F n
  | 0, _ => #v[]
  | n + 1, rs =>
    match rs.find? (fun p => decide (p.coef[0] ≠ 0)) with
    | none => prepend 0 (solve (rs.map drop))
    | some p =>
      let x := solve (rs.map (reduce p))
      prepend ((p.rhs - dot (tail p.coef) x) / p.coef[0]) x

/-- Actual output satisfies every equation whenever the input is consistent;
no choice operator, abstract linear solver or nonconstructive search is used. -/
theorem solve_spec {n : ℕ} (rs : List (Row F n)) (hx : ∃ x, Solves rs x) :
    Solves rs (solve rs) := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hx
    intro a ha
    simpa [dot] using hx a ha
  | succ n ih =>
    obtain ⟨w, hw⟩ := hx
    cases hp : rs.find? (fun p => decide (p.coef[0] ≠ 0)) with
    | none =>
      have hz : ∀ p ∈ rs, p.coef[0] = 0 := by simpa using List.find?_eq_none.mp hp
      have ex : Solves (rs.map drop) (tail w) := by
        intro a ha
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        simpa [drop, dot_split r.coef w, hz r hr] using hw r hr
      have small := ih (rs.map drop) ⟨_, ex⟩
      intro a ha
      simp only [solve, hp, dot_prepend, hz a ha, zero_mul, zero_add]
      exact small (drop a) (List.mem_map_of_mem ha)
    | some p =>
      have pm := List.mem_of_find?_eq_some hp
      have pn : p.coef[0] ≠ 0 := by simpa using List.find?_some hp
      have pw := hw p pm
      rw [dot_split] at pw
      have ex : Solves (rs.map (reduce p)) (tail w) := by
        intro a ha
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        have rw' := hw r hr
        rw [dot_split] at rw'
        rw [reduced_dot]
        change _ = r.rhs - _ * p.rhs
        rw [←rw', ←pw]
        field_simp
        ring
      have small := ih (rs.map (reduce p)) ⟨_, ex⟩
      intro r hr
      have good := small (reduce p r) (List.mem_map_of_mem hr)
      rw [reduced_dot] at good
      change _ = r.rhs - _ * p.rhs at good
      simp only [solve, hp, dot_prepend]
      field_simp at good ⊢
      linear_combination good

end C200.Coding.Resource
