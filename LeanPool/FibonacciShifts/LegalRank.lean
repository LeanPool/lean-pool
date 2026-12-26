/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.LegalDigits
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A Hankel block consisting entirely of legal words

All thirty-six sampled concatenations are legal. Their values give a dimension
bound without imposing any condition on the other words.
-/

@[expose] public section

namespace FibShift.LegalSeries

/-- Coefficients used to separate the sampled rows modulo two. -/
abbrev Bit := ZMod 2

/- The lists are stored units-first. A prefix followed by a suffix is represented
by suffix ++ prefix, with both lists already reversed. -/
/-- Sample prefixes, each stored with its least significant digit first. -/
def leading : Fin 6 → Word :=
  ![[],
    [true],
    [false, true],
    [false, false, true],
    [true, false, true],
    [true, false, false, true]]

/-- Sample suffixes, stored in the same order as the prefixes. -/
def trailing : Fin 6 → Word :=
  ![[],
    [false],
    [false, false],
    [true, false],
    [true, false, false],
    [false, true, false]]

/-- Values on the sample, with prefixes indexing rows and suffixes indexing columns. -/
def table : Fin 6 → Fin 6 → ℕ := ![
  ![2, 2, 2, 3, 3, 4],
  ![3, 4, 5, 6, 6, 8],
  ![4, 5, 7, 6, 9, 8],
  ![5, 7, 7, 9, 8, 11],
  ![6, 8, 7, 10, 8, 12],
  ![6, 8, 8, 10, 9, 12]]

/-- Right inverse of the sample matrix modulo two. -/
def recovery : Fin 6 → Fin 6 → Bit := ![
  ![0, 1, 0, 0, 1, 0],
  ![0, 0, 1, 0, 1, 1],
  ![0, 0, 0, 0, 1, 0],
  ![1, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 1],
  ![1, 1, 1, 1, 1, 0]]

/-- The whole rectangle lies in the prescribed language. -/
lemma rectangle (i j : Fin 6) : OK (trailing j ++ leading i) := by
  fin_cases i <;> fin_cases j <;> simp [leading, trailing, OK, last]

lemma values (i j : Fin 6) : answer (trailing j ++ leading i) = table i j := by
  revert j
  fin_cases i <;> decide +kernel

lemma inverse (i j : Fin 6) :
    ∑ k, (table i k : Bit) * recovery k j = if i = j then 1 else 0 := by
  revert j
  fin_cases i <;> decide +kernel

variable {m : ℕ} (M : Bool → Fin m → Fin m → ℕ) (v : Fin m → ℕ)

/-- A linear combination of the prefix vectors after the common continuation. -/
def combined (w : Word) (a : Fin 6 → Bit) (k : Fin m) : Bit :=
  ∑ i, a i * (applyDigits M v (w ++ leading i) k : Bit)

lemma transform (w : Word) (b : Bool) (a : Fin 6 → Bit) (k : Fin m) :
    combined M v (b :: w) a k =
      ∑ j, (M b k j : Bit) * combined M v w a j := by
  simp only [combined, List.cons_append, applyDigits, List.foldr_cons,
    Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma propagate (a b : Fin 6 → Bit) (h : combined M v [] a = combined M v [] b) (w : Word) :
    combined M v w a = combined M v w b := by
  induction w with
  | nil => exact h
  | cons c u ih => funext k; rw [transform, transform, ih]

lemma lookup (t : Fin m → ℕ) (h : Represents M v t) (i j : Fin 6) :
    score M v t (trailing j ++ leading i) = table i j := by
  rw [← values]
  exact (h _ (rectangle i j)).unique (correct _ (rectangle i j))

lemma decode (t : Fin m → ℕ) (h : Represents M v t) (a : Fin 6 → Bit) (j : Fin 6) :
    ∑ k, (t k : Bit) * combined M v (trailing j) a k =
      ∑ i, a i * (table i j : Bit) := by
  simp only [← lookup M v t h, score, combined,
    Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma unmix (a : Fin 6 → Bit) (k : Fin 6) :
    ∑ j, (∑ i, a i * (table i j : Bit)) * recovery j k = a k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, inverse]
  simp

lemma injection (t : Fin m → ℕ) (h : Represents M v t) :
    Function.Injective (combined M v []) := by
  intro a b he
  funext k
  have e (j : Fin 6) : ∑ i, a i * (table i j : Bit) = ∑ i, b i * (table i j : Bit) := by
    rw [← decode M v t h, ← decode M v t h, propagate M v a b he]
  rw [← unmix a k, ← unmix b k]
  simp_rw [e]

theorem minimal_dimension : IsLeast Dimensions 6 := by
  refine ⟨six_possible, ?_⟩
  rintro n ⟨S, u, t, h⟩
  have le := Fintype.card_le_of_injective _ (injection S u t h)
  simp only [Fintype.card_fun, Fintype.card_fin, Bit, ZMod.card] at le
  by_contra bad
  have k : n ≤ 5 := by omega
  have := le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) k)
  exact (by decide : ¬ (2 : ℕ)^6 ≤ 2^5) this

end FibShift.LegalSeries
