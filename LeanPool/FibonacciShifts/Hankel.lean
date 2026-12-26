/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.ZeroDigits
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A nine by nine Hankel block for the zero extension

The prefix vectors distinguish all coefficient vectors modulo two. The resulting
lower bound matches the nine-coordinate recurrence.
-/

@[expose] public section

namespace FibShift.ZeroExtension

/-- Coefficients used to separate the sampled rows modulo two. -/
abbrev Bit := ZMod 2

/- The lists are stored units-first. A prefix followed by a suffix is represented
by suffix ++ prefix, with both lists already reversed. -/
/-- Sample prefixes, each stored with its least significant digit first. -/
def leading : Fin 9 → Word :=
  ![[],
    [true],
    [false, true, false, false, true],
    [false, false, true],
    [true, false, true, false, true],
    [false, false, false, true],
    [true, false, false, true],
    [false, true, false, true],
    [true, false, false, false, true]]

/-- Sample suffixes, stored in the same order as the prefixes. -/
def trailing : Fin 9 → Word :=
  ![[],
    [false, true, false],
    [false],
    [true, false],
    [false, false],
    [true, false, false, true],
    [false, false, true],
    [true, false, false],
    [true, false, true]]

/-- Values on the sample, with prefixes indexing rows and suffixes indexing columns. -/
def table : Fin 9 → Fin 9 → ℕ := ![
  ![2, 4, 2, 3, 2, 6, 5, 3, 6],
  ![3, 8, 4, 6, 5, 0, 0, 6, 0],
  ![8, 11, 8, 9, 10, 11, 10, 12, 14],
  ![5, 11, 7, 9, 7, 9, 8, 8, 10],
  ![10, 16, 12, 14, 9, 0, 0, 10, 0],
  ![7, 10, 7, 8, 9, 10, 9, 11, 13],
  ![6, 12, 8, 10, 8, 0, 0, 9, 0],
  ![8, 10, 7, 8, 9, 10, 9, 11, 14],
  ![9, 15, 11, 13, 9, 0, 0, 10, 0]]

/-- Right inverse after reduction modulo two. -/
def recovery : Fin 9 → Fin 9 → Bit := ![
  ![0, 1, 0, 0, 1, 0, 0, 0, 0],
  ![1, 1, 0, 0, 1, 0, 0, 1, 1],
  ![0, 1, 1, 1, 0, 0, 0, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0, 1, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 1],
  ![0, 1, 1, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 1, 0, 0, 1, 1, 0, 1, 0]]

lemma values (i j : Fin 9) : answer (trailing j ++ leading i) = table i j := by
  revert j
  fin_cases i <;> decide +kernel

lemma inverse (i j : Fin 9) :
    ∑ k, (table i k : Bit) * recovery k j = if i = j then 1 else 0 := by
  revert j
  fin_cases i <;> decide +kernel

variable {m : ℕ} (M : Bool → Fin m → Fin m → ℕ) (v : Fin m → ℕ)

/-- A linear combination of the prefix vectors after the common continuation. -/
def combined (w : Word) (a : Fin 9 → Bit) (k : Fin m) : Bit :=
  ∑ i, a i * (applyDigits M v (w ++ leading i) k : Bit)

lemma transform (w : Word) (b : Bool) (a : Fin 9 → Bit) (k : Fin m) :
    combined M v (b :: w) a k =
      ∑ j, (M b k j : Bit) * combined M v w a j := by
  simp only [combined, List.cons_append, applyDigits, List.foldr_cons,
    Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma propagate (a b : Fin 9 → Bit) (h : combined M v [] a = combined M v [] b) (w : Word) :
    combined M v w a = combined M v w b := by
  induction w with
  | nil => exact h
  | cons c u ih => funext k; rw [transform, transform, ih]

lemma lookup (t : Fin m → ℕ) (h : Represents M v t) (w : Word) :
    score M v t w = answer w := by
  by_cases ok : OK w
  · exact ((h w).1 ok).unique (correct w ok)
  · rw [(h w).2 ok, answer, illegal w ok]; rfl

lemma decode (t : Fin m → ℕ) (h : Represents M v t) (a : Fin 9 → Bit) (j : Fin 9) :
    ∑ k, (t k : Bit) * combined M v (trailing j) a k =
      ∑ i, a i * (table i j : Bit) := by
  simp only [← values, ← lookup M v t h, score, combined,
    Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma unmix (a : Fin 9 → Bit) (k : Fin 9) :
    ∑ j, (∑ i, a i * (table i j : Bit)) * recovery j k = a k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, inverse]
  simp

lemma injection (t : Fin m → ℕ) (h : Represents M v t) :
    Function.Injective (combined M v []) := by
  intro a b he
  funext k
  have e (j : Fin 9) : ∑ i, a i * (table i j : Bit) = ∑ i, b i * (table i j : Bit) := by
    rw [← decode M v t h, ← decode M v t h, propagate M v a b he]
  rw [← unmix a k, ← unmix b k]
  simp_rw [e]

theorem minimal_dimension : IsLeast Dimensions 9 := by
  refine ⟨nine_possible, ?_⟩
  rintro n ⟨S, u, t, h⟩
  have le := Fintype.card_le_of_injective _ (injection S u t h)
  simp only [Fintype.card_fun, Fintype.card_fin, Bit, ZMod.card] at le
  by_contra bad
  have k : n ≤ 8 := by omega
  have := le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) k)
  exact (by decide : ¬ (2 : ℕ)^9 ≤ 2^8) this

end FibShift.ZeroExtension
