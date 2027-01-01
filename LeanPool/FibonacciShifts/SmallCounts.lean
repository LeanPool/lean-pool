/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Saturation

/-!
# The first two state counts and stable numerals

Appending a low digit to the input shifts all earlier digits up one place.
Numerals stabilize once two successive values agree.
-/

@[expose] public section

namespace FibShift.Over
open Nat

lemma large_count {s : ℕ} (h : 2 ≤ s) {n : ℕ}
    (hn : IsLeast {k : ℕ | ∃ A : Machine k, Generates A s} n) : 4 ≤ n := by
  let k := greatestFib s - 1
  let a := fib (k + 2) - 1 - s
  have ge : 2 ≤ k := Nat.le_sub_one_of_lt (show 2 < greatestFib s from le_greatestFib.mpr h)
  have e : n = k + a.zeckendorf.getLast?.getD k := hn.unique (exact_msd s h)
  have b : 2 ≤ a.zeckendorf.getLast?.getD k := by
    obtain ⟨w, hw, hv⟩ := anyValue a
    rw [show a.zeckendorf = indices 2 w by rw [← hv]; exact FibShift.convert w hw]
    cases hx : (indices 2 w).getLast? with
    | none => exact ge
    | some x => exact (ind_bound w 2 x (List.mem_of_mem_getLast? hx)).1
  omega

lemma rise_zero {w : Word} (ok : OK w) (h : value w = 0) : raise w = 0 := by
  rw [raised ok, h, zero_add]
  have := drop 1 (by decide)
  omega

lemma rise_large {w : Word} (ok : OK w) (h : 0 < value w) : 2 ≤ raise w := by
  rw [raised ok]
  have := posT (value w + 1) (by omega)
  omega

lemma raise_class {w : Word} (ok : OK w) (b : Bool) :
    (value w = 0 → value (b :: w) = digit b) ∧
    (0 < value w → 2 ≤ value (b :: w)) := by
  rw [vc]
  constructor
  · intro h; rw [rise_zero ok h, add_zero]
  · intro h; exact (rise_large ok h).trans (Nat.le_add_left _ _)

lemma count_two {w : Word} (ok : OK w) (h : value w = 0) :
    ZeroExtension.answer w = 2 := by
  have c := ZeroExtension.correct w ok
  rw [h] at c
  exact c.unique small_msd.1

lemma count_three {w : Word} (ok : OK w) (h : value w = 1) :
    ZeroExtension.answer w = 3 := by
  have c := ZeroExtension.correct w ok
  rw [h] at c
  exact c.unique small_msd.2

variable {R : Type*} [CommSemiring R]

lemma stable {r : ℕ} (h : (r : R) + 1 = (r : R)) (s : ℕ) (hs : r ≤ s) :
    (s : R) = (r : R) := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s _ ih => rw [Nat.cast_succ, ih, h]

lemma not_zero [Nontrivial R] {r : ℕ} (h : (r : R) + 1 = (r : R)) (s : ℕ)
    (hs : 1 ≤ s) : (s : R) ≠ 0 := by
  intro z
  have u : (↑(s - 1) : R) + 1 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs, z]
  have p := congrArg (fun x : R => x * r) u
  simp only [add_mul, one_mul, zero_mul] at p
  have v := congrArg (fun x : R => (↑(s - 1) : R) * r + x) h
  rw [← add_assoc, p, zero_add] at v
  exact one_ne_zero v

end FibShift.Over
