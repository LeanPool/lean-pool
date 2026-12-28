/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Formula

/-!
# The exact count in Zeckendorf notation

Translate legal words to Mathlib’s decreasing lists of Fibonacci indices.
An empty list for the deficit contributes the full block length.
-/

@[expose] public section

namespace FibShift
open Nat

/-- Descending list of occupied Fibonacci indices, starting with weight i. -/
def indices : ℕ → Word → List ℕ
| _, [] => []
| i, false :: w => indices (i + 1) w
| i, true :: w => indices (i + 1) w ++ [i]

lemma ind_sum (w : Word) (i : ℕ) : ((indices i w).map fib).sum = ev i w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih => cases b <;> simp [indices, digit, ev, ih, add_comm]

lemma ind_bound (w : Word) (i n : ℕ) (e : n ∈ indices i w) :
    i ≤ n ∧ (last w = false → i < n) := by
  induction w generalizing i with
  | nil => simp [indices] at e
  | cons b w ih =>
    cases b
    · have := (ih _ e).1; omega
    · simp only [indices, List.mem_append, List.mem_singleton] at e
      simp only [last, Bool.true_eq_false, false_implies, and_true]
      rcases e with e | rfl
      · have := (ih _ e).1; omega
      · exact le_rfl

lemma rep_indices (w : Word) (h : OK w) (i : ℕ) (p : 2 ≤ i) :
    (indices i w).IsZeckendorfRep := by
  induction w generalizing i with
  | nil => exact List.IsZeckendorfRep_nil
  | cons b w ih =>
    have t := ih h.1 (i + 1) (by omega)
    cases b
    · exact t
    · unfold List.IsZeckendorfRep at *
      rw [indices, List.append_assoc, List.isChain_append]
      refine ⟨(List.isChain_append.mp t).1, by simpa using p, ?_⟩
      intro a ha d hd
      have s := (ind_bound _ _ a (List.mem_of_mem_getLast? ha)).2 (h.2 rfl)
      have : d = i := by symm; simpa using hd
      omega

lemma convert (w : Word) (h : OK w) :
    zeckendorf (value w) = indices 2 w := by
  have t := zeckendorf_sum_fib (rep_indices w h 2 le_rfl)
  rw [ind_sum] at t; exact t

lemma isWord (n : ℕ) : bit n ↔ (zeckendorf n).getLast? = some 2 := by
  constructor
  · rintro ⟨w, h, rfl, f⟩
    rw [convert w h]
    cases w with
    | nil => contradiction
    | cons b w => change b = true at f; subst b; simp [indices]
  · intro e
    obtain ⟨w, h, rfl⟩ := anyValue n
    rw [convert w h] at e
    refine ⟨w, h, rfl, ?_⟩
    by_contra f
    have a := ind_bound w 2 2 (List.mem_of_mem_getLast? (by rw [e]; rfl))
    exact Nat.lt_irrefl _ (a.2 (by
      cases r : last w
      · rfl
      · contradiction))

lemma ind_low (w : Word) (i : ℕ) :
    (indices i w).getLast?.getD (w.length + i) + 2 = low w + i := by
  induction w generalizing i with
  | nil => simp [indices, low, add_comm]
  | cons b w ih =>
    cases b
    · rw [indices, low, List.length_cons,
        show w.length + 1 + i = w.length + (i + 1) by omega, ih]; omega
    · simp [indices, low, add_comm]

/-- Empty expansion contributes k, as stipulated for the last shift of a block. -/
def nu (k d : ℕ) := d.zeckendorf.getLast?.getD k

theorem block (s k : ℕ) (hk : 2 ≤ k) (l : fib (k + 1) ≤ s) (u : s < fib (k + 2)) :
    Exact s (k + nu k (fib (k + 2) - 1 - s)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let d := fib (r + 2 + 2) - 1 - s
  have t : fib (r + 2 + 2) = fib (r + 2) + fib (r + 2 + 1) := fib_add_two
  have hd : d < fib (r + 2) := by unfold d; omega
  obtain ⟨w, h, e, q⟩ := repr r d hd
  have hs : 2 ≤ s :=
    (show 2 ≤ fib 3 by decide).trans ((fib_mono (show 3 ≤ r + 2 + 1 by omega)).trans l)
  have f : s + 1 + value w = fib (w.length + 4) := by
    rw [e, q]
    change s + 1 + (fib (r + 2 + 2) - 1 - s) = fib (r + 2 + 2)
    omega
  have eq := digits_count w h s f
  have n : nu (r + 2) d = low w := by
    unfold nu
    rw [← q, convert w h, ← e]
    have := ind_low w 2
    omega
  have a := minimum_orbit (s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega, eq, e, ← n] at a
  exact a

/-- Conjecture 6.4 in terms of the largest and the smallest Zeckendorf indices. -/
theorem conjecture_6_4 (s : ℕ) (hs : 2 ≤ s) :
    let k := Nat.greatestFib s - 1
    Exact s (k + nu k (fib (k + 2) - 1 - s)) := by
  have a : 3 ≤ greatestFib s := le_greatestFib.mpr hs
  dsimp only
  apply block s _ (by omega)
  · exact le_greatestFib.mp (by omega)
  · exact greatestFib_lt.mp (by omega)

end FibShift
