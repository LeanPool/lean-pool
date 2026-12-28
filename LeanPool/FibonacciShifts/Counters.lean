/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Ten nonnegative counters

The first two coordinates handle shifts zero and one. Each of the two parity
classes has a flag, two orbit sizes and the resulting state count.
-/

@[expose] public section

namespace FibShift
noncomputable section
open Finset

/-- The vector of ten natural counters. -/
abbrev V := Fin 10 → ℕ

/-- Update all counters on reading one digit. -/
def advance (b : Bool) (v : V) : V :=
  if b then
    ![0, v 0, v 2 + v 6, v 3 + v 2 + v 7 + v 6, v 3 + v 2 + v 8 + v 6,
      v 3 + 3 * v 2 + v 9 + 2 * v 6, 0, 0, 0, 0]
  else
    ![v 0, 0, v 6, v 8 + v 6, v 8 + v 6, v 8 + 3 * v 6, v 1 + v 2,
      3 * v 1 + v 3 + v 2, 2 * v 1 + v 4 + v 2, 4 * v 1 + v 5 + 2 * v 2]

/-- The vector before reading any digits. -/
def startV : V := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The vector for a shift of one. -/
def singleV : V := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Read the state count from the active coordinates. -/
def finish (v : V) := 2 * v 0 + 3 * v 1 + v 5 + v 9

/-- The orbit expression for the state count of a positive shift. -/
def size (s : ℕ) := (cuts (s - 1)).card + 1

/-- Place the orbit counts in the coordinates selected by the parity flag. -/
def pack (s : ℕ) (p : Bool) : V :=
  if p then ![0, 0, 1, (orbit s).card, (orbit (s - 1)).card, size s, 0, 0, 0, 0]
  else ![0, 0, 0, 0, 0, 0, 1, (orbit s).card, (orbit (s - 1)).card, size s]

lemma fpack (s : ℕ) (p : Bool) : finish (pack s p) = size s := by
  cases p <;> simp [finish, pack]

lemma pairs (s : ℕ) (a : 0 < s) :
    size s = (orbit (s - 1) ∪ orbit s).card + 1 := by
  unfold size cuts; rw [Nat.sub_add_cancel a]

lemma nextSize (s : ℕ) (a : 3 ≤ s) :
    size s = (orbit (T (s - 1)) ∪ orbit (T s)).card + 3 := by
  unfold size
  rw [join_size (s - 1) (by omega), show s - 1 + 1 = s by omega]

lemma nextPack {w : Word} {p b : Bool} (h : OK (b :: w)) (a : Side (value w) p)
    (ge : 2 ≤ value w) :
    pack (value (b :: w)) (b || !p) = advance b (pack (value w) p) := by
  obtain ⟨j, r, t, u⟩ := shifted_floor w h.1 (by omega) p a
  have e := pairs (value w) (by omega)
  have hw : 3 ≤ value (b :: w) := by rw [vc]; omega
  have E := nextSize _ hw
  have P := level (value (b :: w)) (by omega)
  have Q := level (value (b :: w) - 1) (by omega)
  cases b <;> cases p <;>
    simp only [vc, digit, ite_true, Bool.false_eq_true, ite_false, zero_add,
      show 1 + raise w = raise w + 1 by omega,
      Nat.add_sub_cancel] at E P Q t ⊢ <;>
    simp only [u, r, t, union_idempotent] at E P Q <;>
    simp [pack, advance, E, P, Q, e, Nat.add_assoc]

/-- Read the shift most significant digit first and return the counters. -/
def counters : Word → V
| [] => startV
| b :: w => advance b (counters w)

lemma raised {w : Word} (h : OK w) : raise w = T (value w + 1) + value w := by
  have k := coord h
  unfold x cut raw at k
  have e : (raise w : ℝ) = T (value w + 1) + (value w : ℝ) := by linarith
  exact_mod_cast e

lemma twoV : pack 2 false = advance false singleV := by
  have f : T 2 = 1 := by
    have := posT 2 le_rfl
    have := drop 2 (by decide)
    omega
  have t : orbit 1 = insert 1 (orbit (T 1)) := by rw [orbit]
  have u : orbit 2 = insert 2 (orbit (T 2)) := by rw [orbit]
  change ![0, 0, 0, 0, 0, 0, 1, (orbit 2).card, (orbit 1).card, (orbit 1 ∪ orbit 2).card + 1] = _
  rw [u, f, t, tone, orbit]
  rfl

lemma invariant (w : Word) (h : OK w) :
    (value w = 0 ∧ counters w = startV) ∨ (value w = 1 ∧ counters w = singleV) ∨
    (2 ≤ value w ∧ ∃ p, Side (value w) p ∧ counters w = pack (value w) p) := by
  induction w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons b w ih =>
    rcases ih h.1 with ⟨e, v⟩ | ⟨e, v⟩ | ⟨ge, p, a, v⟩
    · rw [vc, raised h.1, e, zero_add, tone, counters, v]
      cases b
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have z : b = false := by
        cases b
        · rfl
        · have a := (phase0 h.1).mp (h.2 rfl)
          rw [e, x, cOne] at a
          exfalso
          nlinarith [bs, bp, bu]
      subst b
      have t : T 2 = 1 := by
        have := posT 2 le_rfl
        have := drop 2 (by decide)
        omega
      have a : Side (value w) true := by
        rw [e, Side, ite_eq_left rfl, x, cOne]
        linarith [bu]
      have b' : Side (value (false :: w)) false := parity h a
      have y : value (false :: w) = 2 := by rw [vc, raised h.1, e, t]; rfl
      refine Or.inr (Or.inr ⟨y.ge, false, b', ?_⟩)
      rw [counters, v, y, twoV]
    · have k := (shifted_floor w h.1 (by omega) p a).1
      refine Or.inr (Or.inr ⟨by rw [vc]; omega, _, parity h a, ?_⟩)
      rw [counters, v, nextPack h a ge]

theorem counters_exact (w : Word) (h : OK w) : Exact (value w) (finish (counters w)) := by
  rcases invariant w h with ⟨e, v⟩ | ⟨e, v⟩ | ⟨ge, p, _, v⟩
  · rw [e, v]; exact shift_zero
  · rw [e, v]; exact shift_one
  · rw [v, fpack]
    have k := minimum_orbit (value w - 1) (by omega)
    rw [show value w - 1 + 1 = value w by omega] at k
    exact k

end
end FibShift
