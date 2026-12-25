/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

/-!
# Padded Zeckendorf inputs and partial machines

Lists store the units digit first. Reading the tail before the head makes each run
process the most significant digit first. Legal inputs include the empty word.
-/

@[expose] public section

namespace FibShift
open Nat

/-- A binary word stored least significant digit first. -/
abbrev Word := List Bool

/-- The last digit read, with a zero sentinel for the empty word. -/
def last : Word → Bool
| [] => false
| b :: _ => b

/-- Legal padded words have no adjacent ones. -/
def OK : Word → Prop
| [] => True
| b :: w => OK w ∧ (b = true → last w = false)

/-- The natural number represented by a binary digit. -/
def digit (b : Bool) : ℕ := if b then 1 else 0

/-- The weighted sum of a word starting with Fibonacci weight `fib i`. -/
def ev : ℕ → Word → ℕ
| _, [] => 0
| i, b :: w => digit b * fib i + ev (i + 1) w

/-- The Zeckendorf value, starting at index two. -/
abbrev value := ev 2

/-- The value with every Fibonacci weight raised by one index. -/
abbrev raise := ev 3

/-- A legal expansion of the integer has a one in the units position. -/
def bit (n : ℕ) : Prop := ∃ w, OK w ∧ value w = n ∧ last w = true

/-- The first occupied index, or the index beyond the word for an all-zero word. -/
def low : Word → ℕ
| [] => 2
| true :: _ => 2
| false :: w => low w + 1

/-- A partial deterministic machine with Boolean output and exactly n states. -/
structure Machine (n : ℕ) where
  /-- The state before reading any input. -/
  start : Fin n
  /-- Read one digit, returning none when the transition is undefined. -/
  step : Fin n → Bool → Option (Fin n)
  /-- The letter observed at each state. -/
  output : Fin n → Bool

variable {n : ℕ}

/-- Process the most significant digit first, propagating undefined transitions. -/
def run (A : Machine n) : Word → Option (Fin n)
| [] => some A.start
| b :: w => (run A w).bind (fun q => A.step q b)

/-- The output agrees with the shifted word at every legal input. -/
def Computes (A : Machine n) (s : ℕ) : Prop :=
  ∀ w, OK w → ∃ q, run A w = some q ∧ (A.output q = true ↔ bit (value w + s))

/-- A witness and a lower bound for all machines computing the same shift. -/
def Exact (s k : ℕ) : Prop :=
  (∃ A : Machine k, Computes A s) ∧ ∀ {n}, ∀ A : Machine n, Computes A s → k ≤ n

lemma high (w z : Word) (i : ℕ) : ev i (w ++ z) = ev i w + ev (i + w.length) z := by
  induction w generalizing i with
  | nil => simp [ev]
  | cons b w ih =>
    simp only [List.cons_append, ev, ih, List.length_cons]
    rw [show i + 1 + w.length = i + (w.length + 1) by omega, add_assoc]

lemma extend (w z : Word) (hw : OK w) (hz : OK z) (h : last z = false) :
    OK (w ++ z) := by
  induction w with
  | nil => exact hz
  | cons b w ih =>
    refine ⟨ih hw.1, fun t => ?_⟩
    cases w
    · exact h
    · exact hw.2 t

lemma repr (r n : ℕ) (hn : n < fib (r + 2)) :
    ∃ w, OK w ∧ w.length = r ∧ value w = n := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    cases r with
    | zero =>
      have : n = 0 := by norm_num [fib_add_two] at hn; omega
      exact ⟨[], trivial, rfl, this.symm⟩
    | succ r =>
      by_cases h : n < fib (r + 2)
      · obtain ⟨w, hw, l, e⟩ := ih r (by omega) n h
        refine ⟨w ++ [false], extend _ _ hw (by simp [OK]) rfl, by simp [l], ?_⟩
        simp [value, high, ev, digit, show ev 2 w = n from e]
      cases r with
      | zero => norm_num [fib_add_two] at hn h; exact ⟨[true], by simp [OK, last], rfl,
          by norm_num [value, ev, digit, fib_add_two]; omega⟩
      | succ r =>
        rw [fib_add_two] at hn
        change n < fib (r + 2) + fib (r + 3) at hn
        change ¬ n < fib (r + 3) at h
        obtain ⟨w, hw, l, e⟩ := ih r (by omega) (n - fib (r + 3)) (by omega)
        refine ⟨w ++ [false, true], extend _ _ hw (by simp [OK, last]) rfl, by simp [l], ?_⟩
        simp only [value, high, l, show ev 2 w = _ from e, ev, digit, Bool.false_eq_true,
          ite_false, ite_true, zero_mul, one_mul, zero_add, add_zero]
        rw [show 2 + r + 1 = r + 3 by omega]; omega

lemma add_ev (w : Word) (i : ℕ) : ev (i + 2) w = ev i w + ev (i + 1) w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    simp only [ev, fib_add_two, mul_add]
    rw [ih (i + 1)]
    omega

lemma vc (b : Bool) (w : Word) : value (b :: w) = digit b + raise w := by
  simp [value, raise, ev, fib_add_two]

lemma rc (b : Bool) (w : Word) : raise (b :: w) = digit b * 2 + (value w + raise w) := by
  change digit b * fib 3 + ev (2 + 2) w = _
  rw [add_ev, show fib 3 = 2 by decide]

lemma bound (w : Word) (h : OK w) (i : ℕ) (hi : 2 ≤ i) :
    ev i w + fib (i - 1) ≤ fib (i + w.length) := by
  induction w using List.twoStepInduction generalizing i with
  | nil => simpa [ev] using (fib_mono (show i - 1 ≤ i by omega))
  | singleton b =>
    have u := fib_add_two (n := i - 1)
    rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at u
    cases b <;> simp [ev, digit, u, add_comm]
  | cons_cons a b w hw hb =>
    have u := fib_add_two (n := i - 1)
    rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at u
    cases a
    · have t := hb b h.1 (i + 1) (by omega)
      rw [show i + 1 - 1 = i by omega,
        show i + 1 + (b :: w).length = i + (false :: b :: w).length by simp; omega] at t
      change 0 * fib i + ev (i + 1) (b :: w) + fib (i - 1) ≤ _
      rw [zero_mul, zero_add]
      exact le_trans (Nat.add_le_add_left (fib_mono (show i - 1 ≤ i by omega)) _) t
    · have he : b = false := h.2 rfl
      subst b
      have t := hw h.1.1 (i + 2) (by omega)
      rw [show i + 2 - 1 = i + 1 by omega,
        show i + 2 + w.length = i + (true :: false :: w).length by simp; omega] at t
      change ev (i + 1 + 1) w + fib (i + 1) ≤ fib (i + (true :: false :: w).length) at t
      simp only [ev, digit, Bool.false_eq_true, ite_false, ite_true, zero_mul, one_mul, zero_add]
      omega

end FibShift
