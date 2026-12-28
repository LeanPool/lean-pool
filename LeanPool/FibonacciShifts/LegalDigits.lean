/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Solution

/-!
# Six coordinates for legal shifts

Only the values on legal shift numerals matter here. This permits a smaller family
of counters than the one used for the zero extension.
-/

@[expose] public section

namespace FibShift.LegalSeries

/-- State vector obtained by reading the digits from most to least significant. -/
def applyDigits {m : ℕ} (M : Bool → Fin m → Fin m → ℕ)
    (v : Fin m → ℕ) (w : Word) : Fin m → ℕ :=
  w.foldr (fun b u i => ∑ j, M b i j * u j) v

/-- Linear output of the digit representation. -/
def score {m : ℕ} (M : Bool → Fin m → Fin m → ℕ)
    (v t : Fin m → ℕ) (w : Word) : ℕ :=
  ∑ i, t i * applyDigits M v w i

/-- The shift is read MSD-first. Only legal shift strings, including empty, are constrained. -/
def Represents {m : ℕ} (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ) : Prop :=
  ∀ w, OK w → IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)} (score M v t w)

/-- Admissible dimensions for the shift series under the stated input convention. -/
def Dimensions : Set ℕ :=
  {m | ∃ (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ), Represents M v t}

/-- Counter vectors for the series restricted to legal shift words. -/
abbrev Six := Fin 6 → ℕ

/-- Initial vector, also reached by a word of zeros. -/
def init : Six := ![1, 0, 0, 0, 0, 0]

/-- Counter vector for the shift one, with any leading zeros. -/
def oneV : Six := ![0, 1, 0, 1, 1, 1]

/-- Transition on the next digit, starting at the most significant end. -/
def move (b : Bool) (a : Six) : Six :=
  if b then
    ![0, a 0 + a 1 + a 2, 0, a 3 + a 1 + a 2 + a 0, a 0 + 2 * a 1 + a 2 + a 5, a 0]
  else
    ![a 0, a 2, a 1, a 3 + a 1 + a 2, 2 * a 2, a 4 + a 1]

/-- Linear functional extracting the output from the counters. -/
def collect (a : Six) := 2 * a 0 + a 3 + a 4 + a 5

/-- Counter vector after the entire word has been read. -/
def vector : Word → Six
  | [] => init
  | b :: w => move b (vector w)

/-- Output of the explicit recurrence on the shift word. -/
def answer (w : Word) := collect (vector w)

/-- The first two cases are zero and one. After those the trailing run of zeros
is positive even, odd, or empty. Entries are written with N = Q + y. -/
inductive Track : Bool → V → Six → Prop where
  /-- Initial case, including leading zeros. -/
  | first : Track false startV init
  /-- Shift one. -/
  | second : Track true singleV oneV
  /-- The positive trailing run of zeros is even. -/
  | even (q : ℕ) :
      Track false ![0, 0, 1, q, q, q + 2, 0, 0, 0, 0] ![0, 1, 0, q, 2, 0]
  /-- The trailing run of zeros is odd. -/
  | odd (p q y : ℕ) :
      Track false ![0, 0, 0, 0, 0, 0, 1, p, q, q + y] ![0, 0, 1, q, 0, y]
  /-- The last digit is one after the initial cases. -/
  | endOne (p q y : ℕ) :
      Track true ![0, 0, 1, p, q, q + y, 0, 0, 0, 0] ![0, 1, 0, q, y, 0]

lemma next {b t : Bool} {a : V} {u : Six}
    (h : Track t a u) (ok : b = true → t = false) :
    Track b (advance b a) (move b u) := by
  cases h with
  | first =>
    cases b
    · exact .first
    · exact .second
  | second =>
    cases b
    · exact .odd 3 2 2
    · contradiction
  | even q =>
    cases b
    · convert Track.odd (q + 1) (q + 1) 3 using 1 <;> simp [advance, move, Nat.add_assoc]
    · convert Track.endOne (q + 1) (q + 1) 2 using 1 <;> simp [advance, move, Nat.add_assoc]
  | odd p q y =>
    cases b
    · convert Track.even (q + 1) using 1 <;> simp [advance, move, Nat.add_assoc]
    · convert Track.endOne (p + 1) (q + 1) (y + 1) using 1 <;>
        simp [advance, move, add_assoc, add_left_comm, add_comm]
  | endOne p q y =>
    cases b
    · convert Track.odd (p + 1) (q + 1) (y + 1) using 1 <;>
        simp [advance, move, add_assoc, add_left_comm, add_comm]
    · contradiction

lemma track (w : Word) (h : OK w) : Track (last w) (counters w) (vector w) := by
  induction w with
  | nil => exact .first
  | cons b w ih => exact next (ih h.1) h.2

lemma finish_eq {b : Bool} {a : V} {u : Six} (h : Track b a u) :
    collect u = finish a := by
  cases h <;> simp [collect, finish, init, oneV, startV, singleV, add_comm]

lemma correct (w : Word) (h : OK w) :
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)} (answer w) := by
  have eq : answer w = finish (counters w) := by
    exact finish_eq (track w h)
  rw [eq]
  have aux {n : ℕ} (A : Machine n) : Computes A (value w) ↔ Generates A (value w) := by
    simp only [Computes, Generates, isWord]
  obtain ⟨⟨A, hA⟩, e⟩ := counters_exact w h
  refine ⟨⟨A, (aux A).mp hA⟩, ?_⟩
  rintro n ⟨M, t⟩
  exact e M ((aux M).mpr t)

/-- Standard basis vector in the counter space. -/
def basic (j : Fin 6) : Six := fun i => if i = j then 1 else 0

/-- Transition matrix obtained by applying the recurrence to basis vectors. -/
def change (b : Bool) (i j : Fin 6) := move b (basic j) i

/-- Output coefficients in the standard basis. -/
def out (j : Fin 6) := collect (basic j)

theorem six_possible : (6 : ℕ) ∈ Dimensions := by
  refine ⟨change, init, out, ?_⟩
  have row (b : Bool) (i : Fin 6) (v : Six) :
      ∑ j, change b i j * v j = move b v i := by
    cases b <;> fin_cases i <;>
      simp [change, move, basic, add_mul, Finset.sum_add_distrib]
  have rep (w : Word) : applyDigits change init w = vector w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [vector, ← ih]
      exact funext (fun i => row b i _)
  intro w
  have r : score change init out w = answer w := by
    rw [score, rep]
    simp [answer, out, collect, basic, add_mul, Finset.sum_add_distrib]
  rw [r]
  exact correct w

end FibShift.LegalSeries
