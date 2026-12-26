/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Fintype.Card

/-!
# Words, positional weights and partial machines

Partial MSD machines for the d-bonacci word, with positions starting at zero.
-/

@[expose] public section

namespace Multinacci

/-- Replace a letter x by zero followed by x + 1 if the latter is below d. -/
def subst (d x : ℕ) : List ℕ := if x + 1 < d then [0, x + 1] else [0]

/-- The word obtained by applying the substitution k times to one letter. -/
def block (d : ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x => (subst d x).flatMap (block d k)

/-- Weight of digit position k, counted from the right and starting at zero. -/
def weight (d k : ℕ) := (block d k 0).length

/-- The sum of the first k weights. -/
def cut (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cut d k + weight d k

/-- Interpret a binary word with the most significant digit first. -/
def value (d : ℕ) : List Bool → ℕ
  | [] => 0
  | bit :: w => (if bit then weight d w.length else 0) + value d w

/-- Check the word given the length of the incoming run of ones. -/
def legal (d : ℕ) : ℕ → List Bool → Bool
  | _, [] => true
  | _, false :: w => legal d 0 w
  | x, true :: w => if x + 1 < d then legal d (x + 1) w else false

/-- Read position i of the finite block of depth i + 1, starting at zero. -/
def letterAt (d i : ℕ) := (block d (i + 1) 0)[i]?

/-- Output the shifted letter on legal words and leave all other inputs undefined. -/
def shiftedBy (d s : ℕ) (w : List Bool) :=
  if legal d 0 w then letterAt d (value d w + s) else none

/-- A machine with n states, partial transitions and a natural number at each state. -/
structure Machine (n : ℕ) where
  /-- The state before reading any input. -/
  start : Fin n
  /-- Read one digit, returning none when the transition is undefined. -/
  step : Fin n → Bool → Option (Fin n)
  /-- The letter observed at each state. -/
  output : Fin n → ℕ

/-- Follow transitions in list order, propagating an undefined state. -/
def run {n : ℕ} (m : Machine n) : Option (Fin n) → List Bool → Option (Fin n)
  | q, [] => q
  | q, b :: w => run m (q.bind fun p => m.step p b) w

/-- Start the machine and read the output if the run is defined. -/
def observe {n : ℕ} (m : Machine n) (w : List Bool) :=
  (run m (some m.start) w).map m.output

end Multinacci

namespace Multinacci.CanonicalPoint

/-- Length of the final run of ones, starting with an incoming run of length a. -/
def lastOnes (a : ℕ) : List Bool → ℕ
  | [] => a
  | false :: p => lastOnes 0 p
  | true :: p => lastOnes (a + 1) p

end Multinacci.CanonicalPoint

namespace Multinacci.Late

/-- Count trailing ones, taking the incoming run length as the first argument. -/
abbrev phase : ℕ → List Bool → ℕ := CanonicalPoint.lastOnes

end Multinacci.Late
