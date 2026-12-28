/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Fintype.Card

/-!
# Tribonacci numerals and live states

The Tribonacci word is the fixed point starting at a of a ↦ ab, b ↦ ac, c ↦ a.
The length of the k-th iterate on a is the digit weight at position k from the right.
Words are read from most to least significant digit. The language includes the empty
word and leading zeros. A word containing three consecutive ones gives no output.
-/

@[expose] public section
namespace Tribonacci

/-- A symbol of the Tribonacci word. -/
inductive Letter | a | b | c deriving DecidableEq, Repr
open Letter

/-- The Tribonacci substitution on a single letter. -/
def subst : Letter → List Letter
  | a => [a,b]
  | b => [a,c]
  | c => [a]

/-- Apply the substitution the given number of times to the initial letter. -/
def block : Nat → Letter → List Letter
  | 0, x => [x]
  | k+1, x => (subst x).flatMap (block k)

/-- Place value of a bit with `k` digits to its right. -/
def weight (k : Nat) : Nat := (block k a).length

/-- Numerical value of a binary word, without testing its legality. -/
def value : List Bool → Nat
  | [] => 0
  | bit :: w => (if bit then weight w.length else 0) + value w

/-- Track the run of trailing ones (a=0, b=1, c=2). A third one is invalid. -/
def legal : Letter → List Bool → Bool
  | _, [] => true
  | _, false :: w => legal a w
  | a, true :: w => legal b w
  | b, true :: w => legal c w
  | c, true :: _ => false

/-- All iterates on a are prefixes of the fixed point. Depth n+1 contains position n. -/
def letterAt (n : Nat) : Option Letter := (block (n+1) a)[n]?

/-- A partial binary output automaton with `n` live states. -/
structure Machine (n : Nat) where
  /-- State before the first input bit. -/
  start : Fin n
  /-- Read one bit or stop with undefined output. -/
  step : Fin n → Bool → Option (Fin n)
  /-- Letter read at the end of a defined run. -/
  output : Fin n → Letter

/-- Process a word from left to right. Undefined runs stay undefined. -/
def run {n : Nat} (m : Machine n) : Option (Fin n) → List Bool → Option (Fin n)
  | q, [] => q
  | q, x :: w => run m (q.bind fun s => m.step s x) w

/-- Output of the machine on a complete input. -/
def observe {n : Nat} (m : Machine n) (w : List Bool) : Option Letter :=
  (run m (some m.start) w).map m.output

/-- Read the letter at offset `c` from the input value, rejecting invalid words. -/
def shiftedBy (c : Nat) (w : List Bool) : Option Letter :=
  if legal a w then letterAt (value w + c) else none

/-- States exclude the undefined sink. Correctness includes all padded and invalid words. -/
def Exact (c k : Nat) : Prop :=
  (∃ m : Machine k, ∀ w, observe m w = shiftedBy c w) ∧
  (∀ n (m : Machine n), (∀ w, observe m w = shiftedBy c w) → k ≤ n)

/-- Entry c is the number of live states for the shift by c, in order from zero. -/
def counts : List Nat :=
  [3, 5, 7, 8, 10, 12, 14, 15, 17, 19, 20, 21, 22, 25, 23, 26,
   26, 29, 28, 31, 31, 33, 35, 36, 37, 35, 34, 29, 37, 35, 37, 37, 41]

end Tribonacci
