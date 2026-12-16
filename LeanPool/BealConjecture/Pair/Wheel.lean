/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Pair.Sieve

/-! # Wheel in the Pair development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Wheel

/-- The m for the pair-sieve check, given by `7*9*13*19`. -/
def M := 7*9*13*19
/-- The bias for the pair-sieve check, given by `M*4479`. -/
def bias := M*4479
/-- The width for the pair-sieve check, given by `8235`. -/
def width := 8235

/-- Allowed values for wheel modulus p, given Z mod p. Check that
d = (M/p)*t as y would pass the power and primitivity tests mod p. -/
def choicesAux (p z : Nat) : Nat → List Nat :=
  Nat.rec [] fun t ds =>
    let w := M / p
    let d := w * t
    let r := row 3 5 p w 0 z
    bif r.testBit t && Nat.gcd (Nat.gcd p z) d == 1 then d :: ds else ds

/-- The choices for the pair-sieve check, given by `Nat.rec [] (fun z _ => choicesAux p z p)
  ((Z.mod p).add 1)`. -/
def choices (p Z : Nat) : List Nat :=
  -- Match encourages sharing across Z with the same residue.
  Nat.rec [] (fun z _ => choicesAux p z p) ((Z.mod p).add 1)

/-- Other sieve moduli. -/
def sieves := [31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181]

/-- The neg inv for the pair-sieve check, given by `q - ((M^(q-2)) % q)`. -/
def negInv (q : Nat) : Nat := q - ((M^(q-2)) % q)

/-- Shift to effect the addition of d, modulo q. -/
def shift (q d : Nat) : Nat := ((negInv q).mul d).mod q

/-- A block of consecutive progressions in the modular wheel sieve. -/
structure Block where
  /-- The span of `Block`, of type `Nat`. -/
  span : Nat
  /-- The reading of `Block`, of type `Nat → Int`. -/
  read : Nat → Int
  /-- The restriction mask of `Block`, of type `Nat → Nat`. -/
  mask : Nat → Nat

/-- The first for the pair-sieve check, given by `width read t := (M : Int)*t - bias mask q :=
  basic 3 5 q M bias width Z`. -/
def first (Z : Nat) : Block where
  span := width
  read t := (M : Int)*t - bias
  mask q := basic 3 5 q M bias width Z

/-- Add a digit with choices in a list; concatenate shifted copies in
reverse-list order from low bits to high bits. -/
def combine (span q bits : Nat) : List Nat → Nat :=
  List.rec 0 fun d ds acc =>
    let s := (span.mul ds.length).add (shift q d)
    Nat.lor (bits.shiftLeft s) acc

/-- The extend of type `Block where span` used in the pair-sieve check. -/
def Block.extend (b : Block) (ds : List Nat) : Block where
  span := b.span * ds.length
  read idx :=
    b.read (idx % b.span) + ds.reverse[idx / b.span]?.getD 0
  mask q := combine b.span q (b.mask q) ds

/-- Combine the initial wheel with the residue choices for moduli 13, 9, and 7. -/
def packed (Z : Nat) : Block :=
  first Z
    |>.extend (choices 13 Z)
    |>.extend (choices 9 Z)
    |>.extend (choices 7 Z)

/-- For fixed last digit, intersect all masks and test survivors exactly. -/
def last (Z : Nat) (b : Block) (d : Nat) : Bool :=
  let m := sift (fun q => (b.mask q).shiftLeft (shift q d)) sieves (low b.span)
  finish 3 5 Z (fun t => b.read t + d) m

/-- The Boolean check for the pair-sieve check, given by `(choices 19 Z).all (last Z (packed
  Z))`. -/
def check (Z : Nat) : Bool :=
  (choices 19 Z).all (last Z (packed Z))

end OAI.NumberTheory.Beal.Pair.Wheel
