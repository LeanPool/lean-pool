/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs

/-! # Quad Defs -/

@[expose] public section

namespace Sun273568.Quad
open Geo Panels Strips Sun273568.Field

/-- One cell of the finite geometric subdivision. -/
structure Cell where
  /-- The integer matrix implementing the rotation. -/
  mat : Mat
  /-- The index of the first direction in the certificate. -/
  i : Nat
  /-- The index of the second direction in the certificate. -/
  j : Nat
  /-- The index of the remaining direction in the certificate. -/
  k : Nat
  /-- The l component of the cell data. -/
  l : Nat

/-- Check the hit condition in the quad defs reduction. -/
def hit (p q : Nat) (D E : List Vec) (x b r : Vec) (a : Cell) : Bool :=
  let H := 15 * (p:Int) * (q:Int)
  let M := a.mat
  let f := right (-1,-2,4) M
  let g := right (1,-4,-2) M
  let j := right (4,1,1) M
  let u := right (2,-1,1) M
  decide (a.j ≤ 6) && orth M H && (cut 2 (act M (0,1,1)) == cut 2 (scale H (0,1,1))) &&
    multiple 3 M (dir dirs3 a.i) && multiple 5 M (dir dirs5 a.j) &&
    multiple p M (dir D a.k) && multiple q M (dir E a.l) &&
    ((dot f x + H) % 11 == 0) && ((dot g x + H) % 11 == 0) &&
    (decide (0 ≤ lo f b r) || decide (0 ≤ lo g b r)) &&
    decide (0 ≤ lo j b r) && decide (0 ≤ lo u b r) &&
    decide (16 * H ^ 2 * hi b r ≤ (8 * lo u b r) ^ 2)

/-- The raw grid uses one direction at each prime. The two smallest
    primes occupy a block of 24 bits. -/
def mask (D E : List Vec) (a : Cell) :=
  let w := 24 * D.length
  lane w E.length a.l &&&
    repeatBits w (lane 24 D.length a.k) 5 &&&
    repeatBits 24 (lane 4 6 a.j &&& repeatBits 4 (lane 1 4 a.i) 3) 10

/-- The score data for the quad defs construction. -/
def score (p q : Nat) (D E : List Vec) (x b r : Vec) : List Cell → Nat
  | [] => 0
  | a::l => (if hit p q D E x b r a then mask D E a else 0) ||| score p q D E x b r l

/-- The section bits data for the quad defs construction. -/
def sectionBits (w m i : Nat) := (m >>> (w * i)) &&& low w

/-- The row pair data for the quad defs construction. -/
def rowPair (w : Nat) (f : Vec → Nat) : List Vec → Nat
  | [a,b] => f a &&& f b
  | _ => low w

/-- The pack data for the quad defs construction. -/
def pack (w : Nat) (f : List Vec → Nat) : List (List Vec) → Nat
  | [] => 0
  | t::ts => f t ||| (pack w f ts <<< w)

/-- The expand data for the quad defs construction. -/
def expand (w : Nat) (D : List Vec) (f : Vec → Nat) :=
  pack w (rowPair w f) (List.sublistsLen 2 D)

/-- Form the possible failures at p before pairing the directions at q. -/
def missing (D E : List Vec) (m : Nat) :=
  let w := 24 * D.length
  let absent := low (w * E.length) ^^^ m
  let rows := fun e =>
    let s := sectionBits w absent (E.idxOf e)
    if s == 0 then 0 else expand 24 D (fun d => sectionBits 24 s (D.idxOf d))
  expand (24 * Triples.width D) E rows

/-- A finite subdivision tree carrying the covering data at its nodes. -/
inductive Tree where
  | leaf (l : List Cell)
  | split (l : List Cell) (a b c d : Tree)

/-- The failures data for the quad defs construction. -/
def failures (p q : Nat) (D E : List Vec) (x b r : Vec) (prev : Nat) : Tree → Nat
  | .leaf l => missing D E (prev ||| score p q D E x b r l)
  | .split l a c d e =>
    let s := prev ||| score p q D E x b r l
    failures p q D E x (child b r 1 1 1) r s a |||
    failures p q D E x (child b r 1 (-1) (-1)) r s c |||
    failures p q D E x (child b r (-1) 1 (-1)) r s d |||
    failures p q D E x (child b r (-1) (-1) 1) r s e
end Sun273568.Quad
