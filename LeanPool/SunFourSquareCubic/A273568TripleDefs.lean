/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels
public import Mathlib.Data.List.Sublists

/-! # Triple Defs -/

@[expose] public section

namespace Sun273568.Triples
open Geo Panels Sun273568.Field Strips

/-- The band data for the triple defs construction. -/
def band (w : Nat) (d : Vec) : List (List Vec) → Nat
  | [] => 0
  | t::l => (if t.contains d then low w else 0) ||| (band w d l <<< w)

/-- The stripe data for the triple defs construction. -/
def stripe (w : Nat) (D : List Vec) (i : Nat) :=
  if i == 0 then low (w * (D.length.choose 2))
  else band w (dir D i) (List.sublistsLen 2 D)

/-- The width data for the triple defs construction. -/
def width (D : List Vec) := D.length.choose 2

/-- One bit for each choice of three pairs in sublistsLen order.
    The factor at p occupies the least significant digit. -/
def mask (D : List Vec) (a : Entry) : Nat :=
  let w := width D
  stripe (w * 15) dirs3 a.i &&& repeatBits (w * 15) (stripe w dirs5 a.j) 3 &&&
    repeatBits w (stripe 1 D a.k) 7

/-- The check data for the triple defs construction. -/
def check (p : Nat) (D : List Vec) (x b r : Vec) (a : Entry) :=
  valid p D 8 x b r a &&
    (cut 2 (act a.mat (0,1,1)) == cut 2 (scale (15 * (p:Int)) (0,1,1)))

/-- The score data for the triple defs construction. -/
def score (p : Nat) (D : List Vec) (x b r : Vec) : List Entry → Nat
  | [] => 0
  | a::l => (if check p D x b r a then mask D a else 0) ||| score p D x b r l

/-- A finite subdivision tree carrying the covering data at its nodes. -/
inductive Tree where
  | leaf (l : List Entry)
  | split (l : List Entry) (u v w t : Tree)

/-- Compute the covered direction positions of a finite subdivision. -/
def covered (p : Nat) (D : List Vec) (x b r : Vec) : Tree → Nat
  | .leaf l => score p D x b r l
  | .split l u v w t =>
    score p D x b r l |||
    (covered p D x (child b r 1 1 1) r u &&&
     covered p D x (child b r 1 (-1) (-1)) r v &&&
     covered p D x (child b r (-1) 1 (-1)) r w &&&
     covered p D x (child b r (-1) (-1) 1) r t)
end Sun273568.Triples
