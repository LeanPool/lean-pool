/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs

/-! # Triple Fast -/

@[expose] public section

namespace Sun273568.Triples
open Geo Panels Sun273568.Field

/-- Separate the lookup table from the matrix term, so reduction shares
    the direction masks across a whole face. -/
def cache (f : Nat → Nat) (m i : Nat) : Nat :=
  ((List.range m).map f)[i]?.getD (f i)

lemma cache_eq (f : Nat → Nat) (m i : Nat) : cache f m i = f i := by
  unfold cache
  by_cases h : i < m
  · have hi : i < (List.range m).length := by simpa using h
    rw [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem_range]
    rfl
  · rw [List.getElem?_eq_none (by simp;omega)]
    rfl

/-- The fast mask data for the triple fast construction. -/
def fastMask (D : List Vec) (a : Entry) :=
  let w := width D
  cache (stripe (w * 15) dirs3) 5 a.i &&&
    cache (fun i => repeatBits (w * 15) (stripe w dirs5 i) 3) 7 a.j &&&
    cache (fun i => repeatBits w (stripe 1 D i) 7) (D.length + 1) a.k

lemma sameMask (D : List Vec) (a : Entry) : fastMask D a = mask D a := by
  simp only [fastMask,cache_eq,mask]

/-- The fast score data for the triple fast construction. -/
def fastScore (p : Nat) (D : List Vec) (x b r : Vec) : List Entry → Nat
  | [] => 0
  | a::l => (if check p D x b r a then fastMask D a else 0) ||| fastScore p D x b r l

lemma sameScore (p : Nat) (D : List Vec) (x b r : Vec) (l : List Entry) :
    fastScore p D x b r l = score p D x b r l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [fastScore,score,sameMask,ih]

/-- The fast data for the triple fast construction. -/
def fast (p : Nat) (D : List Vec) (x b r : Vec) : Tree → Nat
  | .leaf l => fastScore p D x b r l
  | .split l u v w t =>
    fastScore p D x b r l |||
    (fast p D x (child b r 1 1 1) r u &&&
     fast p D x (child b r 1 (-1) (-1)) r v &&&
     fast p D x (child b r (-1) 1 (-1)) r w &&&
     fast p D x (child b r (-1) (-1) 1) r t)

theorem speed (p : Nat) (D : List Vec) (x b r : Vec) (t : Tree) :
    covered p D x b r t = fast p D x b r t := by
  induction t generalizing b with
  | leaf l => rw [covered,fast,sameScore]
  | split l u v w t a c d e => rw [covered,fast,sameScore,a,c,d,e]

end Sun273568.Triples
