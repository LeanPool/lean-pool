/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Basic

/-! The equality family. Label j is hidden from coordinate i if i+j is
0, 1 or 2 modulo eight. Reflecting i reverses the usual cyclic indexing. -/

@[expose] public section
namespace MaxInd

/-- Reachability in a graph, including paths of length zero. -/
inductive Reach {V : Type} (A : V → V → Prop) (x : V) : V → Prop where
  | refl : Reach A x x
  | step {y z : V} : Reach A x y → A y z → Reach A x z

def connected {V : Type} (A : V → V → Prop) : Prop :=
  ∀ x y, Reach A x y

namespace Grid
abbrev K := Fin 8
inductive Vertex (t : Nat) where
  | grid (i j : K) (k : Fin t)
  | side (b : Bool) (a : K) (k : Fin (20*t))

variable {t : Nat}
def tags : List K := List.finRange 8
def hidden (i j : K) : Prop := (i.val + j.val) % 8 < 3
def coord (b : Bool) (i j : K) : K := if b then j else i
def back (i : K) (a : Nat) : K := ⟨(8 + a - i.val) % 8, Nat.mod_lt _ (by decide)⟩
def grids (t : Nat) : List (Vertex t) :=
  tags.flatMap (fun i => tags.flatMap (fun j => (List.finRange t).map (.grid i j)))
def sides (t : Nat) (b : Bool) : List (Vertex t) :=
  tags.flatMap (fun a => (List.finRange (20*t)).map (.side b a))
def vertices (t : Nat) : List (Vertex t) :=
  grids t ++ sides t false ++ sides t true

def rect (P Q : K → Prop) : Vertex t → Prop
  | .grid i j _ => P i ∧ Q j
  | .side .. => False

def part (b : Bool) (P : K → Prop) : Vertex t → Prop
  | .side c a _ => b = c ∧ P a
  | .grid .. => False

def isGrid : Vertex t → Prop
  | .grid .. => True
  | .side .. => False

def adj : Vertex t → Vertex t → Prop
  | .grid .., .grid .. => False
  | .grid i j _, .side b a _ => ¬ hidden (coord b i j) a
  | .side b a _, .grid i j _ => ¬ hidden (coord b i j) a
  | .side b a k, .side c d l => b = c ∧ ¬ (a = d ∧ k = l)

def top (x : Vertex t) : Prop :=
  ∀ y, sz (vertices t) (adj y) ≤ sz (vertices t) (adj x)

end Grid
end MaxInd
