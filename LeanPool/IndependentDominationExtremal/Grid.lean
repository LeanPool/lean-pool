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

/-- Every vertex is reachable from every other vertex by a finite walk. -/
def connected {V : Type} (A : V → V → Prop) : Prop :=
  ∀ x y, Reach A x y

namespace Grid
/-- Labels for the eight rows and columns of the extremal construction. -/
abbrev K := Fin 8
/-- A copy of a grid point or a labelled vertex of one of the two cliques. -/
inductive Vertex (t : Nat) where
  | grid (i j : K) (k : Fin t)
  | side (b : Bool) (a : K) (k : Fin (20*t))

variable {t : Nat}
/-- Enumerate the eight labels in increasing order. -/
def tags : List K := List.finRange 8
/-- A label hides a coordinate if their sum modulo eight is zero, one or two. -/
def hidden (i j : K) : Prop := (i.val + j.val) % 8 < 3
/-- Read the row on the false side and the column on the true side. -/
def coord (b : Bool) (i j : K) : K := if b then j else i
/-- The residue a minus i modulo eight. -/
def back (i : K) (a : Nat) : K := ⟨(8 + a - i.val) % 8, Nat.mod_lt _ (by decide)⟩
/-- Enumerate all t copies of each of the sixty-four grid points. -/
def grids (t : Nat) : List (Vertex t) :=
  tags.flatMap (fun i => tags.flatMap (fun j => (List.finRange t).map (.grid i j)))
/-- Enumerate the 20t copies of each label on side b. -/
def sides (t : Nat) (b : Bool) : List (Vertex t) :=
  tags.flatMap (fun a => (List.finRange (20*t)).map (.side b a))
/-- List the grid vertices followed by both cliques. -/
def vertices (t : Nat) : List (Vertex t) :=
  grids t ++ sides t false ++ sides t true

/-- Select the grid vertices whose two coordinates satisfy P and Q respectively. -/
def rect (P Q : K → Prop) : Vertex t → Prop
  | .grid i j _ => P i ∧ Q j
  | .side .. => False

/-- Select the vertices on side b whose label satisfies P. -/
def part (b : Bool) (P : K → Prop) : Vertex t → Prop
  | .side c a _ => b = c ∧ P a
  | .grid .. => False

/-- Select all copies of grid points, excluding the cliques. -/
def isGrid : Vertex t → Prop
  | .grid .. => True
  | .side .. => False

/-- Vertices on each side form a clique and see the grid points their labels do not hide. -/
def adj : Vertex t → Vertex t → Prop
  | .grid .., .grid .. => False
  | .grid i j _, .side b a _ => ¬ hidden (coord b i j) a
  | .side b a _, .grid i j _ => ¬ hidden (coord b i j) a
  | .side b a k, .side c d l => b = c ∧ ¬ (a = d ∧ k = l)

/-- A vertex whose degree in this construction is maximal. -/
def top (x : Vertex t) : Prop :=
  ∀ y, sz (vertices t) (adj y) ≤ sz (vertices t) (adj x)

end Grid
end MaxInd
