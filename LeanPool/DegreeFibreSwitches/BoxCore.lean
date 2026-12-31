/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Four-cycle switches in an integer box

Each unordered pair is stored in increasing order, with one list entry
per copy. Capacities on the other ordered pairs are immaterial.
-/

@[expose] public section
namespace DegreeBox

/-- A pair of vertex labels. The predicate `Clean` requires increasing endpoints. -/
abbrev Edge (n : Nat) := Fin n × Fin n
/-- A list of edge copies, with repeated entries representing parallel edges. -/
abbrev Graph (n : Nat) := List (Edge n)
/-- The number of copies allowed above the lower bound for each pair of labels. -/
abbrev Caps (n : Nat) := Edge n → Nat

variable {n : Nat}

/-- Sort the two labels to encode an unordered pair. -/
def edge (a b : Fin n) : Edge n := if a.val ≤ b.val then (a,b) else (b,a)

/-- Increasing endpoints enforce the absence of loops. Copies are allowed. -/
def Clean (G : Graph n) : Prop := ∀ e ∈ G, e.1.val < e.2.val

/-- Number of copies incident to a given vertex. -/
def deg (G : Graph n) (v : Fin n) : Nat :=
  (G.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length

/-- Equality of labelled degrees. -/
def Same (X Y : Graph n) : Prop := ∀ v, deg X v = deg Y v

/-- A residual state, after subtracting all the lower bounds. -/
def Fits (c : Caps n) (X : Graph n) : Prop := Clean X ∧ ∀ e, X.count e ≤ c e

/-- State of the original box with lower multiset L and width function c. -/
def InBox (L : Graph n) (c : Caps n) (X : Graph n) : Prop :=
  Clean X ∧ ∀ e, L.count e ≤ X.count e ∧ X.count e ≤ L.count e + c e

/-- Remove one copy of ab and de, then insert one copy of bd and ea. -/
def Switch (X Y : Graph n) : Prop :=
  ∃ (a b d e : Fin n) (U : Graph n), [a,b,d,e].Nodup ∧
    X.Perm (edge a b :: edge d e :: U) ∧ Y.Perm (edge b d :: edge e a :: U)

/-- Paths stay inside the specified set of states. Permuting copies costs no move. -/
inductive Reach (P : Graph n → Prop) : Graph n → Graph n → Prop where
  /-- A permutation of edge copies connects two admissible presentations of the same graph. -/
  | perm {X Y} : P X → P Y → X.Perm Y → Reach P X Y
  /-- One square switch connects its endpoints when both satisfy `P`. -/
  | step {X Y} : P X → P Y → Switch X Y → Reach P X Y
  /-- Join two reachability witnesses at a common intermediate state. -/
  | trans {X Y Z} : Reach P X Y → Reach P Y Z → Reach P X Z

/-- No unordered pair appears on both lists. -/
def Apart {α : Type} (R B : List α) : Prop := ∀ e ∈ R, e ∉ B

/-- Remove the entire common multiset. The remaining copy count is the full
    sum of absolute coordinate differences, with each unordered pair counted once. -/
def Within (X Y : Graph n) (k : Nat) : Prop :=
  ∃ U R B : Graph n, X.Perm (U ++ R) ∧ Y.Perm (U ++ B) ∧
    Apart R B ∧ R.length + B.length ≤ k

/-- Some labelled degree fibre has a disconnected pair of discrepancy at most k. -/
def Broken (P : Graph n → Prop) (k : Nat) : Prop :=
  ∃ X Y, P X ∧ P Y ∧ Same X Y ∧ ¬ Reach P X Y ∧ Within X Y k

/-- The elements at positions 0, 2, 4, ... . -/
def evens {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evens xs

/-- The elements at positions 1, 3, 5, ... . -/
def odds {α : Type} (l : List α) : List α := evens l.tail

/-- Traversed edges from a via the displayed internal vertices to b. -/
def walk (a : Fin n) (w : List (Fin n)) (b : Fin n) : Graph n :=
  match w with
  | [] => [edge a b]
  | x :: xs => edge a x :: walk x xs b

/-- A simple even cycle with no odd-distance chord. The alternating
    classes can have internal support edges. -/
def Hole (c : Caps n) (a : Fin n) (w : List (Fin n)) : Prop :=
  (a :: w).Nodup ∧ 6 ≤ w.length + 1 ∧ w.length % 2 = 1 ∧
  Fits c (walk a w a) ∧
  ∀ s ∈ evens (a :: w), ∀ t ∈ odds (a :: w), 0 < c (edge s t) →
    edge s t ∈ walk a w a

/-- A pair of odd closed trails in the box truncated at two copies.
    Both start at a and may return there internally. Outside a the
    vertex sets are disjoint, with no support edge between them. -/
def Separated (c : Caps n) (a : Fin n) (u v : List (Fin n)) : Prop :=
  u.length % 2 = 0 ∧ v.length % 2 = 0 ∧
  Fits (fun e => min (c e) 2) (walk a u a ++ walk a v a) ∧
  ∀ s ∈ u, s ≠ a → ∀ t ∈ v, t ≠ a → s ≠ t ∧ c (edge s t) = 0

/-- At least one of the two obstruction families has a witness within the budget. -/
def Obstruction (c : Caps n) (k : Nat) : Prop :=
  (∃ a w, Hole c a w ∧ w.length + 1 ≤ k) ∨
  (∃ a u v, Separated c a u v ∧ u.length + v.length + 2 ≤ k)

end DegreeBox
