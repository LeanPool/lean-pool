/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The three four - sets of the loose triangle and the ordinary, unlabelled hosts. -/

@[expose] public section

noncomputable section
namespace Apex

/-- A finite hypergraph on a labelled vertex set. -/
abbrev Host (n : ℕ) := Finset (Finset (Fin n))
/-- An ordered pair of vertices, used for the private vertices of each row. -/
abbrev Pair (n : ℕ) := Fin n × Fin n

/-- The three edges of the loose triangle in order, on its nine labelled vertices. -/
def row : Fin 3 → Finset (Fin 9) := ![{0, 1, 3, 4}, {0, 2, 5, 6}, {1, 2, 7, 8}]

/-- The loose four-uniform triangle with distinct pairwise intersections. -/
def triangle : Host 9 := {row 0, row 1, row 2}

/-- The assignments to the three shared vertices and the three private pairs. -/
abbrev TriangleAssignments (n : ℕ) := (Fin n × Fin n × Fin n) × (Pair n × Pair n × Pair n)

/-- Regroup the nine labels by shared vertex and private pair. -/
def triangleAssignments (n : ℕ) : (Fin 9 → Fin n) ≃ TriangleAssignments n where
  toFun f := ((f 0, f 1, f 2), (f 3, f 4), (f 5, f 6), (f 7, f 8))
  invFun := fun ⟨⟨x, y, z⟩, p, q, r⟩ => ![x, y, z, p.1, p.2, q.1, q.2, r.1, r.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

variable {n : ℕ}

/-- Every edge of the host has the given size. -/
def Uniform (r : ℕ) (G : Host n) : Prop :=
  ∀ e ∈ G, e.card = r

/-- The map takes the three base edges to edges of the host. -/
def Hom (G : Host n) (f : Fin 9 → Fin n) : Prop :=
  ∀ e ∈ triangle, e.image f ∈ G

/-- Existence of a copy of the cone with disjoint injective base and apex images. -/
def Cone (G : Host n) (t : ℕ) : Prop :=
  ∃ f : Fin 9 ↪ Fin n, ∃ a : Fin t ↪ Fin n, (∀ i j, f i ≠ a j) ∧
    ∀ e ∈ triangle, ∀ j, insert (a j) (e.image f) ∈ G

/-- The base triangle admits four parts, one vertex from each part in every edge. -/
def Partite : Prop :=
  ∃ f : Fin 9 → Fin 4, ∀ e ∈ triangle, e.image f = Finset.univ

open scoped Classical in
/-- Number of maps preserving the three edges of the base triangle. -/
def homCount (G : Host n) : ℕ :=
  (Finset.univ.filter (Hom G)).card

/-- Ordered edge density of a four-uniform host. -/
def density (G : Host n) : ℝ := 24 * (G.card : ℝ) / (n : ℝ) ^ 4

/-- Fraction of all nine-label assignments preserving the loose triangle. -/
def triangleDensity (G : Host n) : ℝ := (homCount G : ℝ) / (n : ℝ) ^ 9

end Apex
