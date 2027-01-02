/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Price
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Formula
public import Mathlib.Data.Finset.Sum

/-! # Syntax of tests, events, grants and shapes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones

/-- Pair constraints for a cone. -/
@[ext] structure Test where
  /-- The finite set of pair indices of the test. -/
  s : Finset ℕ
  /-- The price of the test. -/
  price : Price

/-- Atomic event. -/
inductive Atom
| cone (t : Test)
| box (b : Box)

/-- Positive lattice expressions in atoms. -/
abbrev Event := PosExpr Atom

/-- Vertical and horizontal axes with widths at a single evaluation. -/
@[ext] structure Shape where
  /-- The finite set of vertical axes. -/
  Y : Finset ℕ
  /-- The finite set of horizontal axes. -/
  Z : Finset ℕ
  /-- The width of each vertical axis. -/
  a : ℕ → ℝ
  /-- The width of each horizontal axis. -/
  c : ℕ → ℝ

/-- The axes of a shape as the disjoint union of its `Y` and `Z` axes. -/
def Shape.axes (s : Shape) : Finset (ℕ ⊕ ℕ) :=
  s.Y.disjSum s.Z

/-- The width of each axis of a shape: `a` on vertical axes and `c` on horizontal ones. -/
def Shape.width (s : Shape) : ℕ ⊕ ℕ → ℝ := Sum.elim s.a s.c

/-- Pairing and matching of labels. -/
@[ext] structure Pairing (Λ : Type*) where
  /-- The finite set of pair indices. -/
  s : Finset ℕ
  /-- The index matched to each pair index. -/
  j : ℕ → ℕ
  /-- The map on labels attached to each index. -/
  tag : ℕ → Λ → Λ

/-- Data for simultaneous generation by rectangles. Pair index = vertical. -/
@[ext] structure Grant (Λ : Type*) where
  /-- The box of the grant. -/
  b : Box
  /-- The label chosen for each pair index. -/
  g : ℕ → Λ
  /-- The real `y` value for each pair index. -/
  y : ℕ → ℝ
  /-- The real `z` value for each pair index. -/
  z : ℕ → ℝ

variable {Λ : Type*}

/-- The cap function of axis `i` and its partner `p.j i`, from the widths of the shape. -/
def Shape.cap (s : Shape) (p : Pairing Λ) (i : ℕ) : ℝ → ℝ :=
  Cones.cap (s.a i) (s.c (p.j i))

/-- Pairing allowed on axis sets. Further hypotheses on the `tag`s for
specific applications are separate (e.g. that they are signed translations). -/
structure Pairing.Valid (p : Pairing Λ) (Y Z : Finset ℕ) : Prop where
  left : p.s ⊆ Y
  right : ∀ i ∈ p.s, p.j i ∈ Z
  inj : Set.InjOn p.j p.s

/-- The test's pairs lie in `s` and its price is valid on the band of `B`. -/
structure Test.Valid (t : Test) (B : Box) (s : Finset ℕ) : Prop where
  sub : t.s ⊆ s
  price : t.price.Valid B.band

/-- A cone atom is valid if its test is valid; a box atom if its box lies in `B`. -/
def Atom.Valid (e : Atom) (B : Box) (s : Finset ℕ) : Prop :=
  match e with
  | .cone t => t.Valid B s
  | .box b => b ≤ B

/-- Every atom occurring in the event is valid. -/
def Event.Valid (e : Event) (B : Box) (s : Finset ℕ) : Prop :=
  ∀ v ∈ e.vars, v.Valid B s

/-- The grant's box lies in `B` and its depths are nonnegative on `s`. -/
structure Grant.Valid (r : Grant Λ) (B : Box) (s : Finset ℕ) : Prop where
  sub : r.b ≤ B
  y : ∀ i ∈ s, 0 ≤ r.y i
  z : ∀ i ∈ s, 0 ≤ r.z i

/-- The sum over `i` in `s` of `exp t * r.y i + r.z i`. -/
def Grant.cost (r : Grant Λ) (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, (Real.exp t * r.y i + r.z i)

/-- Test granted throughout subbox. -/
def Test.Allows (t : Test) (r : Grant Λ) : Prop :=
  ∀ x ∈ r.b.cell.closed, r.cost t.s x.1 ≤ t.price.surplus x

/-- A cone atom allows a grant if its test does; a box atom if the grant's box lies in it. -/
def Atom.Allows (e : Atom) (r : Grant Λ) : Prop :=
  match e with
  | .cone t => t.Allows r
  | .box b => r.b ≤ b

/-- Event granted by simultaneous inequalities in some clause. -/
def Event.Allows (e : Event) (r : Grant Λ) : Prop :=
  e.interpret fun v => v.Allows r

/-- Allowed rectangle for event at the root. -/
def Event.Generator (e : Event) (B : Box) (s : Finset ℕ) (r : Grant Λ) : Prop :=
  r.Valid B s ∧ e.Allows r

/-- The sum of the coordinates `n i` over the test's pairs is at most the price surplus at `x`. -/
def Test.Holds (t : Test) (x : ℝ × ℝ) (n : ℕ → ℝ) : Prop :=
  ∑ i ∈ t.s, n i ≤ t.price.surplus x

/-- A cone atom holds if its test does; a box atom if `x` lies in the half-open cell of the box. -/
def Atom.Holds (e : Atom) (x : ℝ × ℝ) (n : ℕ → ℝ) : Prop :=
  match e with
  | .cone t => t.Holds x n
  | .box b => x ∈ b.cell.half

/-- The truth of the event at `x`, `n`, interpreting its lattice expression propositionally. -/
def Event.Holds (e : Event) (x : ℝ × ℝ) (n : ℕ → ℝ) : Prop :=
  e.interpret fun v => v.Holds x n

end OAI.NumberTheory.BSD.RADCOM.Cones
