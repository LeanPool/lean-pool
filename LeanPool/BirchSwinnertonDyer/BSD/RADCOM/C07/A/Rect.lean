/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Net

/-!
# Rectangles

A rectangle on any axes, as opposed to a paired generator
(`Grant` + subset of pairs).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

/-- A rectangle given by a box, a finite set of axes, and a label and depth on each axis. -/
@[ext] structure Rect (Λ : Type*) where
  /-- The box of the rectangle. -/
  b : Box
  /-- The set of axes used by the rectangle. -/
  axes : Finset (ℕ ⊕ ℕ)
  /-- The label on each axis. -/
  g : ℕ ⊕ ℕ → Λ
  /-- The depth on each axis. -/
  d : ℕ ⊕ ℕ → ℝ

variable {Λ L : Type*}

/-- The rectangle's box lies in `B`, its axes lie in `A`, and its depths are nonnegative. -/
structure Rect.Valid (r : Rect Λ) (B : Box) (A : Finset (ℕ ⊕ ℕ)) : Prop where
  sub : r.b ≤ B
  axes : r.axes ⊆ A
  nonneg : ∀ i ∈ r.axes, 0 ≤ r.d i

/-- The cut of an arbitrary rectangle in a net, built from its box and packets. -/
def Net.anyRect [Lattice L] (n : Net Λ L) (r : Rect Λ) : L :=
  packetRect (n.box r.b) n.packet r.axes r.g r.d

/-- The axes of the pairs in `s`: the vertical axes `s` and their horizontal partners. -/
def Pairing.axes (p : Pairing Λ) (s : Finset ℕ) : Finset (ℕ ⊕ ℕ) :=
  s.disjSum (s.image p.j)

/-- Inverse at used axes. -/
def Pairing.inv (p : Pairing Λ) : ℕ → ℕ :=
  Function.invFunOn p.j p.s

/-- The rectangle on the axes of `s` corresponding to a paired grant. -/
def Grant.toRect (r : Grant Λ) (p : Pairing Λ) (s : Finset ℕ) : Rect Λ where
  b := r.b
  axes := p.axes s
  g := Sum.elim r.g fun j => p.tag (p.inv j) (r.g (p.inv j))
  d := Sum.elim r.y fun j => r.z (p.inv j)

end OAI.NumberTheory.BSD.RADCOM.Cones
