/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Native C19 definitions for the Klein-Gordon derivation -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section

/-- Three complex coordinates, presented as real and imaginary parts. The coefficient
ring also admits a first-order variation and a mixed first-order variation. -/
structure C3 (R : Type) where
  /-- First complex-coordinate pair. -/
  a : R × R
  /-- Second complex-coordinate pair. -/
  b : R × R
  /-- Third complex-coordinate pair. -/
  c : R × R

/-- Apply a binary operation coordinatewise to two three-component fields. -/
def C3.zip (f : R → S → T) (u : C3 R) (v : C3 S) : C3 T :=
  ⟨(f u.a.1 v.a.1, f u.a.2 v.a.2), (f u.b.1 v.b.1, f u.b.2 v.b.2),
    (f u.c.1 v.c.1, f u.c.2 v.c.2)⟩

/-- The zero three-component field. -/
def C3.zero [Zero R] : C3 R := ⟨(0, 0), (0, 0), (0, 0)⟩

/-- Coordinatewise subtraction of three-component fields. -/
def C3.sub [Sub R] (u v : C3 R) : C3 R := u.zip (· - ·) v

/-- The square operation used in polynomial energy expressions. -/
def square [Mul R] (x : R) : R := x * x

/-- Sum of squares of a real-imaginary coordinate pair. -/
def pairNorm [Add R] [Mul R] (z : R × R) : R := square z.1 + square z.2

/-- Total squared amplitude of a three-component field. -/
def rho [Add R] [Mul R] (u : C3 R) : R :=
  pairNorm u.a + pairNorm u.b + pairNorm u.c

/-- Complex multiplication in real-imaginary pair coordinates. -/
def cmul [Ring R] (z w : R × R) : R × R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Subtraction in real-imaginary pair coordinates. -/
def csub [Sub R] (z w : R × R) : R × R := (z.1 - w.1, z.2 - w.2)

/-- Antisymmetric cross product on three complex-coordinate pairs. -/
def cross [Ring R] (u v : C3 R) : C3 R :=
  ⟨csub (cmul u.b v.c) (cmul u.c v.b),
    csub (cmul u.c v.a) (cmul u.a v.c),
    csub (cmul u.a v.b) (cmul u.b v.a)⟩

/-- Integer coordinates of a site in the cubic lattice. -/
abbrev Site := ℤ × ℤ × ℤ

/-- A directed C19 bond carrying an integer displacement and weight. -/
structure Bond where
  /-- Integer displacement from the bond's source site. -/
  offset : Site
  /-- C19 weight, two for a face bond and one for an edge bond. -/
  weight : ℕ
  deriving DecidableEq

/-- Reverse a directed bond while retaining its weight. -/
def Bond.reverse (b : Bond) : Bond :=
  ⟨(-b.offset.1, -b.offset.2.1, -b.offset.2.2), b.weight⟩

/-- One representative from each opposite pair of C19 bonds. -/
def positiveBonds : List Bond :=
  [⟨(1, 0, 0), 2⟩, ⟨(0, 1, 0), 2⟩, ⟨(0, 0, 1), 2⟩,
   ⟨(1, 1, 0), 1⟩, ⟨(1, -1, 0), 1⟩, ⟨(1, 0, 1), 1⟩, ⟨(1, 0, -1), 1⟩,
   ⟨(0, 1, 1), 1⟩, ⟨(0, 1, -1), 1⟩]

/-- All eighteen directed face and edge bonds of the C19 stencil. -/
def directedBonds : List Bond := positiveBonds ++ positiveBonds.map Bond.reverse

/-- Translate a lattice site by a directed bond. -/
def shift (x : Site) (b : Bond) : Site :=
  (x.1 + b.offset.1, x.2.1 + b.offset.2.1, x.2.2 + b.offset.2.2)

/-- Native uniform-vacuum magnitude. -/
def chi0 : ℝ := 19

/-- Paper 45 v40.5 uses the geometrically normalized unit chi inertia.
The relation `B * kappa = chi0` therefore gives `kappa = 19` and `B = 1`. -/
def kappa : ℝ := 19

/-- Relative chi kinetic weight `chi0 / kappa`, equal to one here. -/
def chiInertia : ℝ := chi0 / kappa

/-- Native two-field state stored at one lattice site. -/
structure Cell (R : Type) where
  /-- Matter-like complex three-component field. -/
  psi : C3 R
  /-- Substrate-like complex three-component field. -/
  chi : C3 R

/-- A lattice field assigning one native cell state to every site. -/
abbrev Field (R : Type) := Site → Cell R

/-- The zero native cell state. -/
def Cell.zero [Zero R] : Cell R := ⟨C3.zero, C3.zero⟩

/-- Uniform-vacuum cell with chi aligned along its first component. -/
def vacuumCell (radius : ℝ) : Cell ℝ :=
  ⟨C3.zero, ⟨(radius, 0), (0, 0), (0, 0)⟩⟩

/-- A candidate complex polarization, orthogonal to the prepared chi direction. -/
def polarization (z : ℝ × ℝ) : Cell ℝ :=
  ⟨⟨(0, 0), z, (0, 0)⟩, C3.zero⟩

/-- Euclidean coordinate pairing on both native fields. -/
def cellPairing (u v : Cell ℝ) : ℝ :=
  let pairing := fun (x y : C3 ℝ) =>
    x.a.1*y.a.1 + x.a.2*y.a.2 + x.b.1*y.b.1 + x.b.2*y.b.2 + x.c.1*y.c.1 + x.c.2*y.c.2
  pairing u.psi v.psi + pairing u.chi v.chi

end
end KleinGordonFormal
