/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Cotangent
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FunProp

/-! # The geometric problem

The plane is the complex plane. A region is a nonempty finite union
of closed triangles. There is no constraint on the way those triangles
meet within a region. A regular polygon is the closed fan from its centre.
-/
@[expose] public section

namespace FourTranslations
open scoped ComplexConjugate Real
noncomputable section

/-- The oriented planar cross product in complex coordinates. -/
def cross (a b : ℂ) : ℝ := (conj a * b).im

theorem cross_def (a b : ℂ) : cross a b = a.re * b.im - a.im * b.re := by
  simp [cross, Complex.mul_im, sub_eq_add_neg]

theorem cross_comm (a b : ℂ) : cross a b = -cross b a := by
  simp only [cross_def]; ring

@[simp] theorem cross_self (a : ℂ) : cross a a = 0 := by rw [cross_def]; ring
@[simp] theorem cross_zero (a : ℂ) : cross a 0 = 0 := by simp [cross]
@[simp] theorem zero_cross (a : ℂ) : cross 0 a = 0 := by simp [cross]
@[simp] theorem cross_neg (a b : ℂ) : cross a (-b) = -cross a b := by simp [cross]
@[simp] theorem neg_cross (a b : ℂ) : cross (-a) b = -cross a b := by simp [cross]

theorem cross_add (a b c : ℂ) : cross a (b + c) = cross a b + cross a c := by
  simp [cross, mul_add]
theorem cross_sub (a b c : ℂ) : cross a (b - c) = cross a b - cross a c := by
  simp [cross, mul_sub]
theorem cross_smul (a b : ℂ) (r : ℝ) : cross a (r • b) = r * cross a b := by
  simp [cross]; ring

theorem cross_mul (u a b : ℂ) :
    cross (u * a) (u * b) = ‖u‖^2 * cross a b := by
  rw [cross, cross, map_mul, show conj u * conj a * (u * b) = u * conj u * (conj a * b) by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- Oriented area of a triangle, doubled. -/
def turn (a b c : ℂ) := cross (b - a) (c - a)

theorem turn_cyc (a b c : ℂ) : turn a b c = turn b c a := by
  simp only [turn, cross_def, Complex.sub_re, Complex.sub_im]; ring

theorem turn_shift (a b c t : ℂ) : turn (a + t) (b + t) (c + t) = turn a b c := by
  simp [turn]

/-- The intersection of the three closed left half-planes of an oriented triangle. -/
def triangle (a b c : ℂ) : Set ℂ :=
  {x | 0 ≤ turn a b x ∧ 0 ≤ turn b c x ∧ 0 ≤ turn c a x}

/-- The intersection of the three open left half-planes of an oriented triangle. -/
def core (a b c : ℂ) : Set ℂ :=
  {x | 0 < turn a b x ∧ 0 < turn b c x ∧ 0 < turn c a x}

/-- A nondegenerate triangle whose vertices are ordered counterclockwise. -/
structure Face where
  /-- The first vertex in counterclockwise order. -/
  a : ℂ
  /-- The vertex following `a`. -/
  b : ℂ
  /-- The vertex following `b`. -/
  c : ℂ
  pos : 0 < turn a b c

/-- The closed region bounded by the face. -/
def Face.closed (f : Face) := triangle f.a f.b f.c
/-- The open interior of the face. -/
def Face.openSet (f : Face) := core f.a f.b f.c

/-- The union of the closed regions represented by a triangle list. -/
def region (faces : List Face) : Set ℂ := {x | ∃ f ∈ faces, x ∈ f.closed}

/-- The set is a union of a nonempty finite list of oriented closed triangles. -/
def Polygonal (P : Set ℂ) : Prop := ∃ l : List Face, l ≠ [] ∧ P = region l

/-- Translation by the specified vector. -/
def shift (v : ℂ) (P : Set ℂ) : Set ℂ := {x | x - v ∈ P}

/-- The pieces cover the region and distinct pieces have disjoint interiors. -/
structure Tiles {ι : Type} (P : Set ℂ) (U : ι → Set ℂ) : Prop where
  covers (x : ℂ) : x ∈ P ↔ ∃ i, x ∈ U i
  separate (i j : ι) (x : ℂ) : x ∈ interior (U i) → x ∈ interior (U j) → i = j

/-- Count distinct vectors, with one nonempty polygonal region per vector. -/
def Moves (P Q : Set ℂ) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℂ) (U : ι → Set ℂ),
    Nonempty ι ∧ Fintype.card ι ≤ k ∧ Function.Injective v ∧
    (∀ i, Polygonal (U i)) ∧ Tiles P U ∧ Tiles Q (fun i => shift (v i) (U i))

/-- The displacement from the center to the `i`th vertex. -/
def radial (n : ℕ) (r : ℂ) (i : ℕ) := r * step n ^ i
/-- The directed displacement between consecutive polygon vertices. -/
def side (n : ℕ) (r : ℂ) (i : ℕ) := radial n r (i + 1) - radial n r i

/-- The union of the closed triangles in the polygon's fan. -/
def regular (n : ℕ) (o r : ℂ) : Set ℂ :=
  {x | ∃ i < n, x ∈ triangle o (o + radial n r i) (o + radial n r (i + 1))}

/-- Sum of the areas of the congruent fan triangles. -/
def area (n : ℕ) (r : ℂ) : ℝ :=
  n * cross r (radial n r 1) / 2

/-- Both polygons may be positioned freely before the translations are chosen. -/
def Admits (m n : ℕ) (A : ℝ) (k : ℕ) : Prop :=
  ∃ c r d s : ℂ, r ≠ 0 ∧ s ≠ 0 ∧ area m r = A ∧ area n s = A ∧
    Moves (regular m c r) (regular n d s) k

end
end FourTranslations
