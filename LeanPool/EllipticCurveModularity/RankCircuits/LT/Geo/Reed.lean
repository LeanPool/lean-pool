/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Geo.Bfold

/-! # Quadratic data, companion matrices and tori -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

/-- The type of 2 by 2 matrices over `R`. -/
abbrev Pane (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- Regular, nonsingular companion data. -/
@[ext]
structure Reed (R : Type) [CommRing R] where
  /-- The constant coefficient `a` of the quadratic relation `x^2 = a + b * x`, a unit. -/
  a : R
  /-- The linear coefficient `b` of the quadratic relation `x^2 = a + b * x`. -/
  b : R
  unit : IsUnit a
  sep : IsUnit (b^2 + 4*a)

namespace Reed

variable (p : Reed R)

/-- Base change of the quadratic datum along a ring homomorphism `j`. -/
def map (j : R →+* S) : Reed S where
  a := j p.a
  b := j p.b
  unit := p.unit.map j
  sep := by simpa [map_ofNat] using p.sep.map j

@[simp] theorem map_a (j : R →+* S) : (p.map j).a = j p.a := rfl
@[simp] theorem map_b (j : R →+* S) : (p.map j).b = j p.b := rfl

/-- The invertible companion matrix `[[0, a], [1, b]]` of the quadratic datum. -/
def mat : GL2 R := ⟨0,p.a,1,p.b, by simpa using p.unit⟩

theorem traceDet_mat : traceDet p.mat = (p.b,-p.a) := by
  simp [traceDet,GL2.val_det,mat]

theorem map_mat (j : R →+* S) : GL2.map j p.mat = (p.map j).mat := by
  ext <;> simp [mat]

/-- Description via first column. -/
theorem column {x : Pane R} (h : Commute x (GL2.mat p.mat)) :
    x 0 1 = p.a * x 1 0 ∧ x 1 1 = x 0 0 + p.b * x 1 0 := by
  constructor
  · simpa [Matrix.mul_apply,Fin.sum_univ_two,mat] using congrArg (fun y => y 0 0) h.eq
  · simpa [Matrix.mul_apply,Fin.sum_univ_two,mat] using congrArg (fun y => y 1 0) h.eq

theorem commute {x y : GL2 R} (hx : Commute x p.mat) (hy : Commute y p.mat) :
    Commute x y := by
  obtain ⟨xb,xd⟩ := p.column (hx.map GL2.mat)
  obtain ⟨yb,yd⟩ := p.column (hy.map GL2.mat)
  simp only [GL2.mat_01,GL2.mat_10,GL2.mat_11,GL2.mat_00] at *
  unfold Commute SemiconjBy
  ext <;> simp [xb,xd,yb,yd] <;> ring

theorem zero_of_trace {x : Pane R} (h : Commute x (GL2.mat p.mat))
    (ht : x.trace = 0) (hs : (x * GL2.mat p.mat).trace = 0) : x = 0 := by
  obtain ⟨xb,xd⟩ := p.column h
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue, xd, mat,
    Matrix.mul_apply, GL2.mat_00, mul_zero, xb, GL2.mat_10, mul_one, zero_add, GL2.mat_01,
    GL2.mat_11] at ht hs
  have xa : x 0 0 = 0 := p.sep.mul_right_inj.mp (by
    linear_combination (2*p.a+p.b^2) * ht - p.b * hs)
  have xc : x 1 0 = 0 := p.sep.mul_right_inj.mp (by
    linear_combination 2 * hs - p.b * ht)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xa,xb,xc,xd]

/-- The centralizer in `GL2 R` of the companion matrix `p.mat`. -/
def torus : Subgroup (GL2 R) where
  carrier := {x | Commute x p.mat}
  one_mem' := Commute.one_left _
  mul_mem' := Commute.mul_left
  inv_mem' := Commute.inv_left

theorem mem {x} : x ∈ p.torus ↔ Commute x p.mat := Iff.rfl

instance : CommGroup p.torus :=
  { (inferInstance : Group p.torus) with
    mul_comm := fun x y => Subtype.ext (p.commute x.property y.property).eq }

/-- The homomorphism from the torus into `GL2 S` induced by a ring homomorphism `j`. -/
def inc (j : R →+* S) : p.torus →* GL2 S :=
  (GL2.map j).comp p.torus.subtype

theorem closed [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    IsClosed (p.torus : Set (GL2 R)) :=
  isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

instance [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace p.torus := p.closed.locallyCompactSpace

end Reed

end OAI.NumberTheory.RankCircuits.LT.Geo
