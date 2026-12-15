/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-! # Jacobi Jet

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.JacobiJet
open Matrix TrivSqZeroExt
variable {R k ι : Type*} [CommRing R] [CommRing k] [Algebra R k] [Fintype ι] [DecidableEq ι]
local notation "T" => TrivSqZeroExt k k

private def tangent (d : Derivation R k k) : k →+* T where
  toFun x := (x,d x)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact map_add d x y
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change d (x*y)=x*d y+d x*y
      rw [d.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (d x)]

/-- Jacobi's identity over the actual differential coefficient ring; it uses
no nonsingular matrix assumption. The displayed logarithmic matrix B is
originally produced by the multiplicative representation of a field element. -/
theorem jacobi_of_right_factor (d : Derivation R k k) (M B : Matrix ι ι k)
    (h : M.map d = M * B) : d M.det=M.det*B.trace := by
  let ε : T := TrivSqZeroExt.inr 1
  let f := TrivSqZeroExt.inlHom k k
  have he : ε^2=0 := by exact (pow_two ε).trans (TrivSqZeroExt.inr_mul_inr k 1 1)
  have split : (tangent d).mapMatrix M=f.mapMatrix M+ε • f.mapMatrix (M.map d) := by
    apply Matrix.ext
    intro i j
    change (tangent d) (M i j) = f (M i j) + ε * f (d (M i j))
    apply TrivSqZeroExt.ext
    · change M i j=M i j+0*d (M i j); simp
    · change d (M i j)=0+(0*0+1*d (M i j)); simp
  have scalar : f.mapMatrix M*(ε • f.mapMatrix B)=ε • (f.mapMatrix M*f.mapMatrix B) :=
    Matrix.mul_smul (f.mapMatrix M) ε (f.mapMatrix B)
  rw [h,map_mul,←scalar,←mul_one_add] at split
  have tr : (f.mapMatrix B).trace = f B.trace := by
    change (∑ i, f (B i i))=f (∑ i,B i i)
    rw [map_sum]
  have hh := (tangent d).map_det M
  rw [split,det_mul,det_one_add_smul,he,mul_zero,add_zero,tr,←f.map_det] at hh
  have hs := congrArg TrivSqZeroExt.snd hh
  change d M.det = (M.det*(0+(B.trace*1+0*0))+0*(1+(B.trace*0))) at hs
  simpa using hs

end C179Ax.JacobiJet
