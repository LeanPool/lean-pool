/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.JacobiJet
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Native Trace Norm

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.NativeTraceNorm
open Matrix Algebra Module
variable {R k E ι : Type*} [CommRing R] [Field k] [Field E]
    [Algebra R k] [Algebra R E] [Algebra k E]
    [Fintype ι] [DecidableEq ι]
variable (d : Derivation R k k) (D : Derivation R E E)
    (hExt : ∀ t : k, D (algebraMap k E t) = algebraMap k E (d t))
    (b : Basis ι k E)
include hExt
private theorem d_smul (r : k) (z : E) :
    D (r • z)=d r • z+r • D z := by
  simp only [Algebra.smul_def,D.leibniz,hExt,Algebra.algebraMap_self_apply]
  ring

/-- The basis matrix whose columns are the coordinates of the derived basis vectors. -/
@[expose] def conn : Matrix ι ι k := fun i j => b.repr (D (b j)) i

omit [DecidableEq ι] in
private theorem d_coord (z : E) (i : ι) :
    b.repr (D z) i = d (b.repr z i)+∑ j,conn D b i j*b.repr z j := by
  classical
  have hz := congrArg D (b.sum_repr z)
  rw [map_sum] at hz
  simp only [d_smul d D hExt,Finset.sum_add_distrib] at hz
  have hh := congrArg (b.coord i) hz.symm
  simp only [map_add,map_sum,map_smul,Basis.coord_apply,smul_eq_mul,Basis.repr_self_apply] at hh
  simpa [conn,mul_comm] using hh

private theorem d_repr_matrix (z : E) :
    (leftMulMatrix b z).map d=leftMulMatrix b (D z) +
      leftMulMatrix b z*conn D b - conn D b*leftMulMatrix b z := by
  apply Matrix.ext; intro i j
  have h := d_coord d D hExt b (z*b j) i
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,Finsupp.add_apply] at h
  have hz := congrFun (leftMulMatrix_mulVec_repr b z (D (b j))) i
  change (∑ s, leftMulMatrix b z i s * conn D b s j)=b.repr (z*D (b j)) i at hz
  simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,
    leftMulMatrix_eq_repr_mul] at hz ⊢
  rw [mul_comm (b j) (D z),← hz] at h
  linear_combination -h

include b

omit [Fintype ι] [DecidableEq ι] in
/-- Indexed exact trace transport for an extension of derivations, without a
Galois-normality premise or a choice of conjugates. -/
theorem d_trace [Finite ι] (z : E) :
    d (Algebra.trace k E z)=Algebra.trace k E (D z) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace b,AddMonoidHom.map_trace,
    d_repr_matrix d D hExt b,Matrix.trace_sub,Matrix.trace_add,
    Matrix.trace_mul_comm (leftMulMatrix b z) (conn D b)]
  exact add_sub_cancel_right _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The exact norm derivative in the same extension, for the same element.
This is the finite descent preserving each individual multiplicity/order. -/
theorem d_norm [Finite ι] (z : E) (hn : z ≠ 0) :
    d (Algebra.norm k z)=Algebra.norm k z*Algebra.trace k E (D z/z) := by
  classical
  let _ := Fintype.ofFinite ι
  let U := leftMulMatrix b z
  let V := leftMulMatrix b z⁻¹
  let A := conn D b
  let W := leftMulMatrix b (D z/z)
  have uv : U*V=1 := by
    change leftMulMatrix b z*leftMulMatrix b z⁻¹=1
    rw [←map_mul,mul_inv_cancel₀ hn,map_one]
  have uw : U*W=leftMulMatrix b (D z) := by
    change leftMulMatrix b z*leftMulMatrix b (D z/z)=_
    rw [←map_mul,mul_comm z,div_mul_cancel₀ _ hn]
  have hm : U.map d=U*(W+A-V*A*U) := by
    rw [mul_sub,mul_add,uw,←Matrix.mul_assoc,←Matrix.mul_assoc,uv,one_mul]
    exact d_repr_matrix d D hExt b z
  have tr : (W+A-V*A*U).trace=W.trace := by
    rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_mul_cycle,uv,one_mul,add_sub_cancel_right]
  rw [Algebra.norm_eq_matrix_det b,Algebra.trace_eq_matrix_trace b]
  exact (JacobiJet.jacobi_of_right_factor d U _ hm).trans (congrArg (U.det*·) tr)

end C179Ax.NativeTraceNorm
