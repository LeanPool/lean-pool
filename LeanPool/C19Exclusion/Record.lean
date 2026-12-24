/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Paths

/-! # Ordered response of the two live fields -/

@[expose] public section

noncomputable section

namespace C19Bell.SharedCorner
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip overlap)
open LeanDirac (UniformCell2)
open Whole (atD atD_ne_second routeWeight)

theorem first_area (u v : UniformCell2) (d : C19Neighbor) (p : atD d ≠ tip 8) (j : Fin 3) :
    areaLap (seed u v) (atD d) j - areaLap (seed u 0) (atD d) j =
    -(routeWeight d : ℂ) * wedge Receiver.axial (Action.lift2 v) j := by
  have q := atD_ne_second d
  unfold areaLap InfiniteDynamics.W lap scalarC19Laplacian routeWeight
  rw [← Finset.sum_sub_distrib,Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  change (c19Weight e : ℂ) * (InfiniteDynamics.W (seed u v) (atD d) j -
      InfiniteDynamics.W (seed u v) (Count.nb (atD d) e) j) -
    (c19Weight e : ℂ) * (InfiniteDynamics.W (seed u 0) (atD d) j -
      InfiniteDynamics.W (seed u 0) (Count.nb (atD d) e) j) = _
  by_cases l : Count.nb (atD d) e = tip 1
  · fin_cases j <;> simp [InfiniteDynamics.W,seed,p,q,l,show tip 1 ≠ tip 8 by decide,
      wedge,Action.lift2]
    ring
  · simp [InfiniteDynamics.W,seed,p,q,l]

theorem relay (h : ℝ) (u v : UniformCell2) (d : C19Neighbor) (j : Fin 3) :
    InfiniteDynamics.W (flow h u v 2) (atD d) j - InfiniteDynamics.W (flow h u 0 2) (atD d) j =
      2*(h:ℂ)^2 * (routeWeight d : ℂ) * wedge Receiver.axial (Action.lift2 v) j := by
  by_cases p : atD d = tip 8
  · have z : routeWeight d = 0 := by
      have e : ∀ i, Count.nb (tip 8) i ≠ tip 1 := by decide
      simp [routeWeight,p,e]
    have a := occupied h u v
    simp only [cell,Prod.mk.injEq] at a
    simp [InfiniteDynamics.W,p,z,a.1,a.2]
  have q := atD_ne_second d
  have z (a b : UniformCell2) : (seed a b).psi (atD d) = 0 := by simp [seed,p,q]
  have r (i : Fin 3) := sub_eq_iff_eq_add.mp (first_area u v d p i)
  simp only [InfiniteDynamics.W,vacant h u v _ p q,vacant h u 0 _ p q]
  rw [second,second]
  have ax (a b : UniformCell2) : (seed a b).chi (atD d) = Receiver.axial := rfl
  fin_cases j <;> simp only [wedge,C19Born.next,advance,gradP,
    InfiniteDynamics.matterGradient,z,ax,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj,r] <;>
    norm_num [Receiver.axial,wedge,Action.lift2,map_ofNat] <;> ring

theorem opposite_area (h : ℝ) (u v : UniformCell2) (j : Fin 3) :
    areaLap (flow h u v 2) (tip 0) j - areaLap (flow h u 0 2) (tip 0) j =
      -16*(h:ℂ)^2 * wedge Receiver.axial (Action.lift2 v) j := by
  have c : InfiniteDynamics.W (flow h u v 2) (tip 0) =
      InfiniteDynamics.W (flow h u 0 2) (tip 0) := by
    simp only [InfiniteDynamics.W,(early h u v).1,(early h u v).2,
      (early h u 0).1,(early h u 0).2]
  unfold InfiniteDynamics.W at c
  have w : ∑ d : C19Neighbor, (c19Weight d : ℂ) * (routeWeight d : ℂ) = 8 := by
    exact_mod_cast Whole.weights
  unfold areaLap InfiniteDynamics.W lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib]
  trans (∑ d : C19Neighbor, (c19Weight d : ℂ) * (routeWeight d : ℂ)) *
    (-2*(h:ℂ)^2 * wedge Receiver.axial (Action.lift2 v) j)
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    have r := relay h u v d j
    unfold InfiniteDynamics.W at r
    unfold atD Count.nb at r
    dsimp only
    rw [c]
    linear_combination -(c19Weight d : ℂ) * r
  · rw [w]
    ring

end C19Bell.SharedCorner

namespace C19Bell.SharedCorner
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip overlap)
open LeanDirac (UniformCell2)
open Arrival (memory)
open scoped ComplexConjugate

/-- Difference of the matter fields with the second launch present and absent. -/
def changeP (h : ℝ) (u v : UniformCell2) :=
  (flow h u v 3).psi (tip 0) - (flow h u 0 3).psi (tip 0)

/-- Difference of the axial substrate entries with and without the second launch. -/
def changeC (h : ℝ) (u v : UniformCell2) :=
  (flow h u v 3).chi (tip 0) 2 - (flow h u 0 3).chi (tip 0) 2

/-- Ordered matter area at the common sampling site. -/
def record (h : ℝ) (u v : UniformCell2) :=
  memory (flow h u v 2) (flow h u v 3) (tip 0)

private theorem splitArea (h : ℝ) (u v : UniformCell2) (j : Fin 3) :
    areaLap (flow h u v 2) (tip 0) j =
      -16*(h:ℂ)^2 * wedge Receiver.axial (Action.lift2 v) j +
      areaLap (flow h u 0 2) (tip 0) j :=
  sub_eq_iff_eq_add.mp (opposite_area h u v j)

private theorem third (h : ℝ) (u v : UniformCell2) :
    flow h u v 3 = C19Born.next h (flow h u v 1) (flow h u v 2) :=
  unique_step (live h u v 1) (next_step h _ _)

theorem matter (h : ℝ) (u v : UniformCell2) :
    changeP h u v = Corner.times (32*(h:ℂ)^4) (Action.lift2 v) := by
  have z (b : UniformCell2) : (flow h u b 1).psi (tip 0) = 0 := by
    change (seed u b).psi (tip 0) = _
    simp [seed,show tip 0 ≠ tip 8 by decide,show tip 0 ≠ tip 1 by decide]
  unfold changeP
  rw [third h u v,third h u 0]
  funext j
  simp only [Pi.sub_apply,C19Born.next,advance,gradP,z]
  rw [(early h u v).1,(early h u v).2,(early h u 0).1,(early h u 0).2]
  fin_cases j <;> simp only [InfiniteDynamics.matterGradient,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj] <;>
    norm_num [splitArea h u v,Receiver.axial,Action.lift2,wedge,Corner.times,map_ofNat] <;> ring

theorem substrate (h : ℝ) (u v : UniformCell2) :
    changeC h u v = 128/19*(h:ℂ)^6 * overlap u v := by
  unfold changeC
  rw [third h u v,third h u 0]
  have z (b : UniformCell2) : (flow h u b 1).chi (tip 0) = Receiver.axial := rfl
  simp only [C19Born.next,advance,gradC,same_lap h u v,z]
  rw [(early h u v).1,(early h u v).2,(early h u 0).1,(early h u 0).2]
  simp only [InfiniteDynamics.regulatorGradient,c3Add,LeanDirac.c3Add,
      c3ScaleReal,LeanDirac.c3ScaleReal,adj]
  rw [splitArea h u v 1,splitArea h u v 2]
  norm_num [wedge,Receiver.axial,Corner.times,Action.lift2,overlap,map_ofNat]
  ring

theorem recorded (h : ℝ) (u v : UniformCell2) :
    record h u v = 128*(h:ℂ)^6 * Exchange.det u v := by
  have l : Arrival.along u ((flow h u 0 3).psi (tip 0)) := by
    rw [alone]
    exact Arrival.locked h u 0 (by simp [Exchange.det]) 3 (tip 0 - tip 3)
  have m := sub_eq_iff_eq_add.mp (matter h u v)
  unfold record memory
  rw [m,(early h u v).2]
  simp only [wedge,Corner.times,Pi.add_apply,Action.lift2,Exchange.det]
  unfold Arrival.along at l
  linear_combination 4*(h:ℂ)^2 * l

theorem read (h : ℝ) (u v : UniformCell2) (d : Bool) (k : LeanDirac.LatticeMomentum) :
    Creation.electron d k (Receiver.transverse (changeP h u v)) =
      fun j => (32*(h:ℂ)^4) * Creation.electron d k v j := by
  rw [matter]
  have e : Receiver.transverse (Corner.times (32*(h:ℂ)^4) (Action.lift2 v)) =
      fun j => (32*(h:ℂ)^4)*v j := by
    funext j
    fin_cases j <;> rfl
  rw [e,Whole.electron_linear]

end C19Bell.SharedCorner

namespace C19Bell.SharedCorner
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip overlap)
open LeanDirac (UniformCell2)
open scoped ComplexConjugate
open SpinTest (partner)

theorem record_self (h : ℝ) (u : UniformCell2) : record h u u = 0 := by
  rw [recorded, Exchange.repeated, mul_zero]

theorem record_swap (h : ℝ) (u v : UniformCell2) : record h v u = -record h u v := by
  rw [recorded, recorded]
  unfold Exchange.det
  ring

theorem record_partner_ne_zero {h : ℝ} (hh : 0 < h) {u : UniformCell2} (hu : u ≠ 0) :
    record h u (partner u) ≠ 0 := by
  rw [recorded, SpinTest.partner_determinant]
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr hh.ne')))
    (Complex.ofReal_ne_zero.mpr (Angles.size_pos hu).ne')

theorem order (h : ℝ) (u v : UniformCell2) :
    record h v u = -record h u v ∧ changeC h v u = conj (changeC h u v) ∧
    changeP h u v = changeP h 0 v ∧ changeP h v u = changeP h 0 u := by
  refine ⟨record_swap h u v,?_,(matter h u v).trans (matter h 0 v).symm,
    (matter h v u).trans (matter h 0 u).symm⟩
  rw [substrate,substrate]
  simp only [map_mul,map_div₀,map_pow,Complex.conj_ofReal,map_ofNat]
  congr 1
  simp [overlap,mul_comm]

theorem arrives {h : ℝ} (hh : 0 < h) (u : UniformCell2) {v : UniformCell2}
    (hv : v ≠ 0) (c : Bool) (k : LeanDirac.LatticeMomentum) :
    Creation.electron c k (Receiver.transverse (changeP h u v)) ≠ 0 := by
  rw [read]
  obtain ⟨j,e⟩ := Function.ne_iff.mp (Whole.nonzero c k hv)
  have z : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have scale : (32:ℂ)*(h:ℂ)^4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 z)
  exact fun eq => mul_ne_zero scale e (congrFun eq j)

/-- Same-spin and opposite-spin controls on precisely the same
geometry and time layers. The nonzero signals are differences
from freely evolved controls, not occupation counts. -/
theorem controls {h : ℝ} (hh : 0 < h) {u : UniformCell2} (hu : u ≠ 0)
    (c : Bool) (k : LeanDirac.LatticeMomentum) :
    record h u u = 0 ∧ record h u (partner u) ≠ 0 ∧
    record h (partner u) u = -record h u (partner u) ∧
    changeC h u u ≠ 0 ∧ changeC h u (partner u) = 0 ∧
    Creation.electron c k (Receiver.transverse (changeP h u u)) ≠ 0 ∧
    Creation.electron c k (Receiver.transverse (changeP h u (partner u))) ≠ 0 := by
  have z : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have sz : (Angles.size u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Angles.size_pos hu).ne'
  have self : overlap u u = (Angles.size u:ℂ) := by
    simp only [overlap,Angles.size,LeanDirac.uniformCell2Density,Fin.sum_univ_two,
      Complex.ofReal_add,← Complex.mul_conj]
    ring
  have oth : overlap u (partner u) = 0 := by
    simp [overlap,partner]
    ring
  have e : partner u ≠ 0 := by
    intro zero
    have r := SpinTest.partner_determinant u
    rw [zero] at r
    apply sz
    simp [← r,Exchange.det]
  refine ⟨record_self h u,record_partner_ne_zero hh hu,record_swap h u (partner u),?_,?_,
    arrives hh u hu c k,arrives hh u e c k⟩
  · rw [substrate,self]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 z)) sz
  · rw [substrate,oth,mul_zero]

end C19Bell.SharedCorner
