/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Derivative-free private-variable elimination on the actual separated recorder equation. -/

public section
noncomputable section
namespace C179Ax.LineElimination
open Polynomial Set IntermediateField
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin
variable {K F I : Type*} [Field K] [Field F] [Algebra K F] [CharZero F]
  [Fintype I] [DecidableEq I]

omit [CharZero F] in
/-- All other guest variables are algebraic over the other host variables:
nonconstant Q, not separability or a nonzero derivative at every germ, suffices. -/
theorem guest_algebraic (P Q : K[X]) (nonconst : 0 < Q.natDegree)
    (x y : F) (fit : aeval x P = aeval y Q) (G : IntermediateField K F) (hx : x ∈ G) :
    IsAlgebraic G y := by
  let u : G := ⟨x,hx⟩
  let a := aeval u P
  let f := algebraMap K G
  have val : algebraMap G F a=aeval x P := by
    exact (aeval_algHom_apply G.val u P).symm
  refine ⟨Q.map f-C a,?_,?_⟩
  · intro zero
    have h := congrArg natDegree (sub_eq_zero.mp zero)
    simp only [natDegree_map, natDegree_C] at h
    omega
  · rw [map_sub,aeval_C,val]
    rw [←aeval_eq_aeval_map (φ:=f) (IsScalarTower.algebraMap_eq K G F).symm Q y,fit,sub_self]

omit [DecidableEq I] in
/-- A rational affine dependence modulo K isolates a host/guest pair. The resulting
polynomial identity in F[T] is global in T; the proof constructs the slope and contact. -/
theorem line_of_dependence (P Q : K[X]) (nq : 0 < Q.natDegree)
    (x y : I → F) (ind : AlgebraicIndependent K x)
    (fit : ∀ i, aeval (x i) P = aeval (y i) Q)
    (u v : I → ℚ) (nonzero : ∃ i, u i ≠ 0 ∨ v i ≠ 0) (k : K)
    (relation : ∑ i, ((u i : F) * x i + (v i : F) * y i) = algebraMap K F k) :
    ∃ (j : I) (r : ℚ), v j≠0 ∧ r= -(u j/v j) ∧
      P.map (algebraMap K F)=(Q.map (algebraMap K F)).comp
        (C (r:F)*X+C (y j-(r:F)*x j)) := by
  classical
  obtain ⟨j,hj⟩ := nonzero
  let G := adjoin K (x '' {j}ᶜ)
  let E := Algebra.IsAlgebraic.toIntermediateField (Subalgebra.algebraicClosure G F)
  have isIn (z:F) : z∈E ↔ IsAlgebraic G z := Iff.rfl
  have : Algebra.IsAlgebraic G E := inferInstanceAs (Algebra.IsAlgebraic G
    (Subalgebra.algebraicClosure G F))
  have tx : Transcendental G (x j) := (Algebra.IsAlgebraic.transcendental_iff (Algebra.adjoin K (x
    '' {j}ᶜ)) G).mp
    (ind.transcendental_adjoin (s:={j}ᶜ) (by simp))
  have tr : Transcendental E (x j) := (Algebra.IsAlgebraic.transcendental_iff G E).mp tx
  let f := (algebraMap G E).comp (algebraMap K G)
  have tower : (algebraMap E F).comp f=algebraMap K F := by
    ext b; rfl
  have base (b : K) : algebraMap K F b∈E := (f b).property
  have inside (i : I) (ne : i≠j) : x i∈G :=
    subset_adjoin K _ ⟨i,by simpa using ne,rfl⟩
  let t (i : I) := (u i:F)*x i+(v i:F)*y i
  have others (i : I) (ne : i≠j) : t i∈E := by
    have h := inside i ne
    exact E.add_mem (E.mul_mem (SubfieldClass.ratCast_mem _ _) (E.algebraMap_mem ⟨_,h⟩))
      (E.mul_mem (SubfieldClass.ratCast_mem _ _) ((isIn _).mpr
        (guest_algebraic P Q nq _ _ (fit i) G h)))
  have rest : ∑ i ∈ Finset.univ.erase j, t i ∈ E := E.sum_mem (fun i hi => others i
    (Finset.ne_of_mem_erase hi))
  have iso : t j∈E := by
    have eq : t j=algebraMap K F k-∑ i ∈ Finset.univ.erase j, t i := by
      rw [eq_sub_iff_add_eq,add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ j)]; exact relation
    rw [eq]; exact E.sub_mem (base k) rest
  have outside : x j∉E := fun h => tr (isAlgebraic_algebraMap (⟨_,h⟩ : E))
  have vj : v j≠0 := by
    intro z
    have un : u j≠0 := hj.resolve_right (not_ne_iff.mpr z)
    have uf : (u j:F)≠0 := by exact_mod_cast un
    apply outside
    have e : x j=t j/(u j:F) := by simp [t,z,uf]
    rw [e];exact E.div_mem iso (SubfieldClass.ratCast_mem _ _)
  let r : ℚ := -(u j/v j)
  have vf : (v j:F)≠0 := by exact_mod_cast vj
  let h := y j-(r:F)*x j
  have eh : h=t j/(v j:F) := by
    simp only [h,r,t,Rat.cast_neg,Rat.cast_div];field_simp;ring
  let w : E := ⟨h,eh ▸ E.div_mem iso (SubfieldClass.ratCast_mem _ _)⟩
  let l : E[X] := C (r:E)*X+C w
  have hit : aeval (x j) l=y j := by simp [l,w,h]
  have identity : P.map f=(Q.map f).comp l := by
    apply (transcendental_iff_injective.mp tr)
    rw [aeval_comp,hit,←aeval_eq_aeval_map tower,←aeval_eq_aeval_map tower];exact fit j
  refine ⟨j,r,vj,rfl,?_⟩
  have down := congrArg (Polynomial.map (algebraMap E F)) identity
  simpa only [Polynomial.map_comp,Polynomial.map_map,tower,l,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_add,Polynomial.map_mul,map_ratCast,show algebraMap E F w=h from rfl,h] using down
end C179Ax.LineElimination
