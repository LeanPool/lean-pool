/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.GenuineAxes
public import LeanPool.C179Clock.C179Ax.BasisExpansion
public import LeanPool.C179Clock.C179Ax.BasisChoice
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Finite Capacity

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.FiniteCapacity
open Set IntermediateField Module Cardinal
variable {C E I J : Type*} [Field C] [Field E] [CharZero C] [CharZero E]
    [Algebra C E] [Algebra.EssFiniteType C E] [Fintype I] [Fintype J]

/-- Finite separable generator capacity, proved without a matroid, tower
transcendence-degree formula, or the exchange theorem.  The ambient field
is finitely generated over C but need not be algebraic over C(g). -/
theorem capacity (x : I → E) (ind : AlgebraicIndependent C x) (g : J → E)
    (hg : ∀ i, IsAlgebraic (adjoin C (range g)) (x i)) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  obtain ⟨T,sub,hT⟩ := BasisChoice.basis_superset ind.coe_range
  let t (i:I) : T := ⟨x i,sub (mem_range_self i)⟩
  have inj : Function.Injective t := fun i j e => ind.injective (congrArg Subtype.val e)
  obtain ⟨p,hp⟩ := GenuineAxes.axes hT
  let A (i:I) (l:J) : E := p (t i) (g l)
  by_contra! large
  have dep : ¬ LinearIndependent E A := by
    intro h
    have b := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at b
    exact large.not_ge b
  obtain ⟨a,ann,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let D : Derivation C E E := ∑ i,a i • p (t i)
  have vanish (l:J) : D (g l)=0 := by
    simpa [D,A,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun ann l
  let K := adjoin C (range g)
  have source (w:K) : D w.val=(0 : Derivation C E E) w.val := by
    apply BasisExpansion.agree_adjoin D 0 (range g) _ w
    rintro _ ⟨l,rfl⟩
    exact vanish l
  have ident : D (x i)=(0 : Derivation C E E) (x i) :=
    FinitePartial.ambient_unique D 0 source _ (minpoly.irreducible (hg i).isIntegral).separable
  have eval (j:I) : p (t j) (x i)=if j=i then 1 else 0 := by
    simpa only [inj.eq_iff] using hp (t j) (t i)
  exact hi (by simpa [D,eval,apply_ite,smul_eq_mul] using ident)

end C179Ax.FiniteCapacity
