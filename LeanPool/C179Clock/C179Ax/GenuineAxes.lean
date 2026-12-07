/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.SelectedBasis
public import LeanPool.C179Clock.C179Ax.CoordinateField

/-! # Genuine Axes

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.GenuineAxes
open Set IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {C E : Type*} [Field C] [Field E] [CharZero C] [Algebra C E] [Algebra.EssFiniteType C E]

/-- All coordinate directions are constructed on E from its actual separable
transcendence basis.  One derivative is obtained over the field of *other*
basis elements; restriction to C produces its Kronecker evaluations. -/
theorem axes {T : Set E} [DecidableEq T] (hT : IsTranscendenceBasis C ((↑) : T → E)) :
    ∃ p : T→Derivation C E E,∀ t s : T,p t (s:E)=if t=s then 1 else 0 := by
  classical
  suffices ∀ t : T, ∃ D : Derivation C E E, ∀ s : T,D (s:E)=if t=s then 1 else 0 by
    choose p hp using this
    exact ⟨p,hp⟩
  intro t
  let B := adjoin C (T \ {(t:E)})
  obtain ⟨ht,finiteE⟩ := SelectedBasis.basis_coordinate hT t
  have : FiniteDimensional B⟮(t:E)⟯ E := finiteE
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap C B).injective
  obtain ⟨D,hD⟩ := CoordinateField.coordinate_derivation (k:=B) (t:E) ht
  refine ⟨D.restrictScalars C,?_⟩
  intro s
  by_cases h:t=s
  · subst s; simpa using hD
  · have mem : (s:E)∈B := subset_adjoin C _ ⟨s.prop,fun eq => h (Subtype.ext eq.symm)⟩
    simpa [h] using D.map_algebraMap (⟨s,mem⟩ : B)

end C179Ax.GenuineAxes
