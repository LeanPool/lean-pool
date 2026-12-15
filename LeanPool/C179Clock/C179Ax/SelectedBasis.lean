/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.BasisChoice
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Selected Basis

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.SelectedBasis
open Set IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {C E : Type*} [Field C] [Field E] [Algebra C E] [Algebra.EssFiniteType C E]

/-- Generate the constants for one variable by the *other* selected transcendence
basis elements. The resulting rational-coordinate finite extension uses exactly
the originally selected t, not an unrelated generic placeholder. -/
theorem basis_coordinate {T : Set E} (hT : IsTranscendenceBasis C ((↑) : T → E))
    (t : T) :
    let B := adjoin C (T \ {(t:E)})
    Transcendental B (t:E) ∧ FiniteDimensional B⟮(t:E)⟯ E := by
  let S := T \ {(t:E)}
  let B := adjoin C S
  let K := B⟮(t:E)⟯
  have all : S ∪ {(t:E)}=T := by
    ext z; by_cases h : z=(t:E)
    · subst z; simp [S,t.property]
    · simp [S]
  have hsub : ((↑) : T→E) '' {l:T | l≠t}=S := by
    ext z
    simp only [mem_image,mem_ofPred_eq,S,mem_sdiff,mem_singleton_iff]
    constructor
    · rintro ⟨l,hl,rfl⟩
      exact ⟨l.property,fun h => hl (Subtype.ext h)⟩
    · rintro ⟨hz,neq⟩
      exact ⟨⟨z,hz⟩,fun h => neq (congrArg Subtype.val h),rfl⟩
  have trans : Transcendental (Algebra.adjoin C S) (t:E) := by
    rw [←hsub]
    exact hT.1.transcendental_adjoin (show t∉{l:T | l≠t} from fun h => h rfl)
  have hB : Transcendental B (t:E) := (Algebra.IsAlgebraic.transcendental_iff (Algebra.adjoin C S)
    B).mp trans
  have Talg : Algebra.IsAlgebraic (adjoin C T) E := by
    apply (Algebra.IsAlgebraic.isAlgebraic_iff_top (Algebra.adjoin C T) (adjoin C T)).mp
    have eqT : range ((↑):T→E)=T := Set.ext fun e =>
      ⟨fun ⟨v,hv⟩ => hv ▸ v.prop,fun he => ⟨⟨e,he⟩,rfl⟩⟩
    exact (congrArg (fun S:Set E => Algebra.IsAlgebraic (Algebra.adjoin C S) E) eqT).mp
      (BasisChoice.algebraic hT)
  have Kto : K.restrictScalars C=adjoin C T := by
    change (adjoin (adjoin C S) {(t:E)}).restrictScalars C=adjoin C T
    rw [adjoin_adjoin_left,all]
  have : Algebra.IsAlgebraic K E := by
    change Algebra.IsAlgebraic (K.restrictScalars C) E
    rw [Kto]; exact Talg
  let : Algebra C K := ((algebraMap B K).comp (algebraMap C B)).toAlgebra
  have : IsScalarTower C K E := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType K E := Algebra.EssFiniteType.of_comp C K E
  have : Module.Finite K E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨hB,inferInstanceAs (Module.Finite K E)⟩

end C179Ax.SelectedBasis
