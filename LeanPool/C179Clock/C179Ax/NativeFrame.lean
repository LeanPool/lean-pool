/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.GenuineAxes
public import LeanPool.C179Clock.C179Ax.BasisExpansion

/-! # Native Frame

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.NativeFrame
open Set IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {C E F : Type*} [Field C] [Field E] [Field F] [CharZero C]
    [Algebra C E] [Algebra C F] [Algebra E F] [IsScalarTower C E F] [Algebra.EssFiniteType C E]

/-- The full field frame for the rank argument. A finite true transcendence
basis supplies commuting partials simultaneously for the internal field and
any ambient field F. No separability witnesses, derivative-basis hypothesis,
or invariance of E under an ambient derivative are inputs. -/
theorem frame {T : Set E} [Fintype T] [DecidableEq T]
    (hT : IsTranscendenceBasis C ((↑) : T → E)) :
    ∃ p:T→Derivation C E E,(∀ i j:T,p i (j:E)=if i=j then 1 else 0) ∧
      (∀ i j x,p i (p j x)=p j (p i x)) ∧
      (∀ (D:Derivation C E F) (x:E),D x=∑ i:T,D (i:E)*algebraMap E F (p i x)) ∧
      ∀ (D:Derivation C E E) (x:E),D x=∑ i:T,D (i:E)*p i x := by
  obtain ⟨p,hp⟩ := GenuineAxes.axes hT
  let K := adjoin C (range ((↑):T→E))
  let S := Algebra.adjoin C (range ((↑):T→E))
  have hAlg : Algebra.IsAlgebraic K E :=
    (Algebra.IsAlgebraic.isAlgebraic_iff_top S K).mp (BasisChoice.algebraic hT)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have sep (a:E) : IsSeparable K a :=
    (minpoly.irreducible (hAlg.isAlgebraic a).isIntegral).separable
  obtain ⟨c,ambient⟩ := BasisExpansion.native_coordinates (F:=F) ((↑):T→E) p hp sep
  have inside := (BasisExpansion.native_coordinates (F:=E) ((↑):T→E) p hp sep).2
  refine ⟨p,hp,c,ambient,?_⟩
  intro d x
  simpa only [Algebra.algebraMap_self_apply] using inside d x

end C179Ax.NativeFrame
