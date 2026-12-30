/-
Copyright (c) 2026 Haruhisa Enomoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haruhisa Enomoto
-/
module

public import LeanPool.ExtriangulatedRealization.Realization.Extriangulated
public import LeanPool.ExtriangulatedRealization.Criterion.Necessity
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.Pi

/-!
# Theorem B (= Theorem 3.1)

`C(D)` has a triangulated embedding if and only if every projection `lim D → D_i` is surjective,
if and only if `C(D)` has an algebraic realization. Necessity is `theoremB_necessity`.
Sufficiency uses the algebraic-realization consequence of Proposition 2.3 with `J = I`
and `W = lim D`, the module of compatible families,
since `C_I` is all of `C(D)`.
-/

@[expose] public section

namespace ExtriangulatedRealization

open CategoryTheory Limits Opposite Statement IntervalLabel Pretriangulated

universe u

attribute [local instance] HasExt.standard

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I] (D : Iᵒᵖ ⥤ ModuleCat.{u} k)

/-- The compatible families of an inverse system: the inverse limit `lim D`. -/
def compatibleFamilies : Submodule k (∀ j : I, D.obj (op j)) :=
  (ModuleCat.sectionsSubmodule D).comap
    (LinearEquiv.piCongrLeft k (fun j : Iᵒᵖ => D.obj j) (equivToOpposite : I ≃ Iᵒᵖ)).toLinearMap

lemma mem_compatibleFamilies_iff (y : ∀ j : I, D.obj (op j)) :
    y ∈ compatibleFamilies D ↔
      ∀ {j j' : I} (h : j ≤ j'), (D.map (homOfLE h).op).hom (y j') = y j := by
  change (∀ {j j' : Iᵒᵖ} (f : j ⟶ j'), (D.map f).hom (y (unop j)) = y (unop j')) ↔ _
  refine ⟨fun hs _ _ h => hs (homOfLE h).op, fun hs j j' f => ?_⟩
  exact hs (leOfHom f.unop)

/-- The projections `lim D → D_i`. -/
noncomputable def limProj (i : I) : ModuleCat.of k (compatibleFamilies D) ⟶ D.obj (op i) :=
  ModuleCat.ofHom ((LinearMap.proj i).comp (compatibleFamilies D).subtype)

/-- Every object of `C(D)` has its labels in `I`. -/
lemma subcatJ_univ : subcatJ D (Set.univ : Set I) = ⊤ := by
  ext M
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  intro i
  rcases M.X i with _ | _ | j | j <;> trivial

/-- A triangulated realization of the restriction of `E` to all objects is one of `E`. -/
lemma hasAlgebraicRealization_of_restrict_top {C : Type*} [Category C] [Preadditive C]
    {𝔼 : ExtriangulatedData.{u + 1} k C}
    (h : (𝔼.restrict ⊤).HasAlgebraicRealization.{_, _, _, _, u, max 1 u}) :
    𝔼.HasAlgebraicRealization.{_, _, _, _, u, max 1 u} := by
  obtain ⟨T, _, _, _, _, _, _, _, hT, Φ, ⟨⟨hfull, hfaith⟩, hη⟩⟩ := h
  let L : C ⥤ (⊤ : ObjectProperty C).FullSubcategory := (⊤ : ObjectProperty C).lift (𝟭 C)
    (fun _ => trivial)
  let Ψ : ExtriangulatedFunctor 𝔼 T :=
    { F := L ⋙ Φ.F
      additive := by
        have := Φ.additive
        have : L.Additive := ⟨fun {X Y f g} => rfl⟩
        infer_instance
      η {C' A} := Φ.η (C' := L.obj C') (A := L.obj A)
      η_push {C' A A'} a δ := Φ.η_push (C' := L.obj C') (L.map a) δ
      η_pull {C'' C' A} c δ := Φ.η_pull (A := L.obj A) (L.map c) δ
      distinguished h := Φ.distinguished h }
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hT, Ψ, ⟨⟨?_, ?_⟩, fun C' A => hη (L.obj C') (L.obj A)⟩⟩
  · exact Functor.Full.comp L Φ.F
  · exact Functor.Faithful.comp L Φ.F


/-- Generalized sufficiency direction of Theorem B. For any linearly ordered index and
arbitrary transition maps, surjective limit projections give an algebraic realization.
The paper states the implication for nonempty ordinals with surjective transition maps. -/
lemma hasAlgebraicRealization_of_projectionsSurjective
    (hP : ProjectionsSurjective D) :
    (cdData D).HasAlgebraicRealization.{_, _, _, _, u, max 1 u} := by
  apply hasAlgebraicRealization_of_restrict_top
  rw [← subcatJ_univ]
  refine hasAlgebraicRealization_subcatJ D Set.univ (ModuleCat.of k (compatibleFamilies D))
    (fun i _ => limProj D i) (fun i _ x => ?_) (fun i j _ _ h => ?_)
  · obtain ⟨y, hy, hyi⟩ := hP i x
    exact ⟨⟨y, (mem_compatibleFamilies_iff D y).mpr fun h => hy h⟩, hyi⟩
  · ext y
    exact (mem_compatibleFamilies_iff D y.val).mp y.property h

/-- **Theorem B (= Theorem 3.1).** -/
theorem theoremB : TheoremB.{u} := by
  intro k _ I _ _ _ D hD
  have h₂₃ : ProjectionsSurjective D →
      (cdData D).HasAlgebraicRealization.{_, _, _, _, u, max 1 u} :=
    hasAlgebraicRealization_of_projectionsSurjective D
  have h₃₁ : (cdData D).HasAlgebraicRealization.{_, _, _, _, u, max 1 u} →
      (cdData D).HasTriangulatedEmbedding.{_, _, _, _, u, max 1 u} := by
    rintro ⟨T, i₁, i₂, i₃, i₄, i₅, i₆, i₇, -, Φ, hΦ, -⟩
    exact ⟨T, i₁, i₂, i₃, i₄, i₅, i₆, i₇, Φ, hΦ⟩
  have h₁₂ := theoremB_necessity.{u, u, max 1 u} k I D
  exact ⟨⟨h₁₂, fun h => h₃₁ (h₂₃ h)⟩, ⟨h₂₃, fun h => h₁₂ (h₃₁ h)⟩⟩

end ExtriangulatedRealization
