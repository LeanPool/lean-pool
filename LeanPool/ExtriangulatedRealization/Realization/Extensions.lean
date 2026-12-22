/-
Copyright (c) 2026 Haruhisa Enomoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haruhisa Enomoto
-/
module

public import LeanPool.ExtriangulatedRealization.Realization.ExtensionMaps

/-!
# Naturality and bijectivity of the connecting maps (Proposition 2.3, Step 3)

Pulling back or pushing forward an extension corresponds to composition with the
realization of the inducing morphism. The connecting maps are bijective by the
comparison with the derived category.
-/

@[expose] public section

namespace ExtriangulatedRealization

open CategoryTheory Limits Opposite Statement IntervalLabel ZeroObject DerivedCategory

universe u

variable {k : Type u} [Field k] {I : Type u} [LinearOrder I]

attribute [local instance] HasDerivedCategory.standard

namespace RealizationData

variable {D : Iᵒᵖ ⥤ ModuleCat.{u} k} {J : Set I} (R : RealizationData D J) (hR : R.IsCompatible)

instance : (cdjEquiv J D).functor.Additive := inferInstanceAs (cdjLift J D).Additive

instance : (R.realF hR).Additive := by
  unfold realF
  infer_instance

attribute [local instance] HasExt.standard

omit R hR in
lemma dataJ_push {C A A' : (labelsIn D J).FullSubcategory} (a : A ⟶ A')
    (δ : (dataJ (D := D) (J := J)).Ext C A) :
    ((dataJ (D := D) (J := J)).push a δ : Abelian.Ext.{u + 1} _ _ 1) =
      (δ : Abelian.Ext.{u + 1} ((rho D).obj C.obj) ((rho D).obj A.obj) 1).comp
        (Abelian.Ext.mk₀ ((rho D).map a.hom)) (add_zero 1) := rfl

omit R hR in
lemma dataJ_pull {C'' C A : (labelsIn D J).FullSubcategory} (c : C'' ⟶ C)
    (δ : (dataJ (D := D) (J := J)).Ext C A) :
    ((dataJ (D := D) (J := J)).pull c δ : Abelian.Ext.{u + 1} _ _ 1) =
      (Abelian.Ext.mk₀ ((rho D).map c.hom)).comp
        (δ : Abelian.Ext.{u + 1} ((rho D).obj C.obj) ((rho D).obj A.obj) 1) (zero_add 1) := rfl

lemma shadow_map_shift_realP {A A' : (labelsIn D J).FullSubcategory} (a : A ⟶ A') :
    ((R.shadow.commShiftIso (1 : ℤ)).app ((R.realP hR).obj A)).inv ≫
        R.shadow.map (((R.realP hR).map a)⟦(1 : ℤ)⟧') =
      (R.shadow.map ((R.realP hR).map a))⟦(1 : ℤ)⟧' ≫
        ((R.shadow.commShiftIso (1 : ℤ)).app ((R.realP hR).obj A')).inv :=
  (R.shadow.commShiftIso_inv_naturality ((R.realP hR).map a) (1 : ℤ)).symm

/-- Under the realization comparison, the shadow of the connecting map is the derived morphism
of the extension, transported by the comparison and the shift isomorphism. -/
lemma shadow_map_eta_apply (C A : (labelsIn D J).FullSubcategory)
    (δ : (dataJ (D := D) (J := J)).Ext C A) :
    R.shadow.map (R.eta hR C A δ) = ((R.shadowRealPIso hR).app C).hom ≫
      (δ : Abelian.Ext.{u + 1} ((rho D).obj C.obj) ((rho D).obj A.obj) 1).hom ≫
      (((R.shadowRealPIso hR).app A).inv)⟦(1 : ℤ)⟧' ≫
        ((R.shadow.commShiftIso (1 : ℤ)).app _).inv :=
  (R.shadow_map_eta hR C A δ).trans (R.etaTarget_apply hR C A δ)

private lemma shift_transport {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ 𝒞)
    {U V A A' B B' W W' : 𝒞} (start : U ⟶ V) (δ : V ⟶ F.obj A)
    {step : A ⟶ A'} {left : A ⟶ B} {right : A' ⟶ B'} {bottom : B ⟶ B'}
    {finish : F.obj B ⟶ W} {finish' : F.obj B' ⟶ W'} {last : W ⟶ W'}
    (naturality : step ≫ right = left ≫ bottom)
    (shift_commutes : finish ≫ last = F.map bottom ≫ finish') :
    start ≫ (δ ≫ F.map step) ≫ F.map right ≫ finish' =
      (start ≫ δ ≫ F.map left ≫ finish) ≫ last := by
  simp only [Category.assoc, shift_commutes, ← F.map_comp_assoc, naturality]

lemma eta_push {C A A' : (labelsIn D J).FullSubcategory} (a : A ⟶ A')
    (δ : (dataJ (D := D) (J := J)).Ext C A) :
    R.eta hR C A' ((dataJ (D := D) (J := J)).push a δ) =
      R.eta hR C A δ ≫ ((R.realP hR).map a)⟦(1 : ℤ)⟧' := by
  apply (R.shadow_bijective_realP hR C A').1
  as_aux_lemma =>
    rw [R.shadow.map_comp, R.shadow_map_eta_apply, R.shadow_map_eta_apply]
    let extension : Abelian.Ext.{u + 1} ((rho D).obj C.obj) ((rho D).obj A.obj) 1 := δ
    have pushed :
        ((dataJ (D := D) (J := J)).push a δ :
          Abelian.Ext.{u + 1} ((rho D).obj C.obj) ((rho D).obj A'.obj) 1).hom =
          extension.hom ≫ ((singleFunctor (Rep k I) 0).map ((rho D).map a.hom))⟦(1 : ℤ)⟧' := by
      change (extension.comp (Abelian.Ext.mk₀ ((rho D).map a.hom)) (add_zero 1)).hom = _
      rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀]
      rfl
    rw [pushed]
    exact shift_transport (shiftFunctor _ (1 : ℤ)) _ extension.hom
      ((R.shadowRealPIso hR).inv.naturality a) (R.shadow_map_shift_realP hR a)

private lemma pull_transport {𝒞 : Type*} [Category 𝒞] {U U' V V' W T : 𝒞}
    {before : U ⟶ U'} {after : V ⟶ V'} {left : U ⟶ V} {right : U' ⟶ V'}
    (δ : V' ⟶ W) (finish : W ⟶ T) (naturality : before ≫ right = left ≫ after) :
    left ≫ (after ≫ δ) ≫ finish = before ≫ (right ≫ δ ≫ finish) := by
  simp only [← Category.assoc, naturality]

lemma eta_pull {C'' C A : (labelsIn D J).FullSubcategory} (c : C'' ⟶ C)
    (δ : (dataJ (D := D) (J := J)).Ext C A) :
    R.eta hR C'' A ((dataJ (D := D) (J := J)).pull c δ) = (R.realP hR).map c ≫ R.eta hR C A δ := by
  apply (R.shadow_bijective_realP hR C'' A).1
  as_aux_lemma =>
    rw [R.shadow.map_comp, R.shadow_map_eta_apply, R.shadow_map_eta_apply]
    let extension : Abelian.Ext.{u + 1} ((rho D).obj C.obj) ((rho D).obj A.obj) 1 := δ
    have pulled :
        ((dataJ (D := D) (J := J)).pull c δ :
          Abelian.Ext.{u + 1} ((rho D).obj C''.obj) ((rho D).obj A.obj) 1).hom =
          (singleFunctor (Rep k I) 0).map ((rho D).map c.hom) ≫ extension.hom := by
      change ((Abelian.Ext.mk₀ ((rho D).map c.hom)).comp extension (zero_add 1)).hom = _
      rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp]
    rw [pulled]
    exact pull_transport extension.hom
      ((((R.shadowRealPIso hR).app A).inv)⟦(1 : ℤ)⟧' ≫
        ((R.shadow.commShiftIso (1 : ℤ)).app _).inv)
      ((R.shadowRealPIso hR).hom.naturality c)

lemma etaTarget_bijective (C A : (labelsIn D J).FullSubcategory) :
    Function.Bijective (R.etaTarget hR C A) := by
  let β : ((singleFunctor (Rep k I) 0).obj ((rho D).obj A.obj))⟦(1 : ℤ)⟧ ≅
      R.shadow.obj (((R.realP hR).obj A)⟦(1 : ℤ)⟧) :=
    (shiftFunctor _ (1 : ℤ)).mapIso ((R.shadowRealPIso hR).app A).symm ≪≫
      ((R.shadow.commShiftIso (1 : ℤ)).app _).symm
  have h : ⇑(R.etaTarget hR C A) =
      (Iso.homCongr ((R.shadowRealPIso hR).app C).symm β) ∘
        (Abelian.Ext.homEquiv (X := (rho D).obj C.obj) (Y := (rho D).obj A.obj) (n := 1)) := by
    funext δ
    simp only [Iso.homCongr, β]
    rfl
  rw [h]
  exact (Iso.homCongr _ β).bijective.comp Abelian.Ext.homEquiv.bijective

lemma eta_bijective (C A : (labelsIn D J).FullSubcategory) : Function.Bijective (R.eta hR C A) :=
  (AddEquiv.ofBijective R.shadow.mapAddHom
    (R.shadow_bijective_realP hR C A)).symm.bijective.comp (R.etaTarget_bijective hR C A)

end RealizationData

end ExtriangulatedRealization
