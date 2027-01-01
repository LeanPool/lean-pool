/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# An adjunction between two localizations

Let `A` be a category with classes of morphisms `V₀ ≤ V`, and `C : A ⥤ A` a functor sending `V`
into `V₀`, with a natural transformation `i : 𝟭 ⟶ C` whose components are in `V` and a common
retraction `r : C²(X) ⟶ C(X)` of `i_{C(X)}` and `C(i_X)` for every `X`. This is the situation of
a functor `C` of « path categories » on `Cat/S`, with `V` the `W`-equivalences over `S` and `V₀`
the colocal ones, `r` being the composition of paths (Grothendieck, *Les Dérivateurs*).

* `map_app_obj_eq_map_map_app`: `i_{C(X)} = C(i_X)` in the localization `A[V₀⁻¹]`, since `r` is
  invertible there;
* `rhoAdjunction`: the functor `ρ : A[V₀⁻¹] ⥤ A[V⁻¹]` induced by the identity is left adjoint to
  the functor `Cbar : A[V⁻¹] ⥤ A[V₀⁻¹]` induced by `C`, with unit induced by `i` and counit by the
  inverse of `i`;
* `cBar_fullyFaithful`: `Cbar` is fully faithful.
-/

@[expose] public section

namespace LeanPool.FundamentalLocalizers

open CategoryTheory

variable {A D₀ D : Type*} [Category A] [Category D₀] [Category D]

/-- If `C` sends `V` into `V₀`, `i_X ∈ V`, and `r : C²(X) ⟶ C(X)` is a common retraction of
`i_{C(X)}` and `C(i_X)`, then `i_{C(X)} = C(i_X)` in the localization of `A` by `V₀`. -/
theorem map_app_obj_eq_map_map_app (V₀ V : MorphismProperty A) (L₀ : A ⥤ D₀) [L₀.IsLocalization V₀]
    (C : A ⥤ A) (hC : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), V f → V₀ (C.map f)) (i : 𝟭 A ⟶ C)
    (hi : ∀ X, V (i.app X)) (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _)
    (X : A) : L₀.map (i.app (C.obj X)) = L₀.map (C.map (i.app X)) := by
  have : IsIso (L₀.map (C.map (i.app X))) := Localization.inverts L₀ V₀ _ (hC _ (hi X))
  have h : L₀.map (C.map (i.app X)) ≫ L₀.map (r X) = 𝟙 _ := by
    rw [← L₀.map_comp, hr₂, L₀.map_id]
  have : IsIso (L₀.map (r X)) := by
    rw [← IsIso.inv_eq_of_hom_inv_id h]
    infer_instance
  rw [← cancel_mono (L₀.map (r X)), ← L₀.map_comp, ← L₀.map_comp, hr₁, hr₂]
  rfl

/-! ### The adjunction `ρ ⊣ Cbar` -/

section Adjunction

variable {V₀ V : MorphismProperty A} (hV : V₀ ≤ V) (L₀ : A ⥤ D₀) [L₀.IsLocalization V₀]
  (L : A ⥤ D) [L.IsLocalization V] {C : A ⥤ A} (hC : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), V f → V₀ (C.map f))

/-- `ρ : A[V₀⁻¹] ⥤ A[V⁻¹]`, induced by the identity of `A` (`V₀ ≤ V`). -/
noncomputable def rho : D₀ ⥤ D :=
  Localization.lift L (fun _ _ f hf => Localization.inverts L V f (hV f hf)) L₀

/-- `Cbar : A[V⁻¹] ⥤ A[V₀⁻¹]`, induced by `C`, which sends `V` into `V₀`. -/
noncomputable def cBar : D ⥤ D₀ :=
  Localization.lift (C ⋙ L₀) (fun _ _ f hf => Localization.inverts L₀ V₀ _ (hC f hf)) L

noncomputable instance : Localization.Lifting L₀ V₀ L (rho hV L₀ L) :=
  Localization.liftingLift _ _ _

noncomputable instance : Localization.Lifting L V (C ⋙ L₀) (cBar L₀ L hC) :=
  Localization.liftingLift _ _ _

/-- `L₀ ⋙ ρ ⋙ Cbar ≅ C ⋙ L₀`. -/
noncomputable instance liftingRhoC :
    Localization.Lifting L₀ V₀ (C ⋙ L₀) (rho hV L₀ L ⋙ cBar L₀ L hC) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Localization.Lifting.iso L₀ V₀ L (rho hV L₀ L)) _ ≪≫
    Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)⟩

/-- `L ⋙ Cbar ⋙ ρ ≅ C ⋙ L`. -/
noncomputable instance liftingCRho :
    Localization.Lifting L V (C ⋙ L) (cBar L₀ L hC ⋙ rho hV L₀ L) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft C (Localization.Lifting.iso L₀ V₀ L (rho hV L₀ L))⟩

variable (i : 𝟭 A ⟶ C) (hi : ∀ X, V (i.app X))

/-- `C ⋙ L ≅ L`, the inverse of `L(i)`. -/
noncomputable def invIso : C ⋙ L ≅ L :=
  NatIso.ofComponents (fun X => haveI := Localization.inverts L V _ (hi X)
    (asIso (L.map (i.app X))).symm) (fun {X Y} f => by
      have := Localization.inverts L V _ (hi X)
      have := Localization.inverts L V _ (hi Y)
      change L.map (C.map f) ≫ inv (L.map (i.app Y)) = inv (L.map (i.app X)) ≫ L.map f
      rw [IsIso.eq_inv_comp, ← Category.assoc, ← L.map_comp, IsIso.comp_inv_eq, ← L.map_comp]
      exact congrArg L.map (i.naturality f).symm)

/-- The unit `𝟭 ⟶ ρ ⋙ Cbar` on `A[V₀⁻¹]`, induced by `i`. -/
noncomputable def rhoUnit : 𝟭 D₀ ⟶ rho hV L₀ L ⋙ cBar L₀ L hC :=
  Localization.liftNatTrans L₀ V₀ L₀ (C ⋙ L₀) _ _ (Functor.whiskerRight i L₀)

/-- The counit `Cbar ⋙ ρ ≅ 𝟭` on `A[V⁻¹]`, induced by the inverse of `i`. -/
noncomputable def rhoCounitIso : cBar L₀ L hC ⋙ rho hV L₀ L ≅ 𝟭 D :=
  Localization.liftNatIso L V (C ⋙ L) L _ _ (invIso L i hi)

lemma rhoUnit_app (X : A) : (rhoUnit hV L₀ L hC i).app (L₀.obj X) =
    L₀.map (i.app X) ≫ (Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)).inv.app X ≫
      (cBar L₀ L hC).map ((Localization.Lifting.iso L₀ V₀ L (rho hV L₀ L)).inv.app X) := by
  simp [rhoUnit, Localization.liftNatTrans_app, liftingRhoC]

lemma rhoCounitIso_app (X : A) : (rhoCounitIso hV L₀ L hC i hi).hom.app (L.obj X) =
    (rho hV L₀ L).map ((Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)).hom.app X) ≫
      (Localization.Lifting.iso L₀ V₀ L (rho hV L₀ L)).hom.app (C.obj X) ≫
        (invIso L i hi).hom.app X := by
  simp [rhoCounitIso, Localization.liftNatIso, Localization.liftNatTrans_app, liftingCRho]

lemma left_triangle :
    Functor.whiskerRight (rhoUnit hV L₀ L hC i) (rho hV L₀ L) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (rho hV L₀ L) (rhoCounitIso hV L₀ L hC i hi).hom =
      NatTrans.id (𝟭 D₀ ⋙ rho hV L₀ L) := by
  refine Localization.natTrans_ext L₀ V₀ fun X => ?_
  have key := (rhoCounitIso hV L₀ L hC i hi).hom.naturality
    ((Localization.Lifting.iso L₀ V₀ L (rho hV L₀ L)).hom.app X)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp]
  rw [← cancel_mono ((Localization.Lifting.iso L₀ V₀ L (rho hV L₀ L)).hom.app X),
    Category.assoc]
  simp only [Functor.id_map, Functor.comp_obj] at key
  rw [← key, NatTrans.id_app', Category.id_comp, rhoCounitIso_app, rhoUnit_app]
  have nat := (Localization.Lifting.iso L₀ V₀ L (rho hV L₀ L)).hom.naturality (i.app X)
  simp only [Functor.comp_map, Functor.id_obj] at nat
  have : IsIso (L.map (i.app X)) := Localization.inverts L V _ (hi X)
  have hI : (invIso L i hi).hom.app X = inv (L.map (i.app X)) := rfl
  simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
  rw [← (rho hV L₀ L).map_comp_assoc ((cBar L₀ L hC).map _), ← (cBar L₀ L hC).map_comp,
    Iso.inv_hom_id_app, Functor.map_id, Functor.map_id, Category.id_comp,
    ← (rho hV L₀ L).map_comp_assoc, ← (rho hV L₀ L).map_comp_assoc, Category.assoc,
    Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rw [reassoc_of% nat, hI, IsIso.hom_inv_id, Category.comp_id]

lemma right_triangle (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    Functor.whiskerLeft (cBar L₀ L hC) (rhoUnit hV L₀ L hC i) ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (rhoCounitIso hV L₀ L hC i hi).hom (cBar L₀ L hC) =
      NatTrans.id (cBar L₀ L hC ⋙ 𝟭 D₀) := by
  refine Localization.natTrans_ext L V fun X => ?_
  have key := (rhoUnit hV L₀ L hC i).naturality
    ((Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)).inv.app X)
  simp only [Functor.id_map, Functor.comp_obj, Functor.id_obj] at key
  have nat := (Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)).inv.naturality (i.app X)
  simp only [Functor.comp_map, Functor.id_obj] at nat
  have hl := map_app_obj_eq_map_map_app V₀ V L₀ C hC i hi r hr₁ hr₂ X
  have : IsIso (L.map (i.app X)) := Localization.inverts L V _ (hi X)
  have hI : (invIso L i hi).hom.app X = inv (L.map (i.app X)) := rfl
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.id_comp, NatTrans.id_app']
  rw [← cancel_epi ((Localization.Lifting.iso L V (C ⋙ L₀) (cBar L₀ L hC)).inv.app X),
    reassoc_of% key, rhoCounitIso_app, rhoUnit_app]
  erw [Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [← (cBar L₀ L hC).map_comp_assoc ((rho hV L₀ L).map _), ← (rho hV L₀ L).map_comp,
    Iso.inv_hom_id_app]
  erw [Functor.map_id, Functor.map_id, Category.id_comp]
  rw [← (cBar L₀ L hC).map_comp_assoc, Iso.inv_hom_id_app]
  erw [Functor.map_id, Category.id_comp]
  rw [hl, reassoc_of% nat, hI, ← (cBar L₀ L hC).map_comp, IsIso.hom_inv_id]
  erw [Functor.map_id, Category.comp_id]

/-- **The adjunction `ρ ⊣ Cbar`**, with unit induced by `i` and counit by its inverse; the second
triangle identity is `map_app_obj_eq_map_map_app`. -/
noncomputable def rhoAdjunction (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    rho hV L₀ L ⊣ cBar L₀ L hC :=
  Adjunction.mkOfUnitCounit
    { unit := rhoUnit hV L₀ L hC i
      counit := (rhoCounitIso hV L₀ L hC i hi).hom
      left_triangle := left_triangle hV L₀ L hC i hi
      right_triangle := right_triangle hV L₀ L hC i hi r hr₁ hr₂ }

include hV hi in
/-- The right adjoint `Cbar : A[V⁻¹] ⥤ A[V₀⁻¹]` is fully faithful, its counit being invertible. -/
theorem cBar_fullyFaithful (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    Nonempty (cBar L₀ L hC).FullyFaithful := by
  have : IsIso (rhoAdjunction hV L₀ L hC i hi r hr₁ hr₂).counit := by
    change IsIso (rhoCounitIso hV L₀ L hC i hi).hom
    infer_instance
  exact ⟨(rhoAdjunction hV L₀ L hC i hi r hr₁ hr₂).fullyFaithfulROfIsIsoCounit⟩

end Adjunction

end LeanPool.FundamentalLocalizers
