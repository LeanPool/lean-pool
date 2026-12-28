/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Restriction

/-!
# Restriction to a dense subsite is an equivalence on the categories of morphisms

Let `i : C ⥤ S` be a functor whose image is dense for the topology `K` of `S`, let `X` be a
fibred category over `S` and `Y` a stack over `(S, K)`. The restriction to `C` is an equivalence
from the category of the cartesian functors `X ⥤ Y` over `S` to the category of the cartesian
functors over `C` between the restrictions.

## Main definitions

* `CartHom`: the category of the cartesian functors between two categories over `S`;
* `restrBased`: the restriction of a based category;
* `restrHom`: the restriction functor on the categories of cartesian functors.

## Main results

* `restrHom_faithful`, `restrHom_full`, `restrHom_essSurj`, `restrHom_isEquivalence`.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory

namespace LeanPool.StacksDenseSubsite

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S]

open scoped CategoryTheory.BasedFunctor

theorem comp_over {Z : Type u₂} [Category.{v₂} Z] {p : Z ⥤ S} {R T V : S} {a b c : Z} {f : R ⟶ T}
    {g : T ⟶ V} {φ : a ⟶ b} {ψ : b ⟶ c} (h : p.IsHomLift f φ) (h' : p.IsHomLift g ψ) :
    p.IsHomLift (f ≫ g) (φ ≫ ψ) :=
  IsHomLift.comp p f g φ ψ

theorem comp_cart {Z : Type u₂} [Category.{v₂} Z] {p : Z ⥤ S} [p.IsFibered] {R T V : S}
    {a b c : Z} {f : R ⟶ T} {g : T ⟶ V} {φ : a ⟶ b} {ψ : b ⟶ c} (h : p.IsCartesian f φ)
    (h' : p.IsCartesian g ψ) : p.IsCartesian (f ≫ g) (φ ≫ ψ) :=
  Functor.IsFibered.comp f g φ ψ

/-- The category of the cartesian functors between two categories over `S`. -/
abbrev CartHom (X : BasedCategory.{v₂, u₂} S) (Y : BasedCategory.{v₃, u₃} S) :=
  ObjectProperty.FullSubcategory fun F : X ⥤ᵇ Y =>
    ∀ ⦃R T : S⦄ (f : R ⟶ T) ⦃a b : X.obj⦄ (φ : a ⟶ b), X.p.IsCartesian f φ →
      Y.p.IsCartesian f (F.map φ)

/-- The restriction to `C` of a category over `S`. -/
abbrev restrBased (i : C ⥤ S) (X : BasedCategory.{v₂, u₂} S) : BasedCategory C where
  obj := Restr X.p i
  p := Restr.proj X.p i

variable (i : C ⥤ S) {X : BasedCategory.{v₂, u₂} S} {Y : BasedCategory.{v₃, u₃} S}

/-- The restriction of a functor over `S`. -/
@[implicit_reducible]
def restrFunctor (F : X ⥤ᵇ Y) : restrBased i X ⥤ᵇ restrBased i Y where
  obj a := ⟨a.base, F.obj a.pt, (F.w_obj a.pt).trans a.isOver⟩
  map φ := ⟨φ.base, F.map φ.map, have := φ.lift; F.preserves_isHomLift _ _⟩
  map_id a := Restr.Hom.ext rfl (F.map_id a.pt)
  map_comp φ ψ := Restr.Hom.ext rfl (F.map_comp φ.map ψ.map)
  w := rfl

/-- The restriction of a transformation over `S`. -/
@[implicit_reducible]
def restrTrans {F G : X ⥤ᵇ Y} (α : F ⟶ G) : restrFunctor i F ⟶ restrFunctor i G where
  app a := ⟨𝟙 _, α.app a.pt, by rw [i.map_id]; exact α.isHomLift a.isOver⟩
  naturality a b φ := Restr.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (α.naturality φ.map)
  isHomLift' a := Restr.isHomLift_base (p := Y.p) (i := i)
    (a := ((restrFunctor i F).obj a)) (b := ((restrFunctor i G).obj a))
    ⟨𝟙 _, α.app a.pt, by rw [i.map_id]; exact α.isHomLift a.isOver⟩

/-- The restriction functor on the categories of cartesian functors. -/
@[implicit_reducible]
def restrHom [X.p.IsFibered] [Y.p.IsFibered] :
    CartHom X Y ⥤ CartHom (restrBased i X) (restrBased i Y) where
  obj F := ⟨restrFunctor i F.obj, fun R T f a b φ h => by
    have h1 := h.toIsHomLift
    exact Restr.isCartesian_of_map ((restrFunctor i F.obj).preserves_isHomLift f φ)
      (F.property _ _ (Restr.isCartesian_map h))⟩
  map α := ObjectProperty.homMk (restrTrans i α.hom)
  map_id F := by
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.homCategory.ext
    ext a
    rfl
  map_comp α β := by
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.homCategory.ext
    ext a
    exact Restr.Hom.ext (Category.comp_id _).symm rfl

section Covering

variable {i} [X.p.IsFibered]

/-- The inverse images of `x` on the objects of `C`. -/
@[implicit_reducible]
noncomputable def objSection (i : C ⥤ S) (x : X.obj) :
    CartSection X.p (CostructuredArrow.toOver i (X.p.obj x)) := CartSection.ofObj _ rfl

/-- The object `x` glues its inverse images. -/
@[implicit_reducible]
noncomputable def objGlue (i : C ⥤ S) (x : X.obj) : (objSection i x).Glue :=
  CartSection.ofObjGlue _ rfl

/-- The inverse images of `x`, in the restriction. -/
@[implicit_reducible]
noncomputable def objRestr (i : C ⥤ S) (x : X.obj) :
    CostructuredArrow i (X.p.obj x) ⥤ (restrBased i X).obj where
  obj s := ⟨s.left, (objSection i x).F.obj s, (objSection i x).over_left s⟩
  map h := ⟨h.left, (objSection i x).F.map h, ((objSection i x).cart h).toIsHomLift⟩
  map_id s := Restr.Hom.ext rfl ((objSection i x).F.map_id s)
  map_comp h k := Restr.Hom.ext rfl ((objSection i x).F.map_comp h k)

theorem objRestr_cart {x : X.obj} {s s' : CostructuredArrow i (X.p.obj x)} (h : s ⟶ s') :
    (restrBased i X).p.IsCartesian h.left ((objRestr i x).map h) :=
  Restr.isCartesian_of_map (Restr.isHomLift_base ((objRestr i x).map h))
    ((objSection i x).cart h)

variable {a a' : (restrBased i X).obj} {x : X.obj} {t : i.obj a.base ⟶ X.p.obj x}
  {t' : i.obj a'.base ⟶ X.p.obj x}

/-- An arrow from an object over `C` to `x` factors through an inverse image of `x`. -/
noncomputable def factor (m : a.pt ⟶ x) (hm : X.p.IsHomLift t m) :
    a ⟶ (objRestr i x).obj (CostructuredArrow.mk t) where
  base := 𝟙 _
  map := lift ((objGlue i x).cart (CostructuredArrow.mk t)) (𝟙 _) m
    (by rw [Category.id_comp]; exact hm)
  lift := by rw [i.map_id]; exact lift_over ..

@[reassoc]
theorem factor_fac (m : a.pt ⟶ x) (hm : X.p.IsHomLift t m) :
    (factor m hm).map ≫ (objGlue i x).leg (CostructuredArrow.mk t) = m :=
  lift_fac ((objGlue i x).cart (CostructuredArrow.mk t)) (𝟙 _) m
    (by rw [Category.id_comp]; exact hm)

theorem factor_cart (m : a.pt ⟶ x) (hm : X.p.IsCartesian t m) :
    (restrBased i X).p.IsCartesian (𝟙 a.base) (factor m hm.toIsHomLift) :=
  Restr.isCartesian_of_map (Restr.isHomLift_base (factor m hm.toIsHomLift)) (by
    rw [i.map_id]
    exact lift_cart ((objGlue i x).cart (CostructuredArrow.mk t)) (𝟙 _) m
      (by rw [Category.id_comp]; exact hm))

theorem comp_factor (h : a' ⟶ a) (m : a.pt ⟶ x) (hm : X.p.IsHomLift t m) (m' : a'.pt ⟶ x)
    (hm' : X.p.IsHomLift t' m') (e : h.map ≫ m = m') (et : i.map h.base ≫ t = t') :
    factor m' hm' ≫ (objRestr i x).map
      (CostructuredArrow.homMk h.base et : CostructuredArrow.mk t' ⟶ CostructuredArrow.mk t) =
      h ≫ factor m hm := by
  refine Restr.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
  refine cart_ext ((objGlue i x).cart (CostructuredArrow.mk t)) (i.map h.base) ?_ ?_ ?_
  · have h1 := (factor m' hm').lift
    have h2 := ((objRestr i x).map (CostructuredArrow.homMk h.base et :
      CostructuredArrow.mk t' ⟶ CostructuredArrow.mk t)).lift
    have h3 : i.map h.base = i.map (𝟙 a'.base) ≫ i.map h.base := by simp
    rw [h3]
    exact comp_over h1 h2
  · have h1 := (factor m hm).lift
    have h2 := h.lift
    have h3 : i.map h.base = i.map h.base ≫ i.map (𝟙 a.base) := by simp
    rw [h3]
    exact comp_over h2 h1
  · change ((factor m' hm').map ≫ (objSection i x).F.map _) ≫ _ =
      (h.map ≫ (factor m hm).map) ≫ _
    rw [Category.assoc, Category.assoc, factor_fac, (objGlue i x).w, factor_fac, e]

/-- The image by a cartesian functor of the gluing of the inverse images of `x`. -/
@[simps, implicit_reducible]
noncomputable def mapSection (F : CartHom X Y) (x : X.obj) :
    CartSection Y.p (CostructuredArrow.toOver i (X.p.obj x)) where
  F := (objSection i x).F ⋙ F.obj.toFunctor
  cart h := F.property _ _ ((objSection i x).cart h)

/-- The image by a cartesian functor of the gluing of the inverse images of `x`. -/
@[simps, implicit_reducible]
noncomputable def mapGlue (F : CartHom X Y) (x : X.obj) : (mapSection (i := i) F x).Glue where
  pt := F.obj.obj x
  isOver := F.obj.w_obj x
  leg s := F.obj.map ((objGlue i x).leg s)
  cart s := F.property _ _ ((objGlue i x).cart s)
  w h := by
    have := (objGlue i x).w h
    exact (F.obj.map_comp _ _).symm.trans (congrArg F.obj.map this)

end Covering

section Full

variable {K : GrothendieckTopology S} [i.Full] [i.Faithful] [i.IsCoverDense K] [X.p.IsFibered]
  [Y.p.IsFibered] (hY : IsDescentStack Y.p K)

instance toOver_full {E : S} : (CostructuredArrow.toOver i E).Full where
  map_surjective {_ b} t :=
    ⟨CostructuredArrow.homMk (i.preimage t.left)
      ((congrArg (· ≫ b.hom) (i.map_preimage t.left)).trans (Over.w t)),
      Over.OverMorphism.ext (i.map_preimage t.left)⟩

instance toOver_faithful {E : S} : (CostructuredArrow.toOver i E).Faithful where
  map_injective {_ _} _ _ e := CostructuredArrow.hom_ext _ _ (i.map_injective
    (congrArg CommaMorphism.left e :))

include hY

omit [i.Faithful] [Y.p.IsFibered] in
theorem gluesHom_toOver (E : S) : GluesHom Y.p (CostructuredArrow.toOver i E) :=
  hY.gluesHom_of_covers (covers_toOver (K := K) E)

omit [i.Faithful] in
/-- The restriction is faithful on the transformations. -/
theorem restrHom_faithful : (restrHom i : CartHom X Y ⥤ _).Faithful where
  map_injective {F G} α β e := by
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.homCategory.ext
    ext x
    refine (gluesHom_toOver i hY (X.p.obj x)).ext (mapGlue F x) (α.hom.isHomLift' x)
      (β.hom.isHomLift' x) fun s => ?_
    have h1 : α.hom.app ((objSection i x).F.obj s) = β.hom.app ((objSection i x).F.obj s) :=
      congrArg (fun γ : (restrHom i).obj F ⟶ (restrHom i).obj G =>
        (γ.hom.app ((objRestr i x).obj s)).map) e
    change F.obj.map _ ≫ α.hom.app x = F.obj.map _ ≫ β.hom.app x
    rw [α.hom.naturality, β.hom.naturality]
    exact congrArg (· ≫ _) h1

omit [i.Faithful] in
/-- The restriction is full on the transformations. -/
theorem restrHom_full : (restrHom i : CartHom X Y ⥤ _).Full where
  map_surjective {F G} γ := by
    let g (a : (restrBased i X).obj) : F.obj.obj a.pt ⟶ G.obj.obj a.pt := (γ.hom.app a).map
    have hg (a) : Y.p.IsHomLift (𝟙 (i.obj a.base)) (g a) := by
      rw [← i.map_id]
      exact Restr.lift_map (p := Y.p) (i := i) _ _ (γ.hom.isHomLift' a)
    have gw {a a' : (restrBased i X).obj} (h : a ⟶ a') :
        F.obj.map h.map ≫ g a' = g a ≫ G.obj.map h.map :=
      congrArg Restr.Hom.map (γ.hom.naturality h)
    have H (x : X.obj) := gluesHom_toOver i hY (X.p.obj x) _ (mapGlue F x) (𝟙 _)
      (G.obj.w_obj x) (fun s => g ((objRestr i x).obj s) ≫ G.obj.map ((objGlue i x).leg s))
      (fun s => by
        have h1 := hg ((objRestr i x).obj s)
        have h2 : X.p.IsHomLift s.hom ((objGlue i x).leg s) :=
          ((objGlue i x).cart s).toIsHomLift
        have h3 := comp_over h1 (G.obj.preserves_isHomLift s.hom ((objGlue i x).leg s))
        rw [Category.id_comp] at h3
        rw [Category.comp_id]
        exact h3)
      (fun {s s'} h => by
        have h1 := gw ((objRestr i x).map h)
        have h2 := congrArg G.obj.map ((objGlue i x).w h)
        rw [G.obj.map_comp] at h2
        rw [← h2, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) h1)
    choose f hf hfu using H
    have key {a : (restrBased i X).obj} {x : X.obj} (t : i.obj a.base ⟶ X.p.obj x)
        (m : a.pt ⟶ x) (hm : X.p.IsHomLift t m) : F.obj.map m ≫ f x = g a ≫ G.obj.map m := by
      have h1 := (hf x).2 (CostructuredArrow.mk t)
      have h2 := gw (factor m hm)
      conv_lhs => rw [← factor_fac m hm, F.obj.map_comp, Category.assoc]
      conv_rhs => rw [← factor_fac m hm, G.obj.map_comp, ← Category.assoc, ← h2, Category.assoc]
      exact congrArg (_ ≫ ·) h1
    have nat {x x' : X.obj} (m : x ⟶ x') : F.obj.map m ≫ f x' = f x ≫ G.obj.map m := by
      have h1 := (hf x).1
      have h2 := (hf x').1
      refine (gluesHom_toOver i hY (X.p.obj x)).ext (mapGlue F x) (g := X.p.map m)
        inferInstance inferInstance fun s => ?_
      have h3 := ((objGlue i x).cart s).toIsHomLift
      have h4 := key (a := (objRestr i x).obj s) (s.hom ≫ X.p.map m) ((objGlue i x).leg s ≫ m)
        (comp_over h3 (IsHomLift.map X.p m))
      change F.obj.map _ ≫ F.obj.map m ≫ f x' = F.obj.map _ ≫ f x ≫ G.obj.map m
      rw [F.obj.map_comp, G.obj.map_comp, Category.assoc] at h4
      rw [h4, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) ((hf x).2 s).symm
    let α : F.obj ⟶ G.obj :=
      { app := f
        naturality := fun _ _ m => nat m
        isHomLift' := fun x => (hf x).1 }
    refine ⟨ObjectProperty.homMk α, ?_⟩
    apply ObjectProperty.hom_ext
    apply BasedNatTrans.homCategory.ext
    ext a
    refine Restr.hom_ext (p := Y.p) (i := i) ((restrTrans i α).isHomLift' a)
      (γ.hom.isHomLift' a) ?_
    have h1 := key (a := a) (x := a.pt) (eqToHom a.isOver.symm) (𝟙 _)
      (IsHomLift.id_lift_eqToHom_domain a.isOver.symm a.isOver)
    rw [F.obj.map_id, G.obj.map_id, Category.id_comp, Category.comp_id] at h1
    exact h1

end Full

section EssSurj

variable {i} {K : GrothendieckTopology S} [i.Full] [i.Faithful] [i.IsCoverDense K]
  [X.p.IsFibered] [Y.p.IsFibered] (hY : IsDescentStack Y.p K)
  (Φ : CartHom (restrBased i X) (restrBased i Y))

/-- The images by `Φ` of the inverse images of `x`. -/
@[implicit_reducible]
noncomputable def imageSection (x : X.obj) :
    CartSection Y.p (CostructuredArrow.toOver i (X.p.obj x)) where
  F := objRestr i x ⋙ Φ.obj.toFunctor ⋙ Restr.incl Y.p i
  cart h := Restr.isCartesian_map (Φ.property _ _ (objRestr_cart h))

include hY in
theorem exists_imageGlue (x : X.obj) : Nonempty (imageSection Φ x).Glue :=
  hY.gluesObj_of_covers (covers_toOver (K := K) _) _

/-- The gluing of the images by `Φ` of the inverse images of `x`. -/
@[implicit_reducible]
noncomputable def imageGlue (x : X.obj) : (imageSection Φ x).Glue :=
  (exists_imageGlue hY Φ x).some

section Comparison

variable {a a' : (restrBased i X).obj} {x x' : X.obj} {t : i.obj a.base ⟶ X.p.obj x}
  {t' : i.obj a'.base ⟶ X.p.obj x}

omit [i.Full] [i.Faithful] [X.p.IsFibered] [Y.p.IsFibered] in
theorem lift_image {R T : C} {f : R ⟶ T} {b b' : (restrBased i X).obj} {φ : b ⟶ b'}
    (h : (restrBased i X).p.IsHomLift f φ) : Y.p.IsHomLift (i.map f) (Φ.obj.map φ).map :=
  Restr.lift_map (p := Y.p) (i := i) _ _ (Φ.obj.preserves_isHomLift f φ)

/-- The arrow from the image of an object over `x` to the glued object. -/
noncomputable def imageLeg (m : a.pt ⟶ x) (hm : X.p.IsHomLift t m) :
    (Φ.obj.obj a).pt ⟶ (imageGlue hY Φ x).pt :=
  (Φ.obj.map (factor m hm)).map ≫ (imageGlue hY Φ x).leg (CostructuredArrow.mk t)

theorem imageLeg_over (m : a.pt ⟶ x) (hm : X.p.IsHomLift t m) :
    Y.p.IsHomLift t (imageLeg hY Φ m hm) := by
  have h1 := lift_image Φ (Restr.isHomLift_base (factor m hm))
  have h2 := comp_over h1 ((imageGlue hY Φ x).cart (CostructuredArrow.mk t)).toIsHomLift
  have h3 : i.map (𝟙 a.base) ≫ t = t := by rw [i.map_id, Category.id_comp]
  exact (congrArg (fun k => Y.p.IsHomLift k (imageLeg hY Φ m hm)) h3).mp h2

theorem imageLeg_cart (m : a.pt ⟶ x) (hm : X.p.IsCartesian t m) :
    Y.p.IsCartesian t (imageLeg hY Φ m hm.toIsHomLift) := by
  have h1 := Restr.isCartesian_map (Φ.property _ _ (factor_cart m hm))
  have h2 := (imageGlue hY Φ x).cart (CostructuredArrow.mk t)
  have h3 : i.map (𝟙 a.base) ≫ t = t := by rw [i.map_id, Category.id_comp]
  exact (congrArg (fun k => Y.p.IsCartesian k (imageLeg hY Φ m hm.toIsHomLift)) h3).mp
    (comp_cart h1 h2)

theorem map_imageLeg (h : a' ⟶ a) (m : a.pt ⟶ x) (hm : X.p.IsHomLift t m) (m' : a'.pt ⟶ x)
    (hm' : X.p.IsHomLift t' m') (e : h.map ≫ m = m') (et : i.map h.base ≫ t = t') :
    (Φ.obj.map h).map ≫ imageLeg hY Φ m hm = imageLeg hY Φ m' hm' := by
  have h1 := congrArg (fun k => (Φ.obj.map k).map) (comp_factor h m hm m' hm' e et)
  have h2 := (imageGlue hY Φ x).w
    (CostructuredArrow.homMk h.base et : CostructuredArrow.mk t' ⟶ CostructuredArrow.mk t)
  simp only [Functor.map_comp] at h1
  change (Φ.obj.map h).map ≫ (Φ.obj.map (factor m hm)).map ≫ _ =
    (Φ.obj.map (factor m' hm')).map ≫ _
  rw [← h2, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h1.symm

theorem leg_eq (s : CostructuredArrow i (X.p.obj x)) :
    imageLeg hY Φ (a := (objRestr i x).obj s) ((objGlue i x).leg s)
      ((objGlue i x).cart s).toIsHomLift = (imageGlue hY Φ x).leg s := by
  have h1 : factor (a := (objRestr i x).obj s) ((objGlue i x).leg s)
      ((objGlue i x).cart s).toIsHomLift = 𝟙 _ := by
    have h2 := (factor (a := (objRestr i x).obj s) ((objGlue i x).leg s)
      ((objGlue i x).cart s).toIsHomLift).lift
    have h3 : i.map (𝟙 s.left) = 𝟙 _ := i.map_id _
    refine Restr.Hom.ext rfl (cart_ext ((objGlue i x).cart s) (𝟙 _)
      (h3 ▸ h2) (IsHomLift.id ((objSection i x).over_left s)) ?_)
    exact (factor_fac _ _).trans (Category.id_comp _).symm
  have h4 := congrArg Restr.Hom.map ((congrArg Φ.obj.map h1).trans (Φ.obj.map_id _))
  exact (congrArg (· ≫ (imageGlue hY Φ x).leg s) h4).trans (Category.id_comp _)

theorem exists_imageMap (m : x ⟶ x') :
    ∃ φ : (imageGlue hY Φ x).pt ⟶ (imageGlue hY Φ x').pt, Y.p.IsHomLift (X.p.map m) φ ∧
      ∀ (a : (restrBased i X).obj) (t : i.obj a.base ⟶ X.p.obj x) (n : a.pt ⟶ x)
        (hn : X.p.IsHomLift t n), imageLeg hY Φ n hn ≫ φ =
          imageLeg hY Φ (n ≫ m) (comp_over hn (IsHomLift.map X.p m)) := by
  have hl (s) : X.p.IsHomLift s.hom ((objGlue i x).leg s) := ((objGlue i x).cart s).toIsHomLift
  obtain ⟨φ, ⟨hφ, eφ⟩, -⟩ := gluesHom_toOver i hY (X.p.obj x) _ (imageGlue hY Φ x) (X.p.map m)
    (imageGlue hY Φ x').isOver
    (fun s => imageLeg hY Φ (a := (objRestr i x).obj s) ((objGlue i x).leg s ≫ m)
      (comp_over (hl s) (IsHomLift.map X.p m)))
    (fun s => imageLeg_over hY Φ (a := (objRestr i x).obj s) ((objGlue i x).leg s ≫ m)
      (comp_over (hl s) (IsHomLift.map X.p m)))
    (fun {s s'} h => map_imageLeg hY Φ ((objRestr i x).map h) _ _ _ _
      (by rw [← (objGlue i x).w h, Category.assoc]; rfl)
      (by rw [← Category.assoc]; exact congrArg (· ≫ _) (CostructuredArrow.w h)))
  refine ⟨φ, hφ, fun a t n hn => ?_⟩
  have h1 := eφ (CostructuredArrow.mk t)
  change ((Φ.obj.map (factor n hn)).map ≫ _) ≫ φ = _
  rw [Category.assoc, h1]
  exact map_imageLeg hY Φ (factor n hn) _ _ _ _
    (by rw [← Category.assoc, factor_fac])
    (by
      change i.map (𝟙 _) ≫ t ≫ X.p.map m = t ≫ X.p.map m
      rw [i.map_id, Category.id_comp])

theorem image_ext {T : S} {g : X.p.obj x ⟶ T} {w : Y.obj} {φ ψ : (imageGlue hY Φ x).pt ⟶ w}
    (hφ : Y.p.IsHomLift g φ) (hψ : Y.p.IsHomLift g ψ)
    (h : ∀ (a : (restrBased i X).obj) (t : i.obj a.base ⟶ X.p.obj x) (n : a.pt ⟶ x)
      (hn : X.p.IsHomLift t n), imageLeg hY Φ n hn ≫ φ = imageLeg hY Φ n hn ≫ ψ) : φ = ψ :=
  (gluesHom_toOver i hY (X.p.obj x)).ext (imageGlue hY Φ x) hφ hψ fun s => by
    rw [← leg_eq]
    exact h ((objRestr i x).obj s) s.hom _ _

end Comparison

/-- The extension of `Φ` on the arrows. -/
noncomputable def imageMap {x x' : X.obj} (m : x ⟶ x') :
    (imageGlue hY Φ x).pt ⟶ (imageGlue hY Φ x').pt := (exists_imageMap hY Φ m).choose

theorem imageMap_over {x x' : X.obj} (m : x ⟶ x') :
    Y.p.IsHomLift (X.p.map m) (imageMap hY Φ m) := (exists_imageMap hY Φ m).choose_spec.1

@[reassoc]
theorem imageLeg_map {x x' : X.obj} (m : x ⟶ x') {a : (restrBased i X).obj}
    {t : i.obj a.base ⟶ X.p.obj x} (n : a.pt ⟶ x) (hn : X.p.IsHomLift t n) :
    imageLeg hY Φ n hn ≫ imageMap hY Φ m =
      imageLeg hY Φ (n ≫ m) (comp_over hn (IsHomLift.map X.p m)) :=
  (exists_imageMap hY Φ m).choose_spec.2 a t n hn

theorem imageLeg_congr {x : X.obj} {a : (restrBased i X).obj} {t t' : i.obj a.base ⟶ X.p.obj x}
    {n n' : a.pt ⟶ x} (hn : X.p.IsHomLift t n) (hn' : X.p.IsHomLift t' n') (e : n = n')
    (e' : t = t') : imageLeg hY Φ n hn = imageLeg hY Φ n' hn' := by
  subst e e'; rfl

/-- The extension of `Φ` to `X`. -/
noncomputable def extend : X ⥤ᵇ Y where
  obj x := (imageGlue hY Φ x).pt
  map m := imageMap hY Φ m
  map_id x := image_ext hY Φ (imageMap_over hY Φ (𝟙 x))
    (by rw [X.p.map_id]; exact IsHomLift.id (imageGlue hY Φ x).isOver) fun a t n hn => by
      rw [imageLeg_map]
      exact (imageLeg_congr hY Φ _ _ (Category.comp_id _) (by simp)).trans
        (Category.comp_id _).symm
  map_comp {x y z} m n := image_ext hY Φ (imageMap_over hY Φ (m ≫ n))
    (by rw [X.p.map_comp]; exact comp_over (imageMap_over hY Φ m) (imageMap_over hY Φ n))
    fun a t l hl => by
      rw [imageLeg_map, imageLeg_map_assoc, imageLeg_map]
      exact imageLeg_congr hY Φ _ _ (Category.assoc _ _ _).symm (by simp)
  w := CategoryTheory.Functor.ext (fun x => (imageGlue hY Φ x).isOver) fun x y m => by
    have := imageMap_over hY Φ m
    exact IsHomLift.fac' Y.p (X.p.map m) (imageMap hY Φ m)

theorem extend_cart ⦃R T : S⦄ (f : R ⟶ T) ⦃x y : X.obj⦄ (m : x ⟶ y)
    (h : X.p.IsCartesian f m) : Y.p.IsCartesian f ((extend hY Φ).map m) := by
  obtain ⟨⟩ := h.toIsHomLift
  refine (gluesHom_toOver i hY (X.p.obj x)).isCartesian (imageGlue hY Φ x)
    (imageMap_over hY Φ m) fun s => ?_
  have h1 := (objGlue i x).cart s
  have h2 := comp_cart h1 h
  have h3 : (imageGlue hY Φ x).leg s ≫ imageMap hY Φ m = _ :=
    (congrArg (· ≫ imageMap hY Φ m) (leg_eq hY Φ s).symm).trans (imageLeg_map hY Φ m _ _)
  exact (congrArg (Y.p.IsCartesian (s.hom ≫ X.p.map m)) h3).mpr
    (imageLeg_cart hY Φ (a := (objRestr i x).obj s) ((objGlue i x).leg s ≫ m) h2)

omit [i.Full] [i.Faithful] [X.p.IsFibered] in
theorem self_over (a : (restrBased i X).obj) :
    X.p.IsHomLift (eqToHom a.isOver.symm) (𝟙 a.pt) :=
  IsHomLift.id_lift_eqToHom_domain a.isOver.symm a.isOver

omit [i.Full] [i.Faithful] [X.p.IsFibered] in
theorem self_cart (a : (restrBased i X).obj) :
    X.p.IsCartesian (eqToHom a.isOver.symm) (𝟙 a.pt) := by
  have h := self_over a
  exact (Functor.IsStronglyCartesian.of_isIso X.p (eqToHom a.isOver.symm)
    (𝟙 a.pt)).isCartesian_of_isStronglyCartesian

omit [Y.p.IsFibered] in
theorem lift_of_eqToHom {R R' : S} (h : R = R') {b c : Y.obj} {φ : b ⟶ c}
    (hφ : Y.p.IsCartesian (eqToHom h) φ) : Y.p.IsCartesian (𝟙 R) φ := by
  subst h; exact hφ

/-- The comparison of `Φ` with the restriction of its extension. -/
noncomputable def extendComp (a : (restrBased i X).obj) :
    Φ.obj.obj a ⟶ (restrFunctor i (extend hY Φ)).obj a :=
  Restr.homMk (p := Y.p) (i := i) (𝟙 a.base) (Φ.obj.w_obj a) rfl
    (imageLeg hY Φ (𝟙 a.pt) (self_over a)) (by
      rw [i.map_id]
      exact (lift_of_eqToHom a.isOver.symm (imageLeg_cart hY Φ _ (self_cart a))).toIsHomLift)

theorem extendComp_cart (a : (restrBased i X).obj) :
    (restrBased i Y).p.IsCartesian (𝟙 a.base) (extendComp hY Φ a) :=
  Restr.isCartesian_of_map (Restr.homMk_lift ..) (by
    rw [i.map_id]
    exact lift_of_eqToHom a.isOver.symm (imageLeg_cart hY Φ _ (self_cart a)))

theorem extendComp_isIso (a : (restrBased i X).obj) : IsIso (extendComp hY Φ a) := by
  have := extendComp_cart hY Φ a
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso (restrBased i Y).p (𝟙 a.base) _

theorem extendComp_naturality {a b : (restrBased i X).obj} (h : a ⟶ b) :
    Φ.obj.map h ≫ extendComp hY Φ b =
      extendComp hY Φ a ≫ (restrFunctor i (extend hY Φ)).map h := by
  have h0 := Restr.isHomLift_base h
  have h1 := comp_over (Φ.obj.preserves_isHomLift h.base h) (extendComp_cart hY Φ b).toIsHomLift
  have h2 := comp_over (extendComp_cart hY Φ a).toIsHomLift
    ((restrFunctor i (extend hY Φ)).preserves_isHomLift h.base h)
  rw [Category.comp_id] at h1
  rw [Category.id_comp] at h2
  refine Restr.hom_ext h1 h2 ?_
  have h3 := comp_over (self_over a) (IsHomLift.map X.p h.map)
  refine (map_imageLeg hY Φ h (𝟙 b.pt) (self_over b) (𝟙 a.pt ≫ h.map) h3
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_).trans
    (imageLeg_map hY Φ h.map (𝟙 a.pt) (self_over a)).symm
  have := h.lift
  rw [IsHomLift.fac' X.p (i.map h.base) h.map]
  simp

include hY in
/-- Every cartesian functor between the restrictions extends to the stacks. -/
theorem restrHom_essSurj : (restrHom i : CartHom X Y ⥤ _).EssSurj where
  mem_essImage Φ := by
    have := extendComp_isIso hY Φ
    let e : Φ.obj.toFunctor ≅ (restrFunctor i (extend hY Φ)).toFunctor :=
      NatIso.ofComponents (fun a => asIso (extendComp hY Φ a))
        (fun h => extendComp_naturality hY Φ h)
    exact ⟨⟨extend hY Φ, extend_cart hY Φ⟩, ⟨(ObjectProperty.isoMk _ (BasedNatIso.mkNatIso e
      fun a => (extendComp_cart hY Φ a).toIsHomLift)).symm⟩⟩

include hY in
/-- The restriction to a dense subsite is an equivalence on the categories of the cartesian
functors with values in a stack. -/
theorem restrHom_isEquivalence : (restrHom i : CartHom X Y ⥤ _).IsEquivalence where
  faithful := restrHom_faithful i hY
  full := restrHom_full i hY
  essSurj := restrHom_essSurj hY

end EssSurj

end LeanPool.StacksDenseSubsite
