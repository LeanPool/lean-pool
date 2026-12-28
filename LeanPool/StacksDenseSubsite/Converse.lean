/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Restriction

/-!
# Stacks from their restriction to a dense subsite

Let `C` be a dense subsite of `S`, with a fully faithful functor `i : C ⥤ S`. A fibred category
over `S` is a stack if its restriction to `C` is a stack and if the arrows and the objects are glued
along the family of all the arrows `i(U) ⟶ E`, for every object `E` of `S`.

## Main results

* `gluesHom_of_restr`, `gluesObj_of_restr`: gluing along a covering diagram of objects of `C`;
* `isDescentStack_of_restr`: the criterion.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory

namespace LeanPool.StacksDenseSubsite

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {X : Type u₂}
  [Category.{v₂} X] {p : X ⥤ S} {i : C ⥤ S} {J : GrothendieckTopology C}
  {K : GrothendieckTopology S}

/-- The objects of `C` over `E` whose arrow to `E` is in the sieve `R`. -/
abbrev sieveObjects (i : C ⥤ S) {E : S} (R : Sieve E) :
    ObjectProperty.FullSubcategory (fun c : CostructuredArrow i E => R c.hom) ⥤
      CostructuredArrow i E := ObjectProperty.ι _

theorem covers_sieveObjects [i.IsCoverDense K] {E : S} {R : Sieve E} (hR : R ∈ K E) :
    Covers K (sieveObjects i R ⋙ CostructuredArrow.toOver i E) := fun f =>
  K.transitive (K.pullback_stable f.hom hR) _ fun V t ht =>
    K.superset_covering (by
      rintro W _ ⟨⟨U, l, m, rfl⟩⟩
      exact ⟨⟨CostructuredArrow.mk (m ≫ t ≫ f.hom), R.downward_closed ht m⟩,
        Over.homMk (m ≫ t) (Category.assoc _ _ _), l, (Category.assoc _ _ _).symm⟩)
      (i.is_cover_of_isCoverDense K V)

section Converse

variable [i.Full] [i.Faithful] [i.IsDenseSubsite J K] [p.IsFibered]
  {I : Type u₃} [Category.{v₃} I]

/-- The part over `i(U)` of a diagram of objects of `C`, as a diagram of objects of `C/U`. -/
@[implicit_reducible]
noncomputable def sliceBase {E : S} (P : I ⥤ CostructuredArrow i E) (b : CostructuredArrow i E) :
    CostructuredArrow (P ⋙ CostructuredArrow.toOver i E) ((CostructuredArrow.toOver i E).obj b) ⥤
      Over b.left where
  obj c := Over.mk (i.preimage (X := (P.obj c.left).left) (Y := b.left) c.hom.left)
  map h := Over.homMk (P.map h.left).left (i.map_injective ((i.map_comp _ _).trans
    ((congrArg (i.map _ ≫ ·) (i.map_preimage _)).trans
      ((slice_w h).trans (i.map_preimage _).symm))))
  map_id c := Over.OverMorphism.ext (congrArg CommaMorphism.left (P.map_id c.left) :)
  map_comp h k := Over.OverMorphism.ext
    (congrArg CommaMorphism.left (P.map_comp h.left k.left) :)

omit [i.Full] [i.Faithful] in
theorem homMk_heq {T A B : S} {a a' : A ⟶ T} {b b' : B ⟶ T} (ha : a = a') (hb : b = b') (t : A ⟶ B)
    (h : t ≫ b = a) (h' : t ≫ b' = a') :
    HEq (Over.homMk t h : Over.mk a ⟶ Over.mk b) (Over.homMk t h' : Over.mk a' ⟶ Over.mk b') := by
  subst ha hb
  rfl

theorem sliceBase_post {E : S} (P : I ⥤ CostructuredArrow i E) (b : CostructuredArrow i E) :
    sliceBase P b ⋙ Over.post i =
      slice (P ⋙ CostructuredArrow.toOver i E) ((CostructuredArrow.toOver i E).obj b) := by
  exact CategoryTheory.Functor.hext (fun c => congrArg Over.mk (i.map_preimage c.hom.left))
    fun c d h => homMk_heq (i.map_preimage _) (i.map_preimage _) (i.map (P.map h.left).left)
      ((congrArg (i.map _ ≫ ·) (i.map_preimage _)).trans
        ((slice_w h).trans (i.map_preimage _).symm)) (slice_w h)

theorem covers_sliceBase {E : S} {P : I ⥤ CostructuredArrow i E}
    (hP : Covers K (P ⋙ CostructuredArrow.toOver i E)) (b : CostructuredArrow i E) :
    Covers J (sliceBase P b) := fun g => by
  rw [← Functor.functorPushforward_mem_iff J K i]
  refine K.superset_covering ?_
    (hP.slice ((CostructuredArrow.toOver i E).obj b) (Over.mk (i.map g.hom)))
  rintro W _ ⟨c, m, k, rfl⟩
  have hm : m.left ≫ i.map g.hom = c.hom.left := Over.w m
  exact ⟨(P.obj c.left).left, i.preimage m.left, k,
    ⟨c, Over.homMk (i.preimage m.left) (i.map_injective ((i.map_comp _ _).trans
      ((congrArg (· ≫ i.map g.hom) (i.map_preimage _)).trans (hm.trans (i.map_preimage _).symm)))),
      𝟙 _, Category.id_comp _⟩, (congrArg (k ≫ ·) (i.map_preimage _)).symm⟩

instance {E : S} (P : I ⥤ CostructuredArrow i E) [P.Faithful] (b : CostructuredArrow i E) :
    (sliceBase P b).Faithful where
  map_injective {_ _} _ _ e := CostructuredArrow.hom_ext _ _ (P.map_injective
    (CostructuredArrow.hom_ext _ _ (congrArg CommaMorphism.left e :)))

instance {E : S} (P : I ⥤ CostructuredArrow i E) [P.Full] (b : CostructuredArrow i E) :
    (sliceBase P b).Full where
  map_surjective {c d} t := by
    have ht : i.map t.left ≫ d.hom.left = c.hom.left :=
      (congrArg (i.map t.left ≫ ·) (i.map_preimage _)).symm.trans ((i.map_comp _ _).symm.trans
        ((congrArg i.map (Over.w t)).trans (i.map_preimage _)))
    have h1 : d.hom.left ≫ b.hom = (P.obj d.left).hom := Over.w d.hom
    have h2 : c.hom.left ≫ b.hom = (P.obj c.left).hom := Over.w c.hom
    let m : P.obj c.left ⟶ P.obj d.left := CostructuredArrow.homMk t.left
      ((congrArg (i.map t.left ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ b.hom) ht).trans h2)))
    exact ⟨CostructuredArrow.homMk (P.preimage m) (Over.OverMorphism.ext
      ((congrArg (fun k : P.obj c.left ⟶ P.obj d.left => i.map k.left ≫ d.hom.left)
         (P.map_preimage m)).trans ht)),
      Over.OverMorphism.ext (congrArg (fun k : P.obj c.left ⟶ P.obj d.left => k.left)
         (P.map_preimage m))⟩

variable (hr : IsDescentStack (Restr.proj p i) J)

include hr in
/-- Gluing of arrows along a full covering diagram of objects of `C`. -/
theorem gluesHom_of_restr {E : S} (h : GluesHom p (CostructuredArrow.toOver i E))
    {P : I ⥤ CostructuredArrow i E} [P.Full] [P.Faithful]
    (hP : Covers K (P ⋙ CostructuredArrow.toOver i E)) :
    GluesHom p (P ⋙ CostructuredArrow.toOver i E) :=
  h.trans (fun b => sliceBase_post P b ▸
    Restr.gluesHom_iff.1 (hr.gluesHom_of_covers (covers_sliceBase hP b))) P (𝟙 _)

include hr in
/-- Gluing of objects along a full covering diagram of objects of `C`. -/
theorem gluesObj_of_restr {E : S} (h : GluesObj p (CostructuredArrow.toOver i E))
    {P : I ⥤ CostructuredArrow i E} [P.Full] [P.Faithful]
    (hP : Covers K (P ⋙ CostructuredArrow.toOver i E)) :
    GluesObj p (P ⋙ CostructuredArrow.toOver i E) := by
  have h1 (b) : GluesObj p (slice (P ⋙ CostructuredArrow.toOver i E)
      ((CostructuredArrow.toOver i E).obj b)) := sliceBase_post P b ▸
    Restr.gluesObj_iff.1 (hr.gluesObj_of_covers (covers_sliceBase hP b))
  exact fun D => h.trans (fun b => sliceBase_post P b ▸
    Restr.gluesHom_iff.1 (hr.gluesHom_of_covers (covers_sliceBase hP b))) P (𝟙 _) D
    fun b => h1 b _

omit [i.Full] [i.Faithful] [i.IsDenseSubsite J K] [p.IsFibered] in
/-- The part over `f` of a diagram of objects of `C`, as a diagram of objects of `C`. -/
@[implicit_reducible]
def sliceObjects {E : S} (P : I ⥤ CostructuredArrow i E) (f : Over E) :
    CostructuredArrow (P ⋙ CostructuredArrow.toOver i E) f ⥤ CostructuredArrow i f.left where
  obj c := CostructuredArrow.mk c.hom.left
  map h := CostructuredArrow.homMk (P.map h.left).left (slice_w h)
  map_id c := CostructuredArrow.hom_ext _ _ (congrArg CommaMorphism.left (P.map_id c.left) :)
  map_comp h k := CostructuredArrow.hom_ext _ _
    (congrArg CommaMorphism.left (P.map_comp h.left k.left) :)

instance {E : S} (P : I ⥤ CostructuredArrow i E) [P.Faithful] (f : Over E) :
    (sliceObjects P f).Faithful where
  map_injective {_ _} _ _ e := CostructuredArrow.hom_ext _ _ (P.map_injective
    (CostructuredArrow.hom_ext _ _ (congrArg CommaMorphism.left e :)))

instance {E : S} (P : I ⥤ CostructuredArrow i E) [P.Full] (f : Over E) :
    (sliceObjects P f).Full where
  map_surjective {c d} t := by
    have ht : i.map t.left ≫ d.hom.left = c.hom.left := CostructuredArrow.w t
    have h1 : d.hom.left ≫ f.hom = (P.obj d.left).hom := Over.w d.hom
    have h2 : c.hom.left ≫ f.hom = (P.obj c.left).hom := Over.w c.hom
    let m : P.obj c.left ⟶ P.obj d.left := CostructuredArrow.homMk t.left
      ((congrArg (i.map t.left ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f.hom) ht).trans h2)))
    exact ⟨CostructuredArrow.homMk (P.preimage m) (Over.OverMorphism.ext
      ((congrArg (fun k : P.obj c.left ⟶ P.obj d.left => i.map k.left ≫ d.hom.left)
         (P.map_preimage m)).trans ht)),
      CostructuredArrow.hom_ext _ _ (congrArg (fun k : P.obj c.left ⟶ P.obj d.left => k.left)
         (P.map_preimage m))⟩

include hr in
/-- A fibred category over `S` is a stack if its restriction to a dense subsite `C` is a stack
and if the arrows and the objects are glued along the objects of `C` over every object of `S`. -/
theorem isDescentStack_of_restr (hh : ∀ E : S, GluesHom p (CostructuredArrow.toOver i E))
    (ho : ∀ E : S, GluesObj p (CostructuredArrow.toOver i E)) : IsDescentStack p K := by
  have := Functor.IsDenseSubsite.isCoverDense J K i
  have hs {E : S} {R : Sieve E} (hR : R ∈ K E) (f : Over E) :
      GluesHom p (slice (sieveObjects i R ⋙ CostructuredArrow.toOver i E) f) :=
    gluesHom_of_restr hr (hh f.left) (P := sliceObjects (sieveObjects i R) f)
      ((covers_sieveObjects hR).slice f)
  let k {E : S} (R : Sieve E) := ObjectProperty.lift (fun f : Over E => R f.hom)
    (sieveObjects i R ⋙ CostructuredArrow.toOver i E) (fun c => c.property)
  exact
    { isFibered := inferInstance
      gluesHom := fun E R hR => GluesHom.refine (k R)
        (gluesHom_of_restr hr (hh E) (covers_sieveObjects hR)) fun f => hs hR f.obj
      gluesObj := fun E R hR => GluesObj.refine (k R)
        (gluesObj_of_restr hr (ho E) (covers_sieveObjects hR)) fun f => hs hR f.obj }

end Converse

end LeanPool.StacksDenseSubsite
