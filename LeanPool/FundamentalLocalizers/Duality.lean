/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FundamentalLocalizers.Basic

/-!
# Duality: `F ∈ W ↔ Fᵒᵖ ∈ W`, and the dual Theorem A

For a fundamental localizer `W`:

* `isAspherical_of_contraction`: a small category with an endofunctor `Φ` receiving natural
  transformations from the identity and from a constant functor is `W`-aspherical; in
  particular a small category with an initial object is `W`-aspherical
  (`isAspherical_of_hasInitial`);
* the twisted arrow category `TwistedArrow A`, whose projections `TwistedArrow A ⥤ A` and
  `TwistedArrow A ⥤ Aᵒᵖ` are in `W` (`target_mem`, `source_mem`): their categories over an object
  are contractible in the above sense;
* `mem_iff_op`: a functor is in `W` iff its opposite is (Grothendieck; Maltsiniotis, *La théorie
  de l'homotopie de Grothendieck*, Proposition 1.1.22), since `TwistedArrow F` commutes with both
  projections;
* `mem_of_structuredArrow`: the relative Theorem A with the categories `c\A` under objects, and
  `mem_of_isCoasphericalFunctor`, the dual Theorem A: a functor whose categories `b\A` are all
  `W`-aspherical is in `W`;
* `isAspherical_op_iff`: `A` is `W`-aspherical iff `Aᵒᵖ` is.
-/

@[expose] public section

namespace LeanPool.FundamentalLocalizers

open CategoryTheory Limits LeanPool.HomotopyTheoryOfCategories

universe u

variable {W : MorphismProperty Cat.{u, u}}

section Contraction

variable (hW : IsBasicLocalizer W)
include hW

/-- A small category `C` with an endofunctor `Φ` receiving natural transformations `𝟭 ⟶ Φ` and
`const T ⟶ Φ` from the identity and from a constant functor is `W`-aspherical. -/
theorem isAspherical_of_contraction {C : Type u} [SmallCategory C] (T : C) (Φ : C ⥤ C)
    (η : 𝟭 C ⟶ Φ) (κ : (Functor.const C).obj T ⟶ Φ) : IsAspherical W C := by
  have h1 : W Φ.toCatHom := (mem_iff_of_natTrans hW η).1 (functor_id_mem hW C)
  have h2 : W (Functor.star C ⋙ (Functor.const (Discrete PUnit.{u + 1})).obj T).toCatHom :=
    (mem_iff_of_natTrans hW κ).2 h1
  exact functor_retract hW ((Functor.const (Discrete PUnit.{u + 1})).obj T) (Functor.star C)
    (Functor.punit_ext' _ _) h2

/-- A small category with an initial object is `W`-aspherical. -/
theorem isAspherical_of_hasInitial (A : Type u) [SmallCategory A] [HasInitial A] :
    IsAspherical W A :=
  isAspherical_of_contraction hW (⊥_ A) (𝟭 A) (𝟙 _)
    { app _ := initial.to _
      naturality _ _ _ := initial.hom_ext _ _ }

end Contraction

/-- The *twisted arrow category* of `A`: its objects are the arrows `a → b` of `A`, and a morphism
`(a → b) → (a' → b')` is a pair `a' → a`, `b → b'` making the evident square commute. -/
structure TwistedArrow (A : Type u) [SmallCategory A] where
  /-- The source. -/
  src : A
  /-- The target. -/
  tgt : A
  /-- The arrow. -/
  hom : src ⟶ tgt

namespace TwistedArrow

variable {A : Type u} [SmallCategory A]

/-- Morphisms of `TwistedArrow A`. -/
@[ext]
structure Hom (x y : TwistedArrow A) where
  /-- On the sources, contravariantly. -/
  src : y.src ⟶ x.src
  /-- On the targets. -/
  tgt : x.tgt ⟶ y.tgt
  w : src ≫ x.hom ≫ tgt = y.hom

attribute [reassoc] Hom.w

instance : SmallCategory (TwistedArrow A) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by rw [Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨g.src ≫ f.src, f.tgt ≫ g.tgt, by
    rw [← g.w, ← f.w]
    simp only [Category.assoc]⟩
  id_comp _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _)

@[ext]
lemma hom_ext {x y : TwistedArrow A} {f g : x ⟶ y} (h₁ : Hom.src f = Hom.src g)
    (h₂ : Hom.tgt f = Hom.tgt g) : f = g :=
  Hom.ext h₁ h₂

@[simp]
lemma id_src (x : TwistedArrow A) : Hom.src (𝟙 x) = 𝟙 x.src := rfl

@[simp]
lemma id_tgt (x : TwistedArrow A) : Hom.tgt (𝟙 x) = 𝟙 x.tgt := rfl

@[simp]
lemma comp_src {x y z : TwistedArrow A} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.src (f ≫ g) = Hom.src g ≫ Hom.src f := rfl

@[simp]
lemma comp_tgt {x y z : TwistedArrow A} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.tgt (f ≫ g) = Hom.tgt f ≫ Hom.tgt g := rfl

variable (A) in
/-- The target, `TwistedArrow A → A`. -/
abbrev target : TwistedArrow A ⥤ A where
  obj x := x.tgt
  map f := Hom.tgt f

variable (A) in
/-- The source, `TwistedArrow A → A^o`. -/
abbrev source : TwistedArrow A ⥤ Aᵒᵖ where
  obj x := Opposite.op x.src
  map f := (Hom.src f).op

/-- The functor `TwistedArrow A ⥤ TwistedArrow B` induced by `f : A ⥤ B`. -/
@[simps]
def map {B : Type u} [SmallCategory B] (f : A ⥤ B) : TwistedArrow A ⥤ TwistedArrow B where
  obj x := ⟨f.obj x.src, f.obj x.tgt, f.map x.hom⟩
  map m := ⟨f.map (Hom.src m), f.map (Hom.tgt m), by
    rw [← f.map_comp, ← f.map_comp, Hom.w]⟩

variable (A) in
/-- `TwistedArrow A → TwistedArrow A^o`, `(a → b) ↦ (b → a)` in `A^o`. -/
@[simps]
def toOp : TwistedArrow A ⥤ TwistedArrow Aᵒᵖ where
  obj x := ⟨Opposite.op x.tgt, Opposite.op x.src, x.hom.op⟩
  map m := ⟨(Hom.tgt m).op, (Hom.src m).op, by
    rw [← op_comp, ← op_comp, Category.assoc, Hom.w]⟩

variable (A) in
/-- `TwistedArrow A^o → TwistedArrow A`, inverse to `toOp A`. -/
@[simps]
def ofOp : TwistedArrow Aᵒᵖ ⥤ TwistedArrow A where
  obj y := ⟨y.tgt.unop, y.src.unop, y.hom.unop⟩
  map m := ⟨(Hom.tgt m).unop, (Hom.src m).unop, by
    rw [← unop_comp, ← unop_comp, Category.assoc, Hom.w]⟩

end TwistedArrow

namespace TwistedArrow

variable {A : Type u} [SmallCategory A] (c : A)

/-- The object `(id_c, id_c)` of the category over `c` of the target functor. -/
abbrev idObj : CostructuredArrow (target A ⋙ 𝟭 A) c :=
  CostructuredArrow.mk (Y := (⟨c, c, 𝟙 c⟩ : TwistedArrow A)) (𝟙 c)

/-- The endofunctor `((a → b), b → c) ↦ ((a → c), id_c)` of the category over `c` of the
target functor. -/
def contraction : CostructuredArrow (target A ⋙ 𝟭 A) c ⥤ CostructuredArrow (target A ⋙ 𝟭 A) c where
  obj x := CostructuredArrow.mk (Y := (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : TwistedArrow A)) (𝟙 c)
  map {x y} m := CostructuredArrow.homMk
    (⟨Hom.src (x := x.left) (y := y.left) m.left, 𝟙 c, by
      have h : Hom.tgt (x := x.left) (y := y.left) m.left ≫ y.hom = x.hom :=
        CostructuredArrow.w m
      change Hom.src m.left ≫ (x.left.hom ≫ x.hom) ≫ 𝟙 c = y.left.hom ≫ y.hom
      rw [← Hom.w m.left, Category.comp_id, Category.assoc, Category.assoc,
        h]⟩ : TwistedArrow.Hom (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : TwistedArrow A)
          ⟨y.left.src, c, y.left.hom ≫ y.hom⟩)
    (by
      change 𝟙 c ≫ 𝟙 c = 𝟙 c
      rw [Category.comp_id])
  map_id _ := CostructuredArrow.hom_ext _ _ (TwistedArrow.hom_ext rfl rfl)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (TwistedArrow.hom_ext rfl (Category.comp_id _).symm)

/-- The natural transformation `𝟭 ⟶ contraction c`. -/
def toContraction : 𝟭 _ ⟶ contraction c where
  app x := CostructuredArrow.homMk
    (⟨𝟙 x.left.src, x.hom, by
      change 𝟙 _ ≫ x.left.hom ≫ x.hom = x.left.hom ≫ x.hom
      rw [Category.id_comp]⟩ :
      TwistedArrow.Hom x.left (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : TwistedArrow A))
    (by
      change x.hom ≫ 𝟙 c = x.hom
      rw [Category.comp_id])
  naturality x y m := by
    have h : Hom.tgt (x := x.left) (y := y.left) m.left ≫ y.hom = x.hom := CostructuredArrow.w m
    ext
    · change 𝟙 _ ≫ Hom.src m.left = Hom.src m.left ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · change Hom.tgt m.left ≫ y.hom = x.hom ≫ 𝟙 c
      rw [Category.comp_id, h]

/-- The natural transformation from the constant functor at `idObj c` to `contraction c`. -/
def constToContraction : (Functor.const _).obj (idObj c) ⟶ contraction c where
  app x := CostructuredArrow.homMk
    (⟨x.left.hom ≫ x.hom, 𝟙 c, by
      change (x.left.hom ≫ x.hom) ≫ 𝟙 c ≫ 𝟙 c = x.left.hom ≫ x.hom
      rw [Category.id_comp, Category.comp_id]⟩ :
      TwistedArrow.Hom (⟨c, c, 𝟙 c⟩ : TwistedArrow A)
        (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : TwistedArrow A))
    (by
      change 𝟙 c ≫ 𝟙 c = 𝟙 c
      rw [Category.comp_id])
  naturality x y m := by
    have h : Hom.tgt (x := x.left) (y := y.left) m.left ≫ y.hom = x.hom := CostructuredArrow.w m
    ext
    · change (y.left.hom ≫ y.hom) ≫ 𝟙 c = Hom.src m.left ≫ x.left.hom ≫ x.hom
      rw [← Hom.w m.left, Category.comp_id, Category.assoc, Category.assoc, h]
    · rfl

end TwistedArrow

section Duality

open TwistedArrow

variable (hW : IsBasicLocalizer W)
include hW

/-- The categories over an object `c` of the target functor `TwistedArrow A ⥤ A` are
`W`-aspherical. -/
theorem isAspherical_costructuredArrow_target {A : Type u} [SmallCategory A] (c : A) :
    IsAspherical W (CostructuredArrow (target A ⋙ 𝟭 A) c) :=
  isAspherical_of_contraction hW (idObj c) (contraction c) (toContraction c)
    (constToContraction c)

/-- The target functor `TwistedArrow A ⥤ A` is in `W`. -/
theorem target_mem (A : Type u) [SmallCategory A] : W (target A).toCatHom :=
  mem_of_isAsphericalFunctor hW (target A) (isAspherical_costructuredArrow_target hW)

/-- The source functor `TwistedArrow A ⥤ Aᵒᵖ` is in `W`. -/
theorem source_mem (A : Type u) [SmallCategory A] : W (source A).toCatHom := by
  have e : toOp A ⋙ ofOp A = 𝟭 _ := rfl
  have e' : ofOp A ⋙ toOp A = 𝟭 _ := rfl
  have h : W (toOp A).toCatHom :=
    functor_retract hW (ofOp A) (toOp A) e' (e ▸ functor_id_mem hW _)
  have es : source A = toOp A ⋙ target Aᵒᵖ := rfl
  rw [es]
  exact functor_comp_mem hW _ _ h (target_mem hW _)

/-- **Duality.** A functor between small categories is in a fundamental localizer `W` iff its
opposite is. -/
theorem mem_iff_op {X Y : Type u} [SmallCategory X] [SmallCategory Y] (f : X ⥤ Y) :
    W f.toCatHom ↔ W f.op.toCatHom := by
  have hc : target X ⋙ f = TwistedArrow.map f ⋙ target Y := rfl
  have hs : source X ⋙ f.op = TwistedArrow.map f ⋙ source Y := rfl
  exact (mem_iff_of_comm_sq hW (TwistedArrow.map f) (target X) (target Y) f hc.symm
    (target_mem hW X) (target_mem hW Y)).symm.trans
    (mem_iff_of_comm_sq hW (TwistedArrow.map f) (source X) (source Y) f.op hs.symm
      (source_mem hW X) (source_mem hW Y))

/-- **The relative Theorem A with categories under objects**: for `v : A ⥤ B` over
`w : B ⥤ C`, if every `c\A ⥤ c\B` is in `W`, then `v` is in `W`. -/
theorem mem_of_structuredArrow {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (v : A ⥤ B) (w : B ⥤ C)
    (h : ∀ c : C, W (StructuredArrow.pre c v w).toCatHom) : W v.toCatHom := by
  refine (mem_iff_op hW v).2 (hW.of_slices v.op w.op fun c' => ?_)
  have e1 : W (StructuredArrow.toCostructuredArrow (v ⋙ w) c'.unop).toCatHom :=
    functor_mem_of_adjunction hW (structuredArrowOpEquivalence (v ⋙ w) c'.unop).toAdjunction
  have e2 : W (StructuredArrow.toCostructuredArrow w c'.unop).toCatHom :=
    functor_mem_of_adjunction hW (structuredArrowOpEquivalence w c'.unop).toAdjunction
  have sq : (StructuredArrow.pre c'.unop v w).op ⋙ StructuredArrow.toCostructuredArrow w c'.unop =
      StructuredArrow.toCostructuredArrow (v ⋙ w) c'.unop ⋙
        CostructuredArrow.pre v.op w.op c' := rfl
  exact (mem_iff_of_comm_sq hW _ _ _ _ sq e1 e2).1 ((mem_iff_op hW _).1 (h c'.unop))

/-- **The dual Theorem A.** A functor `F : A ⥤ B` all of whose categories `b\A` under objects of
`B` are `W`-aspherical is in `W`. -/
theorem mem_of_isCoasphericalFunctor {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (hF : ∀ b : B, IsAspherical W (StructuredArrow b F)) : W F.toCatHom := by
  refine mem_of_structuredArrow hW F (𝟭 B) fun b => ?_
  have : HasInitial (StructuredArrow b (𝟭 B)) :=
    (StructuredArrow.mkIdInitial (T := 𝟭 B) (Y := b)).hasInitial
  have e : (StructuredArrow.pre b F (𝟭 B)).toCatHom ≫ (Functor.star _).toCatHom =
      (Functor.star (StructuredArrow b F)).toCatHom :=
    congrArg Functor.toCatHom (Functor.punit_ext' _ _)
  refine hW.of_postcomp _ (Functor.star _).toCatHom (isAspherical_of_hasInitial hW _) ?_
  rw [e]
  exact hF b

/-- The category `(Discrete PUnit)ᵒᵖ` is `W`-aspherical. -/
theorem isAspherical_punit_op : IsAspherical W (Discrete PUnit.{u + 1})ᵒᵖ :=
  isAspherical_of_contraction hW (Opposite.op ⟨⟨⟩⟩) (𝟭 _) (𝟙 _)
    { app X := Quiver.Hom.op (⟨Subsingleton.elim _ _⟩ : X.unop ⟶ ⟨⟨⟩⟩)
      naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _) }

/-- A small category `A` is `W`-aspherical iff `Aᵒᵖ` is. -/
theorem isAspherical_op_iff (A : Type u) [SmallCategory A] :
    IsAspherical W A ↔ IsAspherical W Aᵒᵖ := by
  have e : Functor.star Aᵒᵖ = (Functor.star A).op ⋙ Functor.star _ := Functor.punit_ext' _ _
  unfold IsAspherical
  rw [mem_iff_op hW, e]
  exact ⟨fun h => functor_comp_mem hW _ _ h (isAspherical_punit_op hW),
    fun h => functor_of_comp_right hW _ _ (isAspherical_punit_op hW) h⟩

end Duality

end LeanPool.FundamentalLocalizers
