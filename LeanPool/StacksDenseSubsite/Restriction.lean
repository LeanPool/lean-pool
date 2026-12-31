/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Gluing
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Restriction of a stack to a dense subsite

Let `i : C ⥤ S` be a fully faithful functor and `p : X ⥤ S` a fibred category. The restriction of
`X` to `C` is the fibre product of `X` and `C` over `S`, a category over `C`. When `C` is a dense
subsite of `S`, the restriction of a stack is a stack.

## Main definitions

* `Restr`, `Restr.proj`: the restriction of a category over `S` to `C`.

## Main results

* `Restr.isCartesian_iff`: the cartesian arrows of the restriction;
* `IsDescentStack.restr`: the restriction of a stack is a stack.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory

namespace LeanPool.StacksDenseSubsite

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {X : Type u₂}
  [Category.{v₂} X]

/-- The objects of the restriction to `C` of a category over `S`. -/
structure Restr (p : X ⥤ S) (i : C ⥤ S) where
  /-- The object of `C`. -/
  base : C
  /-- The object of `X`. -/
  pt : X
  isOver : p.obj pt = i.obj base

namespace Restr

variable {p : X ⥤ S} {i : C ⥤ S}

/-- The arrows of the restriction. -/
@[ext]
structure Hom (a b : Restr p i) where
  /-- The arrow of `C`. -/
  base : a.base ⟶ b.base
  /-- The arrow of `X`. -/
  map : a.pt ⟶ b.pt
  lift : p.IsHomLift (i.map base) map

instance : Category (Restr p i) where
  Hom := Hom
  id a := ⟨𝟙 _, 𝟙 _, by rw [i.map_id]; exact IsHomLift.id a.isOver⟩
  comp f g := ⟨f.base ≫ g.base, f.map ≫ g.map, by
    have := f.lift
    have := g.lift
    rw [i.map_comp]; infer_instance⟩

variable (p i)

/-- The projection of the restriction to `C`. -/
@[simps, implicit_reducible]
def proj : Restr p i ⥤ C where
  obj a := a.base
  map f := f.base

/-- The projection of the restriction to `X`. -/
@[simps, implicit_reducible]
def incl : Restr p i ⥤ X where
  obj a := a.pt
  map f := f.map

variable {p i}

theorem isHomLift_base {a b : Restr p i} (φ : a ⟶ b) : (proj p i).IsHomLift φ.base φ :=
  IsHomLift.map (proj p i) φ

theorem lift_map {R T : C} {a b : Restr p i} (f : R ⟶ T) (φ : a ⟶ b)
    (h : (proj p i).IsHomLift f φ) : p.IsHomLift (i.map f) φ.map := by
  obtain ⟨⟩ := h
  exact φ.lift

theorem hom_ext {R T : C} {a b : Restr p i} {f : R ⟶ T} {φ ψ : a ⟶ b}
    (h : (proj p i).IsHomLift f φ) (h' : (proj p i).IsHomLift f ψ) (e : φ.map = ψ.map) :
    φ = ψ := by
  obtain ⟨⟩ := h
  have : (proj p i).IsHomLift φ.base ψ := h'
  exact Hom.ext (IsHomLift.eq_of_isHomLift (proj p i) φ.base ψ) e

/-- An arrow of the restriction, from an arrow of `X`. -/
def homMk {R T : C} {a b : Restr p i} (f : R ⟶ T) (ha : a.base = R) (hb : b.base = T)
    (ψ : a.pt ⟶ b.pt) (h : p.IsHomLift (i.map f) ψ) : a ⟶ b where
  base := eqToHom ha ≫ f ≫ eqToHom hb.symm
  map := ψ
  lift := by subst ha hb; simpa using h

theorem homMk_lift {R T : C} {a b : Restr p i} (f : R ⟶ T) (ha : a.base = R) (hb : b.base = T)
    (ψ : a.pt ⟶ b.pt) (h : p.IsHomLift (i.map f) ψ) :
    (proj p i).IsHomLift f (homMk f ha hb ψ h) :=
  IsHomLift.of_fac' (proj p i) f _ ha hb rfl

section Cartesian

variable [p.IsFibered]

theorem isCartesian_of_map {R T : C} {a b : Restr p i} {f : R ⟶ T} {φ : a ⟶ b}
    (h : (proj p i).IsHomLift f φ) (hc : p.IsCartesian (i.map f) φ.map) :
    (proj p i).IsCartesian f φ where
  universal_property {a'} φ' h' := by
    have ha : a.base = R := IsHomLift.domain_eq (proj p i) f φ
    have ha' : a'.base = R := IsHomLift.domain_eq (proj p i) f φ'
    have h1 : p.IsHomLift (𝟙 (i.obj R) ≫ i.map f) φ'.map := by
      rw [Category.id_comp]; exact lift_map f φ' h'
    have h2 : p.IsHomLift (i.map (𝟙 R)) (lift hc _ φ'.map h1) := by
      rw [i.map_id]; exact lift_over ..
    refine ⟨homMk (𝟙 R) ha' ha _ h2, ⟨homMk_lift .., ?_⟩, ?_⟩
    · have := homMk_lift (𝟙 R) ha' ha _ h2
      exact hom_ext (f := f) inferInstance h' (lift_fac hc (𝟙 _) φ'.map h1)
    · rintro χ ⟨hχ, rfl⟩
      refine hom_ext hχ (homMk_lift ..)
        (cart_ext hc (𝟙 _) ?_ (lift_over hc (𝟙 _) (χ ≫ φ).map h1) ?_)
      · rw [← i.map_id]; exact lift_map _ _ hχ
      · exact (lift_fac hc (𝟙 _) (χ ≫ φ).map h1).symm

theorem exists_cartesian {R T : C} (f : R ⟶ T) (b : Restr p i) (hb : b.base = T) :
    ∃ (a : Restr p i) (φ : a ⟶ b),
      (proj p i).IsCartesian f φ ∧ p.IsCartesian (i.map f) φ.map := by
  subst hb
  let a : Restr p i := ⟨R, _, Functor.IsPreFibered.pullbackObj_proj b.isOver (i.map f)⟩
  have h : p.IsCartesian (i.map f) (Functor.IsPreFibered.pullbackMap b.isOver (i.map f)) :=
    inferInstance
  exact ⟨a, homMk f rfl rfl _ h.toIsHomLift, isCartesian_of_map (homMk_lift ..) h, h⟩

theorem isCartesian_map {R T : C} {a b : Restr p i} {f : R ⟶ T} {φ : a ⟶ b}
    (h : (proj p i).IsCartesian f φ) : p.IsCartesian (i.map f) φ.map := by
  have h0 := h.toIsHomLift
  obtain ⟨a', φ', h', hc⟩ := exists_cartesian (p := p) (i := i) f b
    (IsHomLift.codomain_eq (proj p i) f φ)
  let e := Functor.IsCartesian.domainUniqueUpToIso (proj p i) f φ' φ
  have he : (proj p i).IsHomLift (𝟙 R) e.hom := inferInstance
  have : p.IsHomLift (𝟙 (i.obj R)) ((incl p i).mapIso e).hom := by
    rw [← i.map_id]; exact lift_map _ _ he
  have h2 : e.hom ≫ φ' = φ := Functor.IsCartesian.fac (proj p i) f φ' φ
  have := Functor.IsCartesian.of_iso_comp p (i.map f) φ'.map ((incl p i).mapIso e)
  rw [← h2]
  exact this

theorem isCartesian_iff {R T : C} {a b : Restr p i} {f : R ⟶ T} {φ : a ⟶ b}
    (h : (proj p i).IsHomLift f φ) :
    (proj p i).IsCartesian f φ ↔ p.IsCartesian (i.map f) φ.map :=
  ⟨isCartesian_map, isCartesian_of_map h⟩

instance : (proj p i).IsFibered where
  exists_isCartesian' {a R} f := by
    obtain ⟨b, φ, h, -⟩ := exists_cartesian f a rfl
    exact ⟨b, φ, h⟩
  comp {_ _ _} f g {_ _ _} φ ψ h h' := by
    have h1 := isCartesian_map h
    have h2 := isCartesian_map h'
    refine isCartesian_of_map inferInstance ?_
    rw [i.map_comp]
    exact Functor.IsFibered.comp (i.map f) (i.map g) φ.map ψ.map

/-! ## Cartesian sections of the restriction -/

variable {U : C} {I : Type u₃} [Category.{v₃} I] {P : I ⥤ Over U}

/-- The cartesian section of `X` given by a cartesian section of the restriction. -/
@[implicit_reducible]
def toBase (D : CartSection (proj p i) P) : CartSection p (P ⋙ Over.post i) where
  F := D.F ⋙ incl p i
  cart h := isCartesian_map (D.cart h)

/-- A gluing in the restriction gives a gluing in `X`. -/
@[implicit_reducible]
def toBaseGlue {D : CartSection (proj p i) P} (c : D.Glue) : (toBase D).Glue where
  pt := c.pt.pt
  isOver := c.pt.isOver.trans (congrArg i.obj c.isOver)
  leg a := (c.leg a).map
  cart a := isCartesian_map (c.cart a)
  w h := congrArg Hom.map (c.w h)

/-- The object of the restriction given by a gluing in `X`. -/
@[implicit_reducible]
def ofBaseGlue {D : CartSection (proj p i) P} (c : (toBase D).Glue) : D.Glue where
  pt := ⟨U, c.pt, c.isOver⟩
  isOver := rfl
  leg a := homMk (P.obj a).hom (D.over_left a) rfl (c.leg a) (c.cart a).toIsHomLift
  cart a := isCartesian_of_map (homMk_lift ..) (c.cart a)
  w {a b} h := hom_ext (f := (P.obj a).hom)
    (by
      have h1 := (D.cart h).toIsHomLift
      have h2 := homMk_lift (P.obj b).hom (D.over_left b) (b := ⟨U, c.pt, c.isOver⟩)
        rfl (c.leg b) (c.cart b).toIsHomLift
      rw [← Over.w (P.map h)]
      infer_instance)
    (homMk_lift ..) (c.w h)

/-- The functor to the restriction given by a cartesian section of `X`. -/
@[implicit_reducible]
def ofBaseFunctor (D : CartSection p (P ⋙ Over.post i)) : I ⥤ Restr p i where
  obj a := ⟨(P.obj a).left, D.F.obj a, D.over_left a⟩
  map h := ⟨(P.map h).left, D.F.map h, (D.cart h).toIsHomLift⟩
  map_id a := Hom.ext (congrArg CommaMorphism.left (P.map_id a) :) (D.F.map_id a)
  map_comp h k :=
    Hom.ext (congrArg CommaMorphism.left (P.map_comp h k) :) (D.F.map_comp h k)

/-- The cartesian section of the restriction given by a cartesian section of `X`. -/
@[implicit_reducible]
def ofBase (D : CartSection p (P ⋙ Over.post i)) : CartSection (proj p i) P where
  F := ofBaseFunctor D
  cart h := isCartesian_of_map (isHomLift_base ((ofBaseFunctor D).map h)) (D.cart h)

theorem gluesObj_iff : GluesObj (proj p i) P ↔ GluesObj p (P ⋙ Over.post i) := by
  refine ⟨fun h D => ?_, fun h D => (h (toBase D)).map ofBaseGlue⟩
  obtain ⟨c⟩ := h (ofBase D)
  exact ⟨toBaseGlue c⟩

theorem gluesHom_iff : GluesHom (proj p i) P ↔ GluesHom p (P ⋙ Over.post i) := by
  refine ⟨fun h => GluesHom.of_id fun D c w hw β hβ hβw => ?_, fun h D c E' g w hw β hβ hβw => ?_⟩
  · let w' : Restr p i := ⟨U, w, hw⟩
    let c' : (ofBase D).Glue := ofBaseGlue (D := ofBase D) c
    have h0 (a) : ((ofBase D).F.obj a).base = (P.obj a).left := rfl
    obtain ⟨φ, ⟨hφ, eφ⟩, hu⟩ := h (ofBase D) c' (𝟙 U) (w := w') rfl
      (fun a => homMk (P.obj a).hom (h0 a) rfl (β a) (hβ a))
      (fun a => by rw [Category.comp_id]; exact homMk_lift ..)
      (fun {a b} k => hom_ext (f := (P.obj a).hom)
        (by
          have h1 := ((ofBase D).cart k).toIsHomLift
          have h2 := homMk_lift (P.obj b).hom (h0 b) (b := w') rfl (β b) (hβ b)
          rw [← Over.w (P.map k)]
          infer_instance)
        (homMk_lift ..) (hβw k))
    refine ⟨φ.map, ⟨by rw [← i.map_id]; exact lift_map _ _ hφ,
      fun a => congrArg Hom.map (eφ a)⟩, fun ψ hψ => ?_⟩
    have h3 : p.IsHomLift (i.map (𝟙 U)) ψ := by rw [i.map_id]; exact hψ.1
    refine congrArg Hom.map (hu (homMk (a := c'.pt) (b := w') (𝟙 U) rfl rfl ψ h3)
      ⟨homMk_lift .., fun a => ?_⟩)
    have h4 := (c'.cart a).toIsHomLift
    have h5 := homMk_lift (a := c'.pt) (b := w') (𝟙 U) rfl rfl ψ h3
    exact hom_ext (f := (P.obj a).hom) inferInstance (homMk_lift ..) (hψ.2 a)
  · have h0 : w.base = E' := hw
    obtain ⟨φ, ⟨hφ, eφ⟩, hu⟩ := h (toBase D) (toBaseGlue c) (i.map g)
      (w.isOver.trans (congrArg i.obj h0)) (fun a => (β a).map)
      (fun a => by
        have := lift_map _ _ (hβ a)
        rwa [i.map_comp] at this)
      (fun k => congrArg Hom.map (hβw k))
    refine ⟨homMk g c.isOver h0 φ hφ, ⟨homMk_lift .., fun a => ?_⟩, fun ψ hψ => ?_⟩
    · have h1 := (c.cart a).toIsHomLift
      have h2 := homMk_lift (a := c.pt) (b := w) g c.isOver h0 φ hφ
      exact hom_ext (f := (P.obj a).hom ≫ g) inferInstance (hβ a) (eφ a)
    · exact hom_ext hψ.1 (homMk_lift ..)
        (hu ψ.map ⟨lift_map _ _ hψ.1, fun a => congrArg Hom.map (hψ.2 a)⟩)

end Cartesian

end Restr

/-! ## Dense subsites -/

section Dense

variable {p : X ⥤ S} {i : C ⥤ S} {J : GrothendieckTopology C} {K : GrothendieckTopology S}

/-- The arrows of `S` from the images of the objects of `C` cover. -/
theorem covers_toOver [i.IsCoverDense K] (E : S) : Covers K (CostructuredArrow.toOver i E) :=
  fun f => K.superset_covering (by
    rintro W _ ⟨⟨U, l, m, rfl⟩⟩
    exact ⟨CostructuredArrow.mk (m ≫ f.hom), Over.homMk m, l, rfl⟩)
    (i.is_cover_of_isCoverDense K f.left)

theorem covers_post [i.IsDenseSubsite J K] [i.Full] {U : C} {R : Sieve U} (hR : R ∈ J U) :
    Covers K (sieveDiagram R ⋙ Over.post i) := by
  have := Functor.IsDenseSubsite.isCoverDense J K i
  intro f
  have h1 : R.functorPushforward i ∈ K (i.obj U) :=
    (Functor.functorPushforward_mem_iff J K i).2 hR
  refine K.transitive (K.pullback_stable f.hom h1) _ fun V t ht => ?_
  refine K.superset_covering ?_ (i.is_cover_of_isCoverDense K V)
  rintro W _ ⟨⟨U', l, m, rfl⟩⟩
  obtain ⟨T, a, b, ha, e⟩ := ht
  refine ⟨⟨Over.mk (i.preimage (m ≫ b) ≫ a), R.downward_closed ha _⟩,
    Over.homMk (m ≫ t) ?_, l, (Category.assoc _ _ _).symm⟩
  change (m ≫ t) ≫ f.hom = i.map (i.preimage (m ≫ b) ≫ a)
  rw [i.map_comp, i.map_preimage, Category.assoc, Category.assoc, ← e]

instance [i.Faithful] {U : C} : (Over.post (X := U) i).Faithful where
  map_injective {_ _} _ _ e := Over.OverMorphism.ext (i.map_injective
    (congrArg CommaMorphism.left e :))

instance [i.Full] [i.Faithful] {U : C} : (Over.post (X := U) i).Full where
  map_surjective {a b} t := by
    have ht : t.left ≫ i.map b.hom = i.map a.hom := Over.w t
    exact ⟨Over.homMk (i.preimage t.left) (i.map_injective (by simpa using ht)), by ext; simp⟩

/-- The restriction of a stack to a dense subsite is a stack. -/
theorem IsDescentStack.restr [i.Full] [i.Faithful] [i.IsDenseSubsite J K]
    (hp : IsDescentStack p K) : IsDescentStack (Restr.proj p i) J := by
  have := hp.isFibered
  exact
    { isFibered := inferInstance
      gluesHom := fun U R hR => Restr.gluesHom_iff.2 (hp.gluesHom_of_covers (covers_post hR))
      gluesObj := fun U R hR => Restr.gluesObj_iff.2 (hp.gluesObj_of_covers (covers_post hR)) }

end Dense

end LeanPool.StacksDenseSubsite
