/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Gluing cartesian sections of a fibred category

Let `p : X ⥤ S` be a fibred category and `P : I ⥤ S/E` a diagram of objects over `E`. A cartesian
section of `p` over `P` is a functor `F : I ⥤ X` over `S` whose arrows are cartesian; it is glued
by an object over `E` with cartesian arrows from the objects `F a`. When `P` is the inclusion of a
covering sieve, the cartesian sections are the descent data, and `p` is a stack when the objects
and the arrows can be glued along every covering sieve. This is the form of the definition of a
stack which compares the category over `E` with the category of the cartesian sections over a
covering sieve of `E`.

We compare the gluing along several diagrams, and we show that a stack has the gluing property for
every full subcategory of `S/E` which covers.

## Main definitions

* `CartSection`, `CartSection.Glue`: a cartesian section over a diagram, and a gluing of it;
* `GluesHom`, `GluesObj`: the arrows, or the objects, are glued along a diagram;
* `IsDescentStack`: the stacks over a site.

## Main results

* `GluesHom.isCartesian`: an arrow which is locally cartesian is cartesian;
* `GluesHom.trans`, `GluesObj.trans`, `GluesHom.refine`, `GluesObj.refine`: change of diagram;
* `IsDescentStack.gluesHom`, `IsDescentStack.gluesObj`: gluing along a full covering diagram.

## References

* J. Giraud, *Cohomologie non abélienne*, Grundlehren der mathematischen Wissenschaften 179,
  Springer (1971)
* The Stacks project, tag 026F
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory

namespace LeanPool.StacksDenseSubsite

variable {S : Type u₁} [Category.{v₁} S] {X : Type u₂} [Category.{v₂} X]

/-! ## Lifts through cartesian arrows -/

section Lift

variable {p : X ⥤ S} [p.IsFibered]

/-- The factorisation of an arrow through a cartesian arrow. -/
noncomputable def lift {R' R T : S} {a' a b : X} {f : R ⟶ T} {φ : a ⟶ b}
    (hφ : p.IsCartesian f φ) (k : R' ⟶ R) (ψ : a' ⟶ b) (hψ : p.IsHomLift (k ≫ f) ψ) : a' ⟶ a :=
  Functor.IsStronglyCartesian.map p f φ (g := k) rfl ψ

theorem lift_over {R' R T : S} {a' a b : X} {f : R ⟶ T} {φ : a ⟶ b}
    (hφ : p.IsCartesian f φ) (k : R' ⟶ R) (ψ : a' ⟶ b) (hψ : p.IsHomLift (k ≫ f) ψ) :
    p.IsHomLift k (lift hφ k ψ hψ) :=
  Functor.IsStronglyCartesian.map_isHomLift p f φ (g := k) rfl ψ

@[reassoc]
theorem lift_fac {R' R T : S} {a' a b : X} {f : R ⟶ T} {φ : a ⟶ b}
    (hφ : p.IsCartesian f φ) (k : R' ⟶ R) (ψ : a' ⟶ b) (hψ : p.IsHomLift (k ≫ f) ψ) :
    lift hφ k ψ hψ ≫ φ = ψ :=
  Functor.IsStronglyCartesian.fac p f φ (g := k) rfl ψ

/-- Two arrows over the same arrow are equal if they are equal after a cartesian arrow. -/
theorem cart_ext {R' R T : S} {a' a b : X} {f : R ⟶ T} {φ : a ⟶ b} (hφ : p.IsCartesian f φ)
    (k : R' ⟶ R) {χ χ' : a' ⟶ a} (h : p.IsHomLift k χ) (h' : p.IsHomLift k χ')
    (e : χ ≫ φ = χ' ≫ φ) : χ = χ' :=
  Functor.IsStronglyCartesian.ext p f φ k e

/-- If `φ ≫ ψ` and `ψ` are cartesian, then `φ` is cartesian. -/
theorem cart_of_comp {R T V : S} {a b c : X} {f : R ⟶ T} {g : T ⟶ V} {φ : a ⟶ b} {ψ : b ⟶ c}
    (h : p.IsHomLift f φ) (hψ : p.IsCartesian g ψ) (hc : p.IsCartesian (f ≫ g) (φ ≫ ψ)) :
    p.IsCartesian f φ :=
  have := Functor.IsStronglyCartesian.of_comp p (f := f) (g := g) (φ := φ) (ψ := ψ)
  inferInstance

theorem lift_cart {R' R T : S} {a' a b : X} {f : R ⟶ T} {φ : a ⟶ b}
    (hφ : p.IsCartesian f φ) (k : R' ⟶ R) (ψ : a' ⟶ b) (hψ : p.IsCartesian (k ≫ f) ψ) :
    p.IsCartesian k (lift hφ k ψ hψ.toIsHomLift) :=
  cart_of_comp (lift_over _ _ _ _) hφ (by rwa [lift_fac])

end Lift

/-! ## Cartesian sections -/

section Sections

variable (p : X ⥤ S) {E : S} {I : Type u₃} [Category.{v₃} I]

/-- A cartesian section of `p` over the diagram `P` of objects over `E`. -/
structure CartSection (P : I ⥤ Over E) where
  /-- The functor. -/
  F : I ⥤ X
  cart : ∀ {a b : I} (h : a ⟶ b), p.IsCartesian (P.map h).left (F.map h)

variable {p} {P : I ⥤ Over E}

theorem CartSection.over_left (D : CartSection p P) (a : I) :
    p.obj (D.F.obj a) = (P.obj a).left := by
  have := (D.cart (𝟙 a)).toIsHomLift
  exact IsHomLift.domain_eq p (P.map (𝟙 a)).left (D.F.map (𝟙 a))

/-- A gluing of a cartesian section: an object over `E` with compatible cartesian arrows. -/
structure CartSection.Glue (D : CartSection p P) where
  /-- The object over `E`. -/
  pt : X
  isOver : p.obj pt = E
  /-- The cartesian arrows. -/
  leg : ∀ a, D.F.obj a ⟶ pt
  cart : ∀ a, p.IsCartesian (P.obj a).hom (leg a)
  w : ∀ {a b : I} (h : a ⟶ b), D.F.map h ≫ leg b = leg a

variable (p P)

/-- The objects are glued along the diagram `P`. -/
def GluesObj : Prop := ∀ D : CartSection p P, Nonempty D.Glue

/-- The arrows are glued along the diagram `P`. -/
def GluesHom : Prop :=
  ∀ (D : CartSection p P) (c : D.Glue) ⦃E' : S⦄ (g : E ⟶ E') ⦃w : X⦄ (_ : p.obj w = E')
    (β : ∀ a, D.F.obj a ⟶ w), (∀ a, p.IsHomLift ((P.obj a).hom ≫ g) (β a)) →
    (∀ {a b : I} (h : a ⟶ b), D.F.map h ≫ β b = β a) →
    ∃! φ : c.pt ⟶ w, p.IsHomLift g φ ∧ ∀ a, c.leg a ≫ φ = β a

variable {p P}

/-- Two arrows from a glued object are equal if they are equal on the pieces. -/
theorem GluesHom.ext (hP : GluesHom p P) {D : CartSection p P} (c : D.Glue) {E' : S}
    {g : E ⟶ E'} {w : X} {φ ψ : c.pt ⟶ w} (hφ : p.IsHomLift g φ) (hψ : p.IsHomLift g ψ)
    (h : ∀ a, c.leg a ≫ φ = c.leg a ≫ ψ) : φ = ψ :=
  (hP D c g (IsHomLift.codomain_eq p g φ) (fun a => c.leg a ≫ ψ)
    (fun a => have := c.cart a; inferInstance) (fun k => by rw [← Category.assoc, c.w])).unique
    ⟨hφ, h⟩ ⟨hψ, fun _ => rfl⟩

/-- It is enough to glue the arrows over the identity. -/
theorem GluesHom.of_id [p.IsFibered]
    (h : ∀ (D : CartSection p P) (c : D.Glue) ⦃w : X⦄ (_ : p.obj w = E)
      (β : ∀ a, D.F.obj a ⟶ w), (∀ a, p.IsHomLift (P.obj a).hom (β a)) →
      (∀ {a b : I} (h : a ⟶ b), D.F.map h ≫ β b = β a) →
      ∃! φ : c.pt ⟶ w, p.IsHomLift (𝟙 E) φ ∧ ∀ a, c.leg a ≫ φ = β a) : GluesHom p P := by
  intro D c E' g w hw β hβ hβw
  let l := Functor.IsPreFibered.pullbackMap hw g
  have hl : p.IsCartesian g l := inferInstance
  have hβ' (a) : p.IsHomLift (P.obj a).hom (lift hl _ (β a) (hβ a)) := lift_over ..
  have eβ (a) : lift hl _ (β a) (hβ a) ≫ l = β a := lift_fac ..
  obtain ⟨φ, ⟨hφ, eφ⟩, hu⟩ := h D c (Functor.IsPreFibered.pullbackObj_proj hw g)
    (fun a => lift hl _ (β a) (hβ a)) hβ' (fun {a b} k => cart_ext hl (P.obj a).hom
      (by have h1 := D.cart k; have h2 := hβ' b; rw [← Over.w (P.map k)]; infer_instance)
      (hβ' a) (by rw [Category.assoc, eβ, eβ, hβw]))
  refine ⟨φ ≫ l, ⟨inferInstance, fun a => by rw [← Category.assoc, eφ, eβ]⟩, ?_⟩
  rintro ψ ⟨hψ, eψ⟩
  have hψ' : p.IsHomLift (𝟙 E ≫ g) ψ := by rwa [Category.id_comp]
  have h1 : p.IsHomLift (𝟙 E) (lift hl (𝟙 E) ψ hψ') := lift_over ..
  rw [← hu (lift hl (𝟙 E) ψ hψ') ⟨h1, fun a => cart_ext hl (P.obj a).hom
    (by have := c.cart a; infer_instance) (hβ' a)
    (by rw [Category.assoc, lift_fac, eψ, eβ])⟩, lift_fac]

/-- An arrow which is locally cartesian is cartesian. -/
theorem GluesHom.isCartesian [p.IsFibered] (hP : GluesHom p P) {D : CartSection p P} (c : D.Glue)
    {E' : S} {g : E ⟶ E'} {w : X} {φ : c.pt ⟶ w} (hφ : p.IsHomLift g φ)
    (h : ∀ a, p.IsCartesian ((P.obj a).hom ≫ g) (c.leg a ≫ φ)) : p.IsCartesian g φ := by
  have hw : p.obj w = E' := IsHomLift.codomain_eq p g φ
  let l := Functor.IsPreFibered.pullbackMap hw g
  have hl : p.IsCartesian g l := inferInstance
  have hφ' : p.IsHomLift (𝟙 E ≫ g) φ := by rwa [Category.id_comp]
  let χ := lift hl (𝟙 E) φ hφ'
  have hχ : p.IsHomLift (𝟙 E) χ := lift_over ..
  have e : χ ≫ l = φ := lift_fac ..
  let c' : D.Glue :=
    { pt := Functor.IsPreFibered.pullbackObj hw g
      isOver := Functor.IsPreFibered.pullbackObj_proj hw g
      leg := fun a => c.leg a ≫ χ
      cart := fun a => by
        have := c.cart a
        refine cart_of_comp inferInstance hl ?_
        rw [Category.assoc, e]
        exact h a
      w := fun k => by rw [← Category.assoc, c.w] }
  obtain ⟨ψ, ⟨hψ, eψ⟩, -⟩ := hP D c' (𝟙 E) c.isOver c.leg
    (fun a => by have := c.cart a; rw [Category.comp_id]; infer_instance) c.w
  have h1 : χ ≫ ψ = 𝟙 _ := hP.ext c (g := 𝟙 E) inferInstance (IsHomLift.id c.isOver)
    fun a => by rw [← Category.assoc, Category.comp_id]; exact eψ a
  have h2 : ψ ≫ χ = 𝟙 _ := hP.ext c' (g := 𝟙 E) (φ := ψ ≫ χ) inferInstance (IsHomLift.id c'.isOver)
    fun a => by rw [← Category.assoc, eψ a, Category.comp_id]
  let i : c.pt ≅ c'.pt := ⟨χ, ψ, h1, h2⟩
  have : p.IsHomLift (𝟙 E) i.hom := hχ
  have := Functor.IsCartesian.of_iso_comp p g l i
  exact e ▸ this

/-- The cartesian section given by the inverse images of an object. -/
@[implicit_reducible]
noncomputable def CartSection.ofObj [p.IsFibered] (P : I ⥤ Over E) {y : X} (hy : p.obj y = E) :
    CartSection p P where
  F :=
    { obj := fun a => Functor.IsPreFibered.pullbackObj hy (P.obj a).hom
      map := fun {a b} h => lift (Functor.IsPreFibered.pullbackMap.IsCartesian hy (P.obj b).hom)
        (P.map h).left (Functor.IsPreFibered.pullbackMap hy (P.obj a).hom)
        (by rw [Over.w]; infer_instance)
      map_id := fun a => cart_ext (Functor.IsPreFibered.pullbackMap.IsCartesian hy (P.obj a).hom)
        (P.map (𝟙 a)).left (lift_over ..)
        (by rw [P.map_id]; exact IsHomLift.id (Functor.IsPreFibered.pullbackObj_proj hy _))
        (by rw [lift_fac, Category.id_comp])
      map_comp := fun {a b c} h k =>
        cart_ext (Functor.IsPreFibered.pullbackMap.IsCartesian hy (P.obj c).hom)
          (P.map (h ≫ k)).left (lift_over ..)
          (by
            rw [P.map_comp, Over.comp_left]
            have h1 := lift_over (Functor.IsPreFibered.pullbackMap.IsCartesian hy (P.obj b).hom)
              (P.map h).left (Functor.IsPreFibered.pullbackMap hy (P.obj a).hom)
              (by rw [Over.w]; infer_instance)
            have h2 := lift_over (Functor.IsPreFibered.pullbackMap.IsCartesian hy (P.obj c).hom)
              (P.map k).left (Functor.IsPreFibered.pullbackMap hy (P.obj b).hom)
              (by rw [Over.w]; infer_instance)
            infer_instance)
          (by rw [lift_fac, Category.assoc, lift_fac, lift_fac]) }
  cart {a b} h := lift_cart (Functor.IsPreFibered.pullbackMap.IsCartesian hy (P.obj b).hom)
    (P.map h).left (Functor.IsPreFibered.pullbackMap hy (P.obj a).hom)
    (by rw [Over.w]; infer_instance)

/-- An object glues the section of its inverse images. -/
@[implicit_reducible]
noncomputable def CartSection.ofObjGlue [p.IsFibered] (P : I ⥤ Over E) {y : X}
    (hy : p.obj y = E) : (CartSection.ofObj P hy).Glue where
  pt := y
  isOver := hy
  leg a := Functor.IsPreFibered.pullbackMap hy (P.obj a).hom
  cart _ := inferInstance
  w {_ b} h := lift_fac (Functor.IsPreFibered.pullbackMap.IsCartesian hy (P.obj b).hom)
    (P.map h).left (Functor.IsPreFibered.pullbackMap hy _) (by rw [Over.w]; infer_instance)

/-- Composition of a cartesian section with a functor. -/
@[simps, implicit_reducible]
def CartSection.precomp {I' : Type u₄} [Category.{v₄} I'] (D : CartSection p P) (K : I' ⥤ I) :
    CartSection p (K ⋙ P) where
  F := K ⋙ D.F
  cart h := D.cart (K.map h)

/-- Composition of a gluing with a functor. -/
@[simps, implicit_reducible]
def CartSection.Glue.precomp {I' : Type u₄} [Category.{v₄} I'] {D : CartSection p P} (c : D.Glue)
    (K : I' ⥤ I) : (D.precomp K).Glue where
  pt := c.pt
  isOver := c.isOver
  leg a := c.leg (K.obj a)
  cart a := c.cart (K.obj a)
  w h := c.w (K.map h)

theorem slice_w {P : I ⥤ Over E} {f : Over E} {c d : CostructuredArrow P f} (h : c ⟶ d) :
    (P.map h.left).left ≫ d.hom.left = c.hom.left := by
  rw [← Over.comp_left, CostructuredArrow.w h]

/-- The objects of the diagram `P` over an object `f` over `E`. -/
@[implicit_reducible]
def slice (P : I ⥤ Over E) (f : Over E) : CostructuredArrow P f ⥤ Over f.left where
  obj c := Over.mk c.hom.left
  map h := Over.homMk (P.map h.left).left (slice_w h)
  map_id c := Over.OverMorphism.ext (congrArg CommaMorphism.left (P.map_id c.left) :)
  map_comp h k := Over.OverMorphism.ext (congrArg CommaMorphism.left (P.map_comp h.left k.left) :)

/-- The restriction of a cartesian section to the objects over `f`. -/
@[implicit_reducible]
def CartSection.slice (D : CartSection p P) (f : Over E) : CartSection p (slice P f) where
  F := CostructuredArrow.proj P f ⋙ D.F
  cart h := D.cart h.left

section SliceGlue

variable [p.IsFibered] {D : CartSection p P} (c : D.Glue) {f : Over E} {z : X} {l : z ⟶ c.pt}
  (hl : p.IsCartesian f.hom l)

omit [p.IsFibered] in
theorem CartSection.Glue.leg_cart {a : I} (m : P.obj a ⟶ f) :
    p.IsCartesian (m.left ≫ f.hom) (c.leg a) := by
  rw [Over.w]; exact c.cart a

/-- The factorisation of a leg through a cartesian arrow. -/
noncomputable def CartSection.Glue.sliceLeg {a : I} (m : P.obj a ⟶ f) : D.F.obj a ⟶ z :=
  lift hl m.left (c.leg a) (c.leg_cart m).toIsHomLift

theorem CartSection.Glue.sliceLeg_cart {a : I} (m : P.obj a ⟶ f) :
    p.IsCartesian m.left (c.sliceLeg hl m) :=
  lift_cart hl m.left (c.leg a) (c.leg_cart m)

@[reassoc]
theorem CartSection.Glue.sliceLeg_fac {a : I} (m : P.obj a ⟶ f) :
    c.sliceLeg hl m ≫ l = c.leg a :=
  lift_fac ..

theorem CartSection.Glue.map_sliceLeg {a b : I} (h : a ⟶ b) (m : P.obj a ⟶ f)
    (n : P.obj b ⟶ f) (e : P.map h ≫ n = m) : D.F.map h ≫ c.sliceLeg hl n = c.sliceLeg hl m :=
  cart_ext hl m.left
    (by
      have h1 := D.cart h
      have h2 := c.sliceLeg_cart hl n
      rw [← e, Over.comp_left]
      infer_instance)
    (c.sliceLeg_cart hl m).toIsHomLift
    (by rw [Category.assoc, c.sliceLeg_fac, c.sliceLeg_fac, c.w])

/-- An object over `f` with a cartesian arrow to a glued object glues the section over `f`. -/
@[implicit_reducible]
noncomputable def CartSection.Glue.slice : (D.slice f).Glue where
  pt := z
  isOver := IsHomLift.domain_eq p f.hom l
  leg a := c.sliceLeg hl a.hom
  cart a := c.sliceLeg_cart hl a.hom
  w h := c.map_sliceLeg hl h.left _ _ (CostructuredArrow.w h)

end SliceGlue

/-! ## Change of diagram -/

section Change

variable [p.IsFibered] {B : Type u₄} [Category.{v₄} B] {Q : B ⥤ Over E}

/-- Gluing of arrows: if the arrows are glued along `Q`, and along the part of `P` over each
object of `Q`, they are glued along `P`. -/
theorem GluesHom.trans (hQ : GluesHom p Q) (hs : ∀ b, GluesHom p (slice P (Q.obj b)))
    (j : I ⥤ B) (θ : P ⟶ j ⋙ Q) : GluesHom p P := by
  intro D c E' g w hw β hβ hβw
  let A := CartSection.ofObj Q c.isOver
  let a : A.Glue := CartSection.ofObjGlue Q c.isOver
  have H (b : B) := hs b (D.slice (Q.obj b)) (c.slice (a.cart b)) ((Q.obj b).hom ≫ g) hw
    (fun m => β m.left) (fun m => by
      have h1 := hβ m.left
      rw [← Over.w m.hom, Category.assoc] at h1
      exact h1) (fun h => hβw h.left)
  choose γ hγ hγu using H
  have key (b : B) (i : I) (m : P.obj i ⟶ Q.obj b) :
      c.sliceLeg (a.cart b) m ≫ γ b = β i := (hγ b).2 (CostructuredArrow.mk m)
  obtain ⟨φ, ⟨hφ, eφ⟩, -⟩ := hQ A a g hw γ (fun b => (hγ b).1) (fun {b b'} h => by
    have h1 := A.cart h
    have h2 := (hγ b').1
    refine hγu b _ ⟨?_, fun m => ?_⟩
    · rw [← Over.w (Q.map h), Category.assoc]
      infer_instance
    · have h3 : c.sliceLeg (a.cart b) m.hom ≫ A.F.map h =
          c.sliceLeg (a.cart b') (m.hom ≫ Q.map h) :=
        cart_ext (a.cart b') (m.hom ≫ Q.map h).left
          (by
            have := c.sliceLeg_cart (a.cart b) m.hom
            rw [Over.comp_left]; infer_instance)
          (c.sliceLeg_cart _ _).toIsHomLift
          (by rw [Category.assoc, a.w, c.sliceLeg_fac, c.sliceLeg_fac])
      change c.sliceLeg (a.cart b) m.hom ≫ A.F.map h ≫ γ b' = β m.left
      rw [← Category.assoc, h3, key])
  refine ⟨φ, ⟨hφ, fun i => ?_⟩, fun φ' h' => ?_⟩
  · rw [← c.sliceLeg_fac (a.cart (j.obj i)) (θ.app i), Category.assoc]
    exact (congrArg _ (eφ _)).trans (key _ _ _)
  · refine hQ.ext a (g := g) h'.1 hφ fun b => (hγu b _ ⟨?_, fun m => ?_⟩).trans (eφ b).symm
    · have h1 := a.cart b
      have h2 := h'.1
      infer_instance
    · change c.sliceLeg (a.cart b) m.hom ≫ a.leg b ≫ φ' = β m.left
      rw [← Category.assoc, c.sliceLeg_fac, h'.2]

/-- Gluing of objects: a cartesian section over `P` whose restrictions over the objects of `Q`
are glued is glued, if the objects are glued along `Q`. -/
theorem GluesObj.trans (hQ : GluesObj p Q) (hs : ∀ b, GluesHom p (slice P (Q.obj b)))
    (j : I ⥤ B) (θ : P ⟶ j ⋙ Q) (D : CartSection p P)
    (hD : ∀ b, Nonempty (D.slice (Q.obj b)).Glue) : Nonempty D.Glue := by
  let z (b : B) : (D.slice (Q.obj b)).Glue := (hD b).some
  let ζ (b : B) (i : I) (m : P.obj i ⟶ Q.obj b) : D.F.obj i ⟶ (z b).pt :=
    (z b).leg (CostructuredArrow.mk m)
  have hζ (b i m) : p.IsCartesian m.left (ζ b i m) := (z b).cart (CostructuredArrow.mk m)
  have ζw (b : B) {i i' : I} (h : i ⟶ i') (m : P.obj i ⟶ Q.obj b) (n : P.obj i' ⟶ Q.obj b)
      (e : P.map h ≫ n = m) : D.F.map h ≫ ζ b i' n = ζ b i m :=
    (z b).w (CostructuredArrow.homMk h e : CostructuredArrow.mk m ⟶ CostructuredArrow.mk n)
  have H {b b' : B} (h : b ⟶ b') := hs b _ (z b) (Q.map h).left (z b').isOver
    (fun m => ζ b' m.left (m.hom ≫ Q.map h))
    (fun m => (hζ b' m.left (m.hom ≫ Q.map h)).toIsHomLift)
    (fun k => ζw b' k.left _ _ (by rw [← Category.assoc, CostructuredArrow.w k]))
  choose f hf hfu using @H
  have key {b b' : B} (h : b ⟶ b') (i : I) (m : P.obj i ⟶ Q.obj b) :
      ζ b i m ≫ f h = ζ b' i (m ≫ Q.map h) := (hf h).2 (CostructuredArrow.mk m)
  have hfc {b b' : B} (h : b ⟶ b') : p.IsCartesian (Q.map h).left (f h) :=
    (hs b).isCartesian (z b) (hf h).1 fun m => by
      rw [(hf h).2 m]
      exact hζ b' m.left (m.hom ≫ Q.map h)
  let Z : CartSection p Q :=
    { F :=
        { obj := fun b => (z b).pt
          map := fun h => f h
          map_id := fun b => (hfu (𝟙 b) _ ⟨by
              rw [Q.map_id]; exact IsHomLift.id (z b).isOver, fun m => by
              rw [Category.comp_id, Q.map_id, Category.comp_id]
              rfl⟩).symm
          map_comp := fun {b b' b''} h k => (hfu (h ≫ k) _ ⟨by
              have h1 := (hf h).1
              have h2 := (hf k).1
              rw [Q.map_comp, Over.comp_left]
              infer_instance, fun m => by
              have h1 := key h m.left m.hom
              change ζ b m.left m.hom ≫ f h ≫ f k = _
              rw [← Category.assoc, h1, key, Q.map_comp, Category.assoc]⟩).symm }
      cart := fun h => hfc h }
  obtain ⟨y⟩ := hQ Z
  exact ⟨{
    pt := y.pt
    isOver := y.isOver
    leg := fun i => ζ (j.obj i) i (θ.app i) ≫ y.leg (j.obj i)
    cart := fun i => by
      have h1 := hζ (j.obj i) i (θ.app i)
      have h2 := y.cart (j.obj i)
      rw [← Over.w (θ.app i)]
      exact Functor.IsFibered.comp (θ.app i).left (Q.obj (j.obj i)).hom _ _
    w := fun {i i'} h => by
      rw [← Category.assoc, ζw (j.obj i') h _ (θ.app i') rfl, ← y.w (j.map h)]
      change _ = _ ≫ f (j.map h) ≫ _
      rw [← Category.assoc, key]
      exact congrArg (fun m => ζ (j.obj i') i m ≫ y.leg (j.obj i')) (θ.naturality h) }⟩

variable {J : Type u₄} [Category.{v₄} J] (K : J ⥤ I) [P.Full] [P.Faithful]

omit [p.IsFibered] in
theorem CartSection.map_preimage_w (D : CartSection p P) {a b i : I} (h : a ⟶ b)
    (m : P.obj a ⟶ P.obj i) (n : P.obj b ⟶ P.obj i) (e : P.map h ≫ n = m) :
    D.F.map h ≫ D.F.map (P.preimage n) = D.F.map (P.preimage m) := by
  rw [← D.F.map_comp]
  exact congrArg D.F.map (P.map_injective (by simp [e]))

/-- The object `D.F.obj i` glues the restriction of `D` to the objects over `P.obj i`. -/
@[implicit_reducible]
noncomputable def CartSection.selfGlue (D : CartSection p P) (i : I) :
    ((D.precomp K).slice (P.obj i)).Glue where
  pt := D.F.obj i
  isOver := by
    have := D.cart (𝟙 i)
    exact IsHomLift.codomain_eq p (P.map (𝟙 i)).left (D.F.map (𝟙 i))
  leg m := D.F.map (P.preimage m.hom)
  cart m := by
    have := D.cart (P.preimage m.hom)
    rwa [P.map_preimage] at this
  w {_ _} h := D.map_preimage_w (K.map h.left) _ _ (CostructuredArrow.w h)

/-- Gluing of arrows along a diagram, from the gluing along a finer diagram. -/
theorem GluesHom.refine (hK : GluesHom p (K ⋙ P))
    (hs : ∀ i, GluesHom p (slice (K ⋙ P) (P.obj i))) : GluesHom p P := by
  intro D c E' g w hw β hβ hβw
  obtain ⟨φ, ⟨hφ, eφ⟩, hu⟩ := hK (D.precomp K) (c.precomp K) g hw (fun d => β (K.obj d))
    (fun d => hβ _) (fun h => hβw (K.map h))
  refine ⟨φ, ⟨hφ, fun i => ?_⟩, fun φ' h' => hu φ' ⟨h'.1, fun d => h'.2 _⟩⟩
  have h1 := c.cart i
  refine (hs i).ext (D.selfGlue K i) (g := (P.obj i).hom ≫ g) (φ := c.leg i ≫ φ) inferInstance
    (hβ i) fun m => ?_
  change D.F.map (P.preimage m.hom) ≫ c.leg i ≫ φ = D.F.map (P.preimage m.hom) ≫ β i
  rw [← Category.assoc, c.w, hβw]
  exact eφ m.left

/-- Gluing of objects along a diagram, from the gluing along a finer diagram. -/
theorem GluesObj.refine (hK : GluesObj p (K ⋙ P))
    (hs : ∀ i, GluesHom p (slice (K ⋙ P) (P.obj i))) : GluesObj p P := by
  intro D
  obtain ⟨y⟩ := hK (D.precomp K)
  have H (i : I) := hs i _ (D.selfGlue K i) (P.obj i).hom y.isOver (fun m => y.leg m.left)
    (fun m => (y.leg_cart m.hom).toIsHomLift) (fun h => y.w h.left)
  choose f hf hfu using H
  have key (i : I) (d : J) (m : P.obj (K.obj d) ⟶ P.obj i) :
      D.F.map (P.preimage m) ≫ f i = y.leg d := (hf i).2 (CostructuredArrow.mk m)
  exact ⟨{
    pt := y.pt
    isOver := y.isOver
    leg := f
    cart := fun i => (hs i).isCartesian (D.selfGlue K i) (hf i).1 fun m => by
      rw [(hf i).2 m]
      exact y.leg_cart m.hom
    w := fun {i i'} h => hfu i _ ⟨by
        have h1 := D.cart h
        have h2 := (hf i').1
        rw [← Over.w (P.map h)]
        infer_instance, fun m => by
        change D.F.map (P.preimage m.hom) ≫ D.F.map h ≫ f i' = y.leg m.left
        rw [← Category.assoc, ← key i' m.left (m.hom ≫ P.map h), ← D.F.map_comp]
        exact congrArg (fun k => D.F.map k ≫ f i') (P.map_injective (by simp))⟩ }⟩

end Change

end Sections

/-! ## Stacks -/

section Stack

variable (p : X ⥤ S) (K : GrothendieckTopology S) {E : S} {I : Type u₃} [Category.{v₃} I]

/-- The diagram of the objects of a sieve. -/
abbrev sieveDiagram (R : Sieve E) :
    ObjectProperty.FullSubcategory (fun f : Over E => R f.hom) ⥤ Over E :=
  ObjectProperty.ι _

/-- A stack over a site: a fibred category in which the arrows and the objects are glued along
the covering sieves. -/
structure IsDescentStack : Prop where
  isFibered : p.IsFibered
  gluesHom : ∀ ⦃E : S⦄ (R : Sieve E), R ∈ K E → GluesHom p (sieveDiagram R)
  gluesObj : ∀ ⦃E : S⦄ (R : Sieve E), R ∈ K E → GluesObj p (sieveDiagram R)

/-- The arrows to `f` which factor through an object of the diagram `P`. -/
def sieveOf (P : I ⥤ Over E) (f : Over E) : Sieve f.left where
  arrows W t := ∃ (c : I) (m : P.obj c ⟶ f) (k : W ⟶ (P.obj c).left), k ≫ m.left = t
  downward_closed := by
    rintro W W' _ ⟨c, m, k, rfl⟩ g
    exact ⟨c, m, g ≫ k, Category.assoc _ _ _⟩

/-- The diagram `P` covers every object over `E`. -/
def Covers (P : I ⥤ Over E) : Prop := ∀ f : Over E, sieveOf P f ∈ K f.left

variable {p K} {P : I ⥤ Over E}

theorem Covers.slice (h : Covers K P) (f : Over E) : Covers K (slice P f) := fun g =>
  K.superset_covering (by
    rintro W t ⟨c, m, k, rfl⟩
    exact ⟨CostructuredArrow.mk (m ≫ Over.homMk g.hom rfl),
      Over.homMk m.left (by simp [StacksDenseSubsite.slice]), k, rfl⟩) (h (Over.mk (g.hom ≫ f.hom)))

instance [P.Faithful] (f : Over E) : (slice P f).Faithful where
  map_injective {c d _ _} e := CostructuredArrow.hom_ext _ _
    (P.map_injective (Over.OverMorphism.ext
      (congrArg (fun t : (slice P f).obj c ⟶ (slice P f).obj d => t.left) e :)))

instance [P.Full] (f : Over E) : (slice P f).Full where
  map_surjective {c d} t := by
    have ht : t.left ≫ d.hom.left = c.hom.left := Over.w t
    let m : P.obj c.left ⟶ P.obj d.left := Over.homMk t.left (by
      rw [← Over.w d.hom, ← Category.assoc, ht, Over.w])
    refine ⟨CostructuredArrow.homMk (P.preimage m) ?_, ?_⟩
    · ext
      simpa [m] using ht
    · ext
      simp [StacksDenseSubsite.slice, m]

/-- Two arrows of a stack are equal if they are equal over a covering sieve. -/
theorem IsDescentStack.hom_ext (hp : IsDescentStack p K) {E' : S} {g : E ⟶ E'} {z w : X}
    {u v : z ⟶ w} (hu : p.IsHomLift g u) (hv : p.IsHomLift g v) {T : Sieve E} (hT : T ∈ K E)
    (h : ∀ ⦃W : S⦄ (t : W ⟶ E), T t → ∀ ⦃z' : X⦄ (l : z' ⟶ z), p.IsCartesian t l →
      l ≫ u = l ≫ v) : u = v := by
  have := hp.isFibered
  exact (hp.gluesHom T hT).ext (CartSection.ofObjGlue (sieveDiagram T) (IsHomLift.domain_eq p g u))
    hu hv fun a => h a.obj.hom a.property _
      ((CartSection.ofObjGlue (sieveDiagram T) (IsHomLift.domain_eq p g u)).cart a)

variable [P.Full] [P.Faithful]

omit [P.Faithful] in
/-- In a stack the arrows are glued along the full covering diagrams. -/
theorem IsDescentStack.gluesHom_of_covers (hp : IsDescentStack p K) (hP : Covers K P) :
    GluesHom p P := by
  intro D c E' g w hw β hβ hβw
  have := hp.isFibered
  have indep {W : S} {f : W ⟶ E} {z' : X} {l : z' ⟶ c.pt} (hl : p.IsHomLift f l) {a a' : I}
      {k : W ⟶ (P.obj a).left} {k' : W ⟶ (P.obj a').left} (hk : k ≫ (P.obj a).hom = f)
      (hk' : k' ≫ (P.obj a').hom = f) {r : z' ⟶ D.F.obj a} {r' : z' ⟶ D.F.obj a'}
      (hr : p.IsHomLift k r) (hr' : p.IsHomLift k' r') (e : r ≫ c.leg a = l)
      (e' : r' ≫ c.leg a' = l) : r ≫ β a = r' ≫ β a' := by
    have h1 := hβ a
    have h2 := hβ a'
    refine hp.hom_ext (g := f ≫ g) (by rw [← hk, Category.assoc]; infer_instance)
      (by rw [← hk', Category.assoc]; infer_instance) (hP (Over.mk f)) ?_
    rintro V _ ⟨d, m, q, rfl⟩ z'' l' hl'
    have hm : m.left ≫ f = (P.obj d).hom := Over.w m
    have h3 : p.IsHomLift (q ≫ (P.obj d).hom) (l' ≫ l) := by
      rw [← hm, ← Category.assoc]; infer_instance
    let δ := lift (c.cart d) q (l' ≫ l) h3
    have hδ : p.IsHomLift q δ := lift_over ..
    have eδ : δ ≫ c.leg d = l' ≫ l := lift_fac ..
    have main {b : I} {s : W ⟶ (P.obj b).left} (hs : s ≫ (P.obj b).hom = f) {ρ : z' ⟶ D.F.obj b}
        (hρ : p.IsHomLift s ρ) (eρ : ρ ≫ c.leg b = l) : l' ≫ ρ ≫ β b = δ ≫ β d := by
      let h := P.preimage (m ≫ (Over.homMk s hs : Over.mk f ⟶ P.obj b))
      have hh : (P.map h).left = m.left ≫ s := by simp [h]
      have h4 := D.cart h
      have h5 : δ ≫ D.F.map h = l' ≫ ρ := cart_ext (c.cart b) ((q ≫ m.left) ≫ s)
        (by rw [Category.assoc, ← hh]; infer_instance) inferInstance
        (by rw [Category.assoc, c.w, eδ, Category.assoc, eρ])
      rw [← Category.assoc, ← h5, Category.assoc, hβw]
    rw [main hk hr e, main hk' hr' e']
  let R := sieveOf P (Over.mk (𝟙 E))
  have hR : R ∈ K E := hP (Over.mk (𝟙 E))
  let A := CartSection.ofObj (p := p) (sieveDiagram R) c.isOver
  let a : A.Glue := CartSection.ofObjGlue (sieveDiagram R) c.isOver
  have H (f : ObjectProperty.FullSubcategory (fun f : Over E => R f.hom)) :
      ∃ (i : I) (k : f.obj.left ⟶ (P.obj i).left), k ≫ (P.obj i).hom = f.obj.hom := by
    obtain ⟨i, m, k, hk⟩ := f.property
    exact ⟨i, k, by rw [← hk, ← Over.w m]; simp⟩
  choose i k hk using H
  have hρ (f) : p.IsHomLift (k f ≫ (P.obj (i f)).hom) (a.leg f) := by
    rw [hk]; exact (a.cart f).toIsHomLift
  let ρ (f) : A.F.obj f ⟶ D.F.obj (i f) := lift (c.cart (i f)) (k f) (a.leg f) (hρ f)
  have hρ' (f) : p.IsHomLift (k f) (ρ f) := lift_over ..
  have eρ (f) : ρ f ≫ c.leg (i f) = a.leg f := lift_fac ..
  obtain ⟨φ, ⟨hφ, eφ⟩, hu⟩ := hp.gluesHom R hR A a g hw (fun f => ρ f ≫ β (i f))
    (fun f => by
      have h1 := hβ (i f)
      have h2 := hρ' f
      change p.IsHomLift (f.obj.hom ≫ g) _
      rw [← hk, Category.assoc]; infer_instance)
    (fun {f f'} h => by
      have h1 : p.IsHomLift h.hom.left (A.F.map h) := (A.cart h).toIsHomLift
      have h2 := hρ' f'
      have h3 := a.cart f
      rw [← Category.assoc]
      refine indep (f := f.obj.hom) (l := a.leg f) h3.toIsHomLift
        (k := h.hom.left ≫ k f') ?_ (hk f) ?_ (hρ' f) ?_ (eρ f)
      · rw [Category.assoc, hk, Over.w]
      · exact IsHomLift.comp p h.hom.left (k f') (A.F.map h) (ρ f')
      · rw [Category.assoc, eρ, a.w])
  refine ⟨φ, ⟨hφ, fun j => ?_⟩, fun φ' h' => hu φ' ⟨h'.1, fun f => ?_⟩⟩
  · let f : ObjectProperty.FullSubcategory (fun f : Over E => R f.hom) :=
      ⟨P.obj j, ⟨j, Over.homMk (P.obj j).hom, 𝟙 _, by simp⟩⟩
    have h1 := c.cart j
    have h2 : p.IsHomLift (𝟙 (P.obj j).left ≫ (P.obj j).hom) (c.leg j) := by
      rw [Category.id_comp]; infer_instance
    let μ := lift (a.cart f) (𝟙 _) (c.leg j) h2
    have hμ : p.IsHomLift (𝟙 (P.obj j).left) μ := lift_over ..
    have eμ : μ ≫ a.leg f = c.leg j := lift_fac ..
    have h3 := hρ' f
    rw [← eμ, Category.assoc, eφ f, ← Category.assoc]
    refine (indep (f := (P.obj j).hom) (l := c.leg j) h1.toIsHomLift
      (k := 𝟙 _ ≫ k f) ?_ (Category.id_comp _) (IsHomLift.comp p _ _ μ (ρ f)) (r' := 𝟙 _)
      ?_ ?_ (Category.id_comp _)).trans (Category.id_comp _)
    · rw [Category.id_comp]; exact hk f
    · exact IsHomLift.id (IsHomLift.domain_eq p (P.obj j).hom (c.leg j))
    · rw [Category.assoc, eρ, eμ]
  · rw [← h'.2, ← Category.assoc, eρ]

/-- In a stack the objects are glued along the full covering diagrams. -/
theorem IsDescentStack.gluesObj_of_covers (hp : IsDescentStack p K) (hP : Covers K P) :
    GluesObj p P := by
  intro D
  have := hp.isFibered
  let R := sieveOf P (Over.mk (𝟙 E))
  have hR (i : I) : R (P.obj i).hom := ⟨i, Over.homMk (P.obj i).hom, 𝟙 _, by simp⟩
  refine GluesObj.trans (hp.gluesObj R (hP _))
    (fun f => hp.gluesHom_of_covers (hP.slice _)) (ObjectProperty.lift _ P hR)
    (𝟙 P) D fun f => ?_
  obtain ⟨i, m, k, hk⟩ := f.property
  have hk' : k ≫ (P.obj i).hom = f.obj.hom := by rw [← hk, ← Over.w m]; simp
  let n : f.obj ⟶ P.obj i := Over.homMk k hk'
  have h0 : p.obj (D.F.obj i) = (P.obj i).left := (D.selfGlue (𝟭 I) i).isOver
  let l := Functor.IsPreFibered.pullbackMap h0 k
  have hl : p.IsCartesian k l := inferInstance
  let r := D.selfGlue (𝟭 I) i
  let q (m : CostructuredArrow P f.obj) : (𝟭 I ⋙ P).obj m.left ⟶ P.obj i := m.hom ≫ n
  let t (m : CostructuredArrow P f.obj) :
      (slice (𝟭 I ⋙ P) (P.obj i)).obj (CostructuredArrow.mk (q m)) ⟶ Over.mk k :=
    Over.homMk m.hom.left
  exact ⟨{
    pt := _
    isOver := IsHomLift.domain_eq p k l
    leg := fun m => r.sliceLeg (f := Over.mk k) hl (t m)
    cart := fun m => r.sliceLeg_cart (f := Over.mk k) hl (t m)
    w := fun {m m'} h => r.map_sliceLeg (f := Over.mk k) hl
      (CostructuredArrow.homMk h.left (by
        change P.map h.left ≫ m'.hom ≫ n = m.hom ≫ n
        rw [← Category.assoc, CostructuredArrow.w h]) :
          CostructuredArrow.mk (q m) ⟶ CostructuredArrow.mk (q m')) (t m) (t m')
      (Over.OverMorphism.ext (slice_w h)) }⟩

end Stack

end LeanPool.StacksDenseSubsite
