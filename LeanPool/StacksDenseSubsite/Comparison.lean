/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Morphisms
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Comparison with the stacks of Mathlib

Mathlib defines the stacks over a site as the pseudofunctors with values in the 2-category of
categories which have effective descent (`CategoryTheory.Pseudofunctor.IsStack`). We show that a
pseudofunctor is a stack in this sense if and only if its Grothendieck construction, which is a
fibred category, is a stack in the sense of `IsDescentStack`. Therefore the restriction to a dense
subsite is an equivalence on the categories of the cartesian functors with values in the
Grothendieck construction of a stack of Mathlib.

A descent datum for the arrows of a sieve gives a cartesian section over the sieve (`sectionOf`).
Conversely, a cartesian section is isomorphic to a section whose objects are objects of the fibres,
and such a section gives a descent datum (`datumOf`).

## Main results

* `isStack_iff_isDescentStack`: the comparison of the two definitions;
* `restrHom_isEquivalence_of_isStack`: the restriction to a dense subsite, for a stack of Mathlib.

## References

* The Stacks project, tags 02ZC and 026F
-/

@[expose] public section

universe v v' v₁ v₂ u u' u₁ u₂

open CategoryTheory Opposite Bicategory

open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.CoGrothendieck

namespace LeanPool.StacksDenseSubsite

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- Two cartesian sections with the same gluing are isomorphic. -/
theorem CartSection.exists_compare {S X I : Type*} [Category* S] [Category* X] [Category* I]
    {p : X ⥤ S} [p.IsFibered] {E : S} {P : I ⥤ Over E} {D D' : CartSection p P} (c : D.Glue)
    (leg : ∀ a, D'.F.obj a ⟶ c.pt) (cart : ∀ a, p.IsCartesian (P.obj a).hom (leg a))
    (w : ∀ ⦃a b : I⦄ (l : a ⟶ b), D'.F.map l ≫ leg b = leg a) :
    ∃ (e : ∀ a, D'.F.obj a ⟶ D.F.obj a) (e' : ∀ a, D.F.obj a ⟶ D'.F.obj a),
      (∀ a, p.IsHomLift (𝟙 (P.obj a).left) (e a)) ∧ (∀ a, e' a ≫ e a = 𝟙 _) ∧
      (∀ a, e a ≫ c.leg a = leg a) ∧ ∀ ⦃a b : I⦄ (l : a ⟶ b),
        D'.F.map l ≫ e b = e a ≫ D.F.map l := by
  have hl (a) : p.IsHomLift (𝟙 (P.obj a).left ≫ (P.obj a).hom) (leg a) := by
    rw [Category.id_comp]; exact (cart a).toIsHomLift
  have hl' (a) : p.IsHomLift (𝟙 (P.obj a).left ≫ (P.obj a).hom) (c.leg a) := by
    rw [Category.id_comp]; exact (c.cart a).toIsHomLift
  let e (a) := lift (c.cart a) (𝟙 _) (leg a) (hl a)
  let e' (a) := lift (cart a) (𝟙 _) (c.leg a) (hl' a)
  have he (a) : p.IsHomLift (𝟙 (P.obj a).left) (e a) := lift_over ..
  have he' (a) : p.IsHomLift (𝟙 (P.obj a).left) (e' a) := lift_over ..
  have ee (a) : e a ≫ c.leg a = leg a := lift_fac ..
  have ee' (a) : e' a ≫ leg a = c.leg a := lift_fac ..
  refine ⟨e, e', he, fun a => ?_, ee, fun a b l => ?_⟩
  · refine cart_ext (c.cart a) (𝟙 _) ?_ (IsHomLift.id (D.over_left a)) ?_
    · have := IsHomLift.comp p (𝟙 (P.obj a).left) (𝟙 (P.obj a).left) (e' a) (e a)
      rwa [Category.comp_id] at this
    · rw [Category.assoc, ee, ee', Category.id_comp]
  · have h2 := (D'.cart l).toIsHomLift
    have h3 := (D.cart l).toIsHomLift
    refine cart_ext (c.cart b) (P.map l).left ?_ ?_ ?_
    · have := IsHomLift.comp p (P.map l).left (𝟙 (P.obj b).left) (D'.F.map l) (e b)
      rwa [Category.comp_id] at this
    · have := IsHomLift.comp p (𝟙 (P.obj a).left) (P.map l).left (e a) (D.F.map l)
      rwa [Category.id_comp] at this
    · rw [Category.assoc, ee, Category.assoc, c.w, ee, w]

/-! ## Arrows of the Grothendieck construction -/

/-- The inverse image of an object by an arrow. -/
abbrev pull {X Y : C} (f : Y ⟶ X) (M : F.obj (.mk (op X))) : F.obj (.mk (op Y)) :=
  (F.map f.op.toLoc).toFunctor.obj M

/-- An object over `X`, as an object of the Grothendieck construction. -/
abbrev tot {X : C} (M : F.obj (.mk (op X))) : ∫ᶜ F := ⟨X, M⟩

/-- The arrow over `f` given by an arrow to the inverse image. -/
abbrev mkHom {X Y : C} (f : Y ⟶ X) {A : F.obj (.mk (op Y))} {B : F.obj (.mk (op X))}
    (t : A ⟶ pull f B) : tot A ⟶ tot B := ⟨f, t⟩

/-- `mkHom f t` is over `f`. -/
theorem mkHom_over {X Y : C} (f : Y ⟶ X) {A : F.obj (.mk (op Y))} {B : F.obj (.mk (op X))}
    (t : A ⟶ pull f B) : (forget F).IsHomLift f (mkHom f t) :=
  IsHomLift.map (forget F) (mkHom f t)

/-- Every arrow over `f` is given by an arrow to the inverse image. -/
theorem exists_mkHom {X Y : C} {f : Y ⟶ X} {A : F.obj (.mk (op Y))} {B : F.obj (.mk (op X))}
    {φ : tot A ⟶ tot B} (h : (forget F).IsHomLift f φ) : ∃ t : A ⟶ pull f B, mkHom f t = φ := by
  have : φ.base = f :=
    (IsHomLift.fac' (forget F) f φ).trans ((Category.id_comp _).trans (Category.comp_id _))
  subst this
  exact ⟨φ.fiber, rfl⟩

theorem mkHom_injective {X Y : C} {f : Y ⟶ X} {A : F.obj (.mk (op Y))} {B : F.obj (.mk (op X))}
    {t t' : A ⟶ pull f B} (h : mkHom f t = mkHom f t') : t = t' := by
  simpa using CoGrothendieck.Hom.congr h

/-- The arrow over an identity given by an arrow of a fibre. -/
abbrev vert {X : C} {A B : F.obj (.mk (op X))} (t : A ⟶ B) : tot A ⟶ tot B := (ι F X).map t

theorem vert_over {X : C} {A B : F.obj (.mk (op X))} (t : A ⟶ B) :
    (forget F).IsHomLift (𝟙 X) (vert t) :=
  mkHom_over (𝟙 X) _

theorem cartesianLift_cart {X Y : C} (f : Y ⟶ X) (M : F.obj (.mk (op X))) :
    (forget F).IsCartesian f (cartesianLift M f) :=
  (isStronglyCartesian_homCartesianLift M f).isCartesian_of_isStronglyCartesian

theorem vert_mkHom {X Y : C} (f : Y ⟶ X) {A A' : F.obj (.mk (op Y))} {B : F.obj (.mk (op X))}
    (t : A ⟶ A') (s : A' ⟶ pull f B) : vert t ≫ mkHom f s = mkHom f (t ≫ s) :=
  (congrArg (mkHom (𝟙 Y ≫ f)) (Category.assoc _ _ _)).trans
    (congrArg (fun k : tot A' ⟶ tot B => (mkHom k.base (t ≫ k.fiber) : tot A ⟶ tot B))
      (Category.id_comp (mkHom f s)))

theorem vert_cartesianLift {X Y : C} (f : Y ⟶ X) {A : F.obj (.mk (op Y))}
    {B : F.obj (.mk (op X))} (t : A ⟶ pull f B) : vert t ≫ cartesianLift B f = mkHom f t :=
  (vert_mkHom f t (𝟙 _)).trans (congrArg (mkHom f) (Category.comp_id t))

theorem cartesianLift_mkHom {X Y Z : C} (g : Z ⟶ Y) (f : Y ⟶ X) {A : F.obj (.mk (op Y))}
    {B : F.obj (.mk (op X))} (t : A ⟶ pull f B) : cartesianLift A g ≫ mkHom f t =
      mkHom (g ≫ f) ((F.map g.op.toLoc).toFunctor.map t ≫
        (F.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app B) :=
  congrArg (mkHom (g ≫ f)) (Category.id_comp _)

theorem cartesianLift_vert {X Y : C} (f : Y ⟶ X) {A B : F.obj (.mk (op X))} (t : A ⟶ B) :
    cartesianLift A f ≫ vert t = mkHom f ((F.map f.op.toLoc).toFunctor.map t) := by
  refine Eq.trans (congrArg (mkHom (f ≫ 𝟙 X)) ?_)
    (Category.comp_id (mkHom f ((F.map f.op.toLoc).toFunctor.map t)))
  refine (Category.id_comp _).trans ?_
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)

theorem mkHom_cartesianLift {X Y Z : C} (g : Z ⟶ Y) (f : Y ⟶ X) {A : F.obj (.mk (op Z))}
    {B : F.obj (.mk (op X))} (t : A ⟶ pull g (pull f B)) : mkHom g t ≫ cartesianLift B f =
      mkHom (g ≫ f) (t ≫ (F.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app B) :=
  congrArg (fun k => mkHom (g ≫ f) (t ≫ k))
    ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))

/-- The arrow over `g` between two inverse images of an object. -/
abbrev transition {X Y Z : C} (g : Z ⟶ Y) (f : Y ⟶ X) (gf : Z ⟶ X) (h : g ≫ f = gf)
    (M : F.obj (.mk (op X))) : tot (pull gf M) ⟶ tot (pull f M) :=
  mkHom g ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by subst h; rfl)).hom.toNatTrans.app M)

/-- The inverse image of an arrow between inverse images, in the Grothendieck construction. -/
theorem trans_mkHom {X₁ X₂ Y Z : C} {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} (φ : pull f₁ M₁ ⟶ pull f₂ M₂) (g : Z ⟶ Y) (gf₁ : Z ⟶ X₁)
    (gf₂ : Z ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    transition g f₁ gf₁ h₁ M₁ ≫ mkHom f₂ φ =
      mkHom gf₂ (LocallyDiscreteOpToCat.pullHom φ g gf₁ gf₂ h₁ h₂) := by
  subst h₁ h₂
  exact congrArg (fun k => mkHom (g ≫ f₂) (_ ≫ _ ≫ k.inv.toNatTrans.app M₂))
    (F.mapComp'_eq_mapComp f₂.op.toLoc g.op.toLoc).symm

theorem trans_cartesianLift {X Y Z : C} (g : Z ⟶ Y) (f : Y ⟶ X) (gf : Z ⟶ X) (h : g ≫ f = gf)
    (M : F.obj (.mk (op X))) :
    transition g f gf h M ≫ cartesianLift M f = cartesianLift M gf := by
  subst h
  refine (mkHom_cartesianLift g f _).trans (congrArg (mkHom (g ≫ f)) ?_)
  exact (congrArg (fun k => k.hom.toNatTrans.app M ≫ _)
    (F.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc)).trans
      ((Cat.Hom.toNatIso (F.mapComp f.op.toLoc g.op.toLoc)).hom_inv_id_app M)

theorem vert_mkHom_over {X Y : C} (f : Y ⟶ X) {A A' : F.obj (.mk (op Y))}
    {B : F.obj (.mk (op X))} (t : A ⟶ A') (s : A' ⟶ pull f B) :
    (forget F).IsHomLift f (vert t ≫ mkHom f s) := by
  rw [vert_mkHom]
  exact mkHom_over f _

theorem mkHom_vert_over {X Y : C} (f : Y ⟶ X) {A : F.obj (.mk (op Y))}
    {B B' : F.obj (.mk (op X))} (t : A ⟶ pull f B) (s : B ⟶ B') :
    (forget F).IsHomLift f (mkHom f t ≫ vert s) := by
  have h1 := mkHom_over f t
  have h2 := vert_over s
  have h3 := IsHomLift.comp (forget F) f (𝟙 X) (mkHom f t) (vert s)
  rwa [Category.comp_id] at h3

/-- The inverse image of a transition arrow is the transition arrow. -/
theorem pullHom_transition {X₁ X₂ Y Z : C} {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
    {A : F.obj (.mk (op Y))} {A' : F.obj (.mk (op Z))} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (s₁ : A ≅ pull f₁ M₁) (s₂ : A ⟶ pull f₂ M₂) (g : Z ⟶ Y) (gf₁ : Z ⟶ X₁) (gf₂ : Z ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (s₁' : A' ≅ pull gf₁ M₁) (s₂' : A' ⟶ pull gf₂ M₂)
    (m : A' ⟶ pull g A) (hm₁ : mkHom g m ≫ mkHom f₁ s₁.hom = mkHom gf₁ s₁'.hom)
    (hm₂ : mkHom g m ≫ mkHom f₂ s₂ = mkHom gf₂ s₂') :
    LocallyDiscreteOpToCat.pullHom (s₁.inv ≫ s₂) g gf₁ gf₂ h₁ h₂ = s₁'.inv ≫ s₂' := by
  have h3 : vert s₁'.hom ≫ transition g f₁ gf₁ h₁ M₁ = mkHom g m ≫ vert s₁.hom := by
    refine cart_ext (cartesianLift_cart f₁ M₁) g (vert_mkHom_over _ _ _) (mkHom_vert_over _ _ _) ?_
    rw [Category.assoc, trans_cartesianLift, Category.assoc, vert_cartesianLift,
      vert_cartesianLift, hm₁]
  have h4 : IsIso (vert s₁'.hom) := Functor.map_isIso (ι F Z) _
  refine mkHom_injective ((cancel_epi (vert s₁'.hom)).1 ?_)
  rw [← trans_mkHom, ← Category.assoc, h3, Category.assoc, vert_mkHom, vert_mkHom,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, hm₂]

/-- Every arrow over an identity is given by an arrow of the fibre. -/
theorem exists_vert {X : C} {A B : F.obj (.mk (op X))} {φ : tot A ⟶ tot B}
    (h : (forget F).IsHomLift (𝟙 X) φ) : ∃ t : A ⟶ B, vert t = φ := by
  obtain ⟨t, rfl⟩ := exists_mkHom h
  refine ⟨t ≫ (F.mapId _).hom.toNatTrans.app B, congrArg (mkHom (𝟙 X)) ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·)
    ((Cat.Hom.toNatIso (F.mapId ⟨op X⟩)).hom_inv_id_app B)).trans (Category.comp_id t))

theorem vert_injective {X : C} {A B : F.obj (.mk (op X))} {t t' : A ⟶ B}
    (h : vert t = vert t') : t = t' :=
  (cancel_mono ((Cat.Hom.toNatIso (F.mapId ⟨op X⟩)).inv.app B)).1 (mkHom_injective h)

/-- The arrow given by an isomorphism to the inverse image is cartesian. -/
theorem mkHom_cart {X Y : C} (f : Y ⟶ X) {A : F.obj (.mk (op Y))} {B : F.obj (.mk (op X))}
    (t : A ⟶ pull f B) [IsIso t] : (forget F).IsCartesian f (mkHom f t) := by
  have h1 := vert_over t
  have h0 : IsIso (vert t) := Functor.map_isIso (ι F Y) t
  have h2 : (forget F).IsCartesian (𝟙 Y) (vert t) :=
    (Functor.IsStronglyCartesian.of_isIso (forget F) (𝟙 Y)
      (vert t)).isCartesian_of_isStronglyCartesian
  have h3 := cartesianLift_cart f B
  have h4 := Functor.IsFibered.comp (p := forget F) (𝟙 Y) f (vert t) (cartesianLift B f)
  rwa [Category.id_comp, vert_cartesianLift] at h4

/-- A cartesian arrow is given by an isomorphism to the inverse image. -/
theorem isIso_of_cart {X Y : C} (f : Y ⟶ X) {A : F.obj (.mk (op Y))} {B : F.obj (.mk (op X))}
    {t : A ⟶ pull f B} (h : (forget F).IsCartesian f (mkHom f t)) : IsIso t := by
  have h0 : (forget F).IsHomLift (𝟙 Y ≫ f) (cartesianLift B f) := by
    rw [Category.id_comp]; exact mkHom_over f _
  obtain ⟨s, hs⟩ := exists_vert (lift_over h (𝟙 Y) (cartesianLift B f) h0)
  have e : vert s ≫ mkHom f t = cartesianLift B f :=
    (congrArg (· ≫ mkHom f t) hs).trans (lift_fac h (𝟙 Y) (cartesianLift B f) h0)
  have h1 : s ≫ t = 𝟙 _ := mkHom_injective ((vert_mkHom f s t).symm.trans e)
  refine ⟨s, vert_injective (cart_ext h (𝟙 Y) (vert_over _) (vert_over _) ?_), h1⟩
  rw [vert_mkHom, vert_mkHom, Category.assoc, h1, Category.comp_id, Category.id_comp]

/-! ## Descent data -/

section DescentData

variable {E : C} {ι : Type*} {X : ι → C} {f : ∀ a, X a ⟶ E} (D : F.DescentData f)

theorem ofObj_hom (N : F.obj (.mk (op E))) {Y : C} (q : Y ⟶ E) {a b : ι} (g : Y ⟶ X a)
    (k : Y ⟶ X b) (hg : g ≫ f a = q) (hk : k ≫ f b = q) :
    mkHom k ((DescentData.ofObj (f := f) N).hom q g k hg hk) ≫ cartesianLift N (f b) =
      cartesianLift (pull (f a) N) g ≫ cartesianLift N (f a) := by
  let i := F.mapComp' (f a).op.toLoc g.op.toLoc q.op.toLoc (by subst hg; rfl)
  have h1 : vert (i.inv.toNatTrans.app N) ≫ transition g (f a) q hg N =
      cartesianLift (pull (f a) N) g :=
    (vert_mkHom g _ _).trans (congrArg (mkHom g) ((Cat.Hom.toNatIso i).inv_hom_id_app N))
  rw [← h1, Category.assoc, trans_cartesianLift, ← trans_cartesianLift k (f b) q hk,
    ← Category.assoc, vert_mkHom]
  rfl

/-- The compatibility of a family of arrows with the descent data, in terms of the arrows of the
Grothendieck construction. -/
theorem comm_iff {N : F.obj (.mk (op E))} (t : ∀ a, D.obj a ⟶ pull (f a) N) {Y : C} (q : Y ⟶ E)
    {a b : ι} (g : Y ⟶ X a) (k : Y ⟶ X b) (hg : g ≫ f a = q) (hk : k ≫ f b = q) :
    (F.map g.op.toLoc).toFunctor.map (t a) ≫ (DescentData.ofObj (f := f) N).hom q g k hg hk =
        D.hom q g k hg hk ≫ (F.map k.op.toLoc).toFunctor.map (t b) ↔
      cartesianLift (D.obj a) g ≫ mkHom (f a) (t a) =
        mkHom k (D.hom q g k hg hk) ≫ mkHom (f b) (t b) := by
  have h1 : mkHom k ((F.map g.op.toLoc).toFunctor.map (t a) ≫
      (DescentData.ofObj (f := f) N).hom q g k hg hk) ≫ cartesianLift N (f b) =
      cartesianLift (D.obj a) g ≫ mkHom (f a) (t a) := by
    have key (s : pull g (pull (f a) N) ⟶ pull k (pull (f b) N)) (hs : mkHom k s ≫
        cartesianLift N (f b) = cartesianLift (pull (f a) N) g ≫ cartesianLift N (f a)) :
        mkHom k ((F.map g.op.toLoc).toFunctor.map (t a) ≫ s) ≫ cartesianLift N (f b) =
          cartesianLift (D.obj a) g ≫ mkHom (f a) (t a) := by
      rw [← vert_mkHom, Category.assoc, hs, ← Category.assoc, vert_cartesianLift,
        ← cartesianLift_vert, Category.assoc, vert_cartesianLift]
    exact key _ (ofObj_hom N q g k hg hk)
  have h2 : mkHom k (D.hom q g k hg hk ≫ (F.map k.op.toLoc).toFunctor.map (t b)) ≫
      cartesianLift N (f b) = mkHom k (D.hom q g k hg hk) ≫ mkHom (f b) (t b) := by
    rw [← vert_mkHom, ← cartesianLift_vert, Category.assoc, Category.assoc, vert_cartesianLift,
      ← Category.assoc, vert_cartesianLift]
  rw [← h1, ← h2]
  exact ⟨fun h => congrArg (fun x => mkHom k x ≫ cartesianLift N (f b)) h, fun h =>
    mkHom_injective (cart_ext (cartesianLift_cart (f b) N) k (mkHom_over k _) (mkHom_over k _) h)⟩

theorem trans_hom {Y Z : C} (l : Z ⟶ Y) (q : Y ⟶ E) (q' : Z ⟶ E) (hq : l ≫ q = q') {a b : ι}
    (g : Y ⟶ X a) (k : Y ⟶ X b) (hg : g ≫ f a = q) (hk : k ≫ f b = q) (g' : Z ⟶ X a) (k' : Z ⟶ X b)
    (hg' : l ≫ g = g') (hk' : l ≫ k = k') :
    transition l g g' hg' (D.obj a) ≫ mkHom k (D.hom q g k hg hk) =
      mkHom k' (D.hom q' g' k' (by rw [← hg', Category.assoc, hg, hq])
        (by rw [← hk', Category.assoc, hk, hq])) :=
  (trans_mkHom _ l g' k' hg' hk').trans
    (congrArg (mkHom k') (D.pullHom_hom l q q' hq g k hg hk g' k' hg' hk'))

theorem vert_hom {Y : C} (q : Y ⟶ E) {a b c : ι} (g : Y ⟶ X a) (k : Y ⟶ X b) (l : Y ⟶ X c)
    (hg : g ≫ f a = q) (hk : k ≫ f b = q) (hl : l ≫ f c = q) :
    vert (D.hom q g k hg hk) ≫ mkHom l (D.hom q k l hk hl) = mkHom l (D.hom q g l hg hl) :=
  (vert_mkHom l _ _).trans (congrArg (mkHom l) (D.hom_comp q g k l hg hk hl))

end DescentData

/-! ## The cartesian section of a descent datum -/

section Sieve

variable {E : C} {R : Sieve E}

/-- The family of the arrows of a sieve. -/
abbrev family (R : Sieve E) (a : R.arrows.category) : a.obj.left ⟶ E := a.obj.hom

section Section

variable (D : F.DescentData (family R))

/-- The arrow of the cartesian section over an arrow of the sieve. -/
abbrev sectionMap {a b : R.arrows.category} (h : a ⟶ b) : tot (D.obj a) ⟶ tot (D.obj b) :=
  vert ((F.mapId _).inv.toNatTrans.app (D.obj a)) ≫
    mkHom h.hom.left (D.hom a.obj.hom (𝟙 _) h.hom.left (Category.id_comp _) (Over.w h.hom))

theorem vert_mapId {X : C} (A : F.obj (.mk (op X))) :
    vert ((F.mapId _).inv.toNatTrans.app A) ≫ cartesianLift A (𝟙 X) = 𝟙 (tot A) :=
  vert_cartesianLift (𝟙 X) _

theorem sectionMap_id (a : R.arrows.category) : sectionMap D (𝟙 a) = 𝟙 _ :=
  (congrArg (fun k => _ ≫ mkHom (𝟙 a.obj.left) k) (D.hom_self _ _ (Category.id_comp _))).trans
    (vert_mapId (D.obj a))

theorem mkHom_mapId {Y Z : C} (l : Y ⟶ Z) {A : F.obj (.mk (op Y))} {B : F.obj (.mk (op Z))}
    (s : A ⟶ pull l B) : mkHom l s ≫ vert ((F.mapId _).inv.toNatTrans.app B) =
      vert s ≫ transition l (𝟙 Z) l (Category.comp_id l) B := by
  have h0 := vert_over ((F.mapId _).inv.toNatTrans.app B)
  have h1 := mkHom_over l s
  have h2 := IsHomLift.comp (forget F) l (𝟙 Z) (mkHom l s)
    (vert ((F.mapId _).inv.toNatTrans.app B))
  have h3 := vert_over s
  have h4 := mkHom_over l
    ((F.mapComp' (𝟙 Z).op.toLoc l.op.toLoc l.op.toLoc (by simp)).hom.toNatTrans.app B)
  have h5 := IsHomLift.comp (forget F) (𝟙 Y) l (vert s)
    (transition l (𝟙 Z) l (Category.comp_id l) B)
  refine cart_ext (cartesianLift_cart (𝟙 Z) B) l (by rwa [Category.comp_id] at h2)
    (by rwa [Category.id_comp] at h5) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (mkHom l s ≫ ·) (vert_mapId B)).trans ?_
  refine (Category.comp_id _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (vert_cartesianLift l s).symm.trans
    (congrArg (vert s ≫ ·) (trans_cartesianLift l (𝟙 Z) l (Category.comp_id l) B).symm)

theorem sectionMap_comp {a b c : R.arrows.category} (h : a ⟶ b) (k : b ⟶ c) :
    sectionMap D (h ≫ k) = sectionMap D h ≫ sectionMap D k := by
  have hq : (h.hom.left ≫ k.hom.left) ≫ c.obj.hom = a.obj.hom := by
    rw [Category.assoc, Over.w k.hom, Over.w h.hom]
  have h1 := vert_hom D a.obj.hom (𝟙 _) h.hom.left (h.hom.left ≫ k.hom.left)
    (Category.id_comp _) (Over.w h.hom) hq
  have h2 := trans_hom D h.hom.left b.obj.hom a.obj.hom (Over.w h.hom) (𝟙 _) k.hom.left
    (Category.id_comp _) (Over.w k.hom) h.hom.left (h.hom.left ≫ k.hom.left)
    (Category.comp_id _) rfl
  have h3 := mkHom_mapId h.hom.left (D.hom a.obj.hom (𝟙 _) h.hom.left (Category.id_comp _)
    (Over.w h.hom))
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine h1.symm.trans ((congrArg (_ ≫ ·) h2.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3.symm).trans (Category.assoc _ _ _))

theorem isIso_hom {Y : C} (q : Y ⟶ E) {a b : R.arrows.category} (g : Y ⟶ a.obj.left)
    (k : Y ⟶ b.obj.left) (hg : g ≫ a.obj.hom = q) (hk : k ≫ b.obj.hom = q) :
    IsIso (D.hom q g k hg hk) := inferInstance

/-- The cartesian section over the sieve `R` given by a descent datum. -/
@[implicit_reducible]
def sectionOf : CartSection (forget F) (sieveDiagram R) where
  F :=
    { obj := fun a => tot (D.obj a)
      map := sectionMap D
      map_id := sectionMap_id D
      map_comp := sectionMap_comp D }
  cart {a b} h := by
    have h1 : sectionMap D h = mkHom h.hom.left ((F.mapId _).inv.toNatTrans.app (D.obj a) ≫
        D.hom a.obj.hom (𝟙 _) h.hom.left (Category.id_comp _) (Over.w h.hom)) := vert_mkHom _ _ _
    have h2 : IsIso ((F.mapId _).inv.toNatTrans.app (D.obj a)) :=
      inferInstanceAs (IsIso ((Cat.Hom.toNatIso (F.mapId _)).inv.app (D.obj a)))
    have h3 := isIso_hom D a.obj.hom (𝟙 _) h.hom.left (Category.id_comp _) (Over.w h.hom)
    have h4 := @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3
    exact (congrArg ((forget F).IsCartesian h.hom.left) h1).mpr (@mkHom_cart _ _ _ _ _ _ _ _ _ h4)

variable {N : F.obj (.mk (op E))} (t : ∀ a, D.obj a ⟶ pull (family R a) N)

/-- A family of arrows from a descent datum is compatible with the section if and only if it is
compatible with the descent datum. -/
theorem section_comm_iff : (∀ ⦃a b : R.arrows.category⦄ (h : a ⟶ b),
      sectionMap D h ≫ mkHom b.obj.hom (t b) = mkHom a.obj.hom (t a)) ↔
    ∀ ⦃Y : C⦄ (q : Y ⟶ E) ⦃a b : R.arrows.category⦄ (g : Y ⟶ a.obj.left) (k : Y ⟶ b.obj.left)
      (hg : g ≫ a.obj.hom = q) (hk : k ≫ b.obj.hom = q),
      cartesianLift (D.obj a) g ≫ mkHom a.obj.hom (t a) =
        mkHom k (D.hom q g k hg hk) ≫ mkHom b.obj.hom (t b) := by
  constructor
  · intro h Y q a b g k hg hk
    let c : R.arrows.category := ⟨Over.mk q, by
      change R q; rw [← hg]; exact R.downward_closed a.property g⟩
    let g' : c ⟶ a := ObjectProperty.homMk (Over.homMk g hg)
    let k' : c ⟶ b := ObjectProperty.homMk (Over.homMk k hk)
    have h1 := (h g').trans (h k').symm
    have h2 : IsIso (vert ((F.mapId _).inv.toNatTrans.app (D.obj c))) :=
      inferInstanceAs (IsIso ((ι F Y).map ((Cat.Hom.toNatIso (F.mapId _)).inv.app (D.obj c))))
    have h3 := (cancel_epi _).1 (((Category.assoc _ _ _).symm.trans h1).trans
      (Category.assoc _ _ _))
    have h4 := isIso_hom D q (a := c) (𝟙 Y) g (Category.id_comp _) hg
    have h5 : IsIso (vert (D.hom q (i₁ := c) (𝟙 Y) g (Category.id_comp _) hg)) :=
      Functor.map_isIso (ι F Y) _
    refine (cancel_epi (vert (D.hom q (i₁ := c) (𝟙 Y) g (Category.id_comp _) hg))).1 ?_
    rw [← Category.assoc, ← Category.assoc, vert_cartesianLift, vert_hom]
    exact h3
  · intro h a b l
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (h a.obj.hom (𝟙 _) l.hom.left (Category.id_comp _)
      (Over.w l.hom)).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (vert_mapId (D.obj a))).trans (Category.id_comp _))

/-- The gluing of the section given by an object with the same descent datum. -/
@[implicit_reducible]
def glueOf (ht : ∀ a, IsIso (t a)) (h : ∀ ⦃a b : R.arrows.category⦄ (h : a ⟶ b),
    sectionMap D h ≫ mkHom b.obj.hom (t b) = mkHom a.obj.hom (t a)) : (sectionOf D).Glue where
  pt := tot N
  isOver := rfl
  leg a := mkHom a.obj.hom (t a)
  cart a := have := ht a; mkHom_cart _ _
  w k := h k

end Section

/-! ## The comparison -/

section Compare

/-- An object over `E` is a gluing of the cartesian section given by its descent datum. -/
@[implicit_reducible]
def glueObj (R : Sieve E) (M : F.obj (.mk (op E))) :
    (sectionOf (DescentData.ofObj (F := F) (f := family R) M)).Glue :=
  let D := DescentData.ofObj (F := F) (f := family R) M
  let t (a : R.arrows.category) : D.obj a ⟶ pull (family R a) M := 𝟙 _
  glueOf D t (fun a => inferInstanceAs (IsIso (𝟙 (D.obj a))))
    ((section_comm_iff D t).2 fun _ q _ _ g k hg hk => (comm_iff D t q g k hg hk).1
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))))

/-- If the arrows are glued along a sieve, the functor to the descent data is faithful. -/
theorem faithful_of_gluesHom (h : GluesHom (forget F) (sieveDiagram R)) :
    (F.toDescentData (family R)).Faithful where
  map_injective {M N} φ ψ e := by
    have h1 : vert φ = vert ψ := by
      refine h.ext (glueObj R M) (g := 𝟙 E) (vert_over φ) (vert_over ψ) fun a => ?_
      refine (cartesianLift_vert _ φ).trans (Eq.trans ?_ (cartesianLift_vert _ ψ).symm)
      exact congrArg (mkHom _) (congrArg (fun x => DescentData.Hom.hom x a) e)
    exact vert_injective h1

/-- If the arrows are glued along a sieve, the functor to the descent data is full. -/
theorem full_of_gluesHom (h : GluesHom (forget F) (sieveDiagram R)) :
    (F.toDescentData (family R)).Full where
  map_surjective {M N} x := by
    obtain ⟨φ, ⟨hφ, eφ⟩, -⟩ := h _ (glueObj R M) (𝟙 E) (w := tot N) rfl
      (fun a => mkHom a.obj.hom (x.hom a))
      (fun a => by rw [Category.comp_id]; exact mkHom_over _ _)
      (fun {a b} k => (section_comm_iff _ x.hom).2
        (fun Y q a b g k hg hk => (comm_iff _ x.hom q g k hg hk).1 (x.comm q g k hg hk)) k)
    obtain ⟨φ, rfl⟩ := exists_vert (A := M) (B := N) hφ
    refine ⟨φ, DescentData.hom_ext fun a => mkHom_injective (f := a.obj.hom) ?_⟩
    exact (cartesianLift_vert _ _).symm.trans (eφ a)

/-- If the objects are glued along a sieve, the descent data are effective. -/
theorem essSurj_of_gluesObj (h : GluesObj (forget F) (sieveDiagram R)) :
    (F.toDescentData (family R)).EssSurj where
  mem_essImage D := by
    obtain ⟨⟨⟨E', N⟩, hE, leg, cart, w⟩⟩ := h (sectionOf D)
    change E' = E at hE
    subst hE
    choose t ht using fun a => exists_mkHom (cart a).toIsHomLift
    have hi (a) : IsIso (t a) := isIso_of_cart a.obj.hom
      ((congrArg ((forget F).IsCartesian a.obj.hom) (ht a)).mpr (cart a))
    have h1 := (section_comm_iff D t).1 fun a b l =>
      (congrArg (sectionMap D l ≫ ·) (ht b)).trans ((w l).trans (ht a).symm)
    exact ⟨N, ⟨(DescentData.isoMk (D₂ := DescentData.ofObj N) (fun a => @asIso _ _ _ _ (t a) (hi a))
      fun Y q a b g k hg hk => (comm_iff D t q g k hg hk).2 (h1 q g k hg hk)).symm⟩⟩

/-! ## From descent data to gluings -/

/-- An object over `X` is isomorphic to an object of the fibre at `X`. -/
theorem exists_tot (x : ∫ᶜ F) {X : C} (hx : (forget F).obj x = X) :
    ∃ (y : F.obj (.mk (op X))) (e : tot y ≅ x), (forget F).IsHomLift (𝟙 X) e.hom ∧
      (forget F).IsHomLift (𝟙 X) e.inv := by
  subst hx
  exact ⟨x.fiber, Iso.refl _, IsHomLift.id rfl, IsHomLift.id rfl⟩

/-- If the functor to the descent data is fully faithful, the arrows are glued along the sieve. -/
theorem gluesHom_of_fullyFaithful (hf : (F.toDescentData (family R)).Faithful)
    (hF : (F.toDescentData (family R)).Full) : GluesHom (forget F) (sieveDiagram R) := by
  refine .of_id fun D c w hw β hβ hβw => ?_
  obtain ⟨⟨E', M⟩, hE, leg, cart, wc⟩ := c
  change E' = E at hE
  subst hE
  obtain ⟨E'', N⟩ := w
  change E'' = E' at hw
  subst hw
  obtain ⟨e, e', he, h1, ee, hc⟩ := CartSection.exists_compare
    (⟨⟨E'', M⟩, rfl, leg, cart, wc⟩ : D.Glue) (glueObj R M).leg (glueObj R M).cart
    fun a b l => (glueObj R M).w l
  have hb (a) : (forget F).IsHomLift a.obj.hom (e a ≫ β a) := by
    have h2 : (forget F).IsHomLift a.obj.hom (β a) := hβ a
    have h3 : (forget F).IsHomLift (𝟙 a.obj.left) (e a) := he a
    have h4 := IsHomLift.comp (forget F) (𝟙 a.obj.left) a.obj.hom (e a) (β a)
    rwa [Category.id_comp] at h4
  choose t ht using fun a => exists_mkHom (A := pull (family R a) M) (B := N) (hb a)
  have h2 := (section_comm_iff (DescentData.ofObj M) t).1 fun a b l => by
    refine (congrArg (_ ≫ ·) (ht b)).trans (Eq.trans ?_ (ht a).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β b) (hc l)).trans ?_)
    rw [Category.assoc, hβw]
  let x : (F.toDescentData (family R)).obj M ⟶ (F.toDescentData (family R)).obj N :=
    { hom := t
      comm := fun Y q a b g k hg hk =>
        (comm_iff (DescentData.ofObj M) t q g k hg hk).2 (h2 q g k hg hk) }
  obtain ⟨φ, hφ⟩ := hF.map_surjective x
  have key (ψ : M ⟶ N) : (∀ a, leg a ≫ vert ψ = β a) ↔ (F.toDescentData (family R)).map ψ = x := by
    have h3 (a) : e a ≫ leg a ≫ vert ψ =
        mkHom a.obj.hom (((F.toDescentData (family R)).map ψ).hom a) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ vert ψ) (ee a)).trans (cartesianLift_vert _ ψ))
    constructor
    · intro h
      refine DescentData.hom_ext fun a => mkHom_injective (f := a.obj.hom) ?_
      exact (h3 a).symm.trans ((congrArg (e a ≫ ·) (h a)).trans (ht a).symm)
    · intro h a
      have h4 : e a ≫ leg a ≫ vert ψ = e a ≫ β a :=
        (h3 a).trans ((congrArg (fun y => mkHom a.obj.hom (DescentData.Hom.hom y a)) h).trans
          (ht a))
      have h5 : (e' a ≫ e a) ≫ leg a ≫ vert ψ = (e' a ≫ e a) ≫ β a :=
        (Category.assoc _ _ _).trans
          ((congrArg (e' a ≫ ·) h4).trans (Category.assoc _ _ _).symm)
      rwa [h1, Category.id_comp, Category.id_comp] at h5
  refine ⟨vert φ, ⟨vert_over φ, (key φ).2 hφ⟩, ?_⟩
  rintro ψ ⟨hψ, eψ⟩
  obtain ⟨ψ, rfl⟩ := exists_vert (A := M) (B := N) hψ
  exact congrArg vert (hf.map_injective (((key ψ).1 eψ).trans hφ.symm))

section Datum

/-- The arrow of a sieve given by a factorisation. -/
abbrev homOfFactor {Y : C} (q : Y ⟶ E) (hq : R q) {a : R.arrows.category} (g : Y ⟶ a.obj.left)
    (hg : g ≫ a.obj.hom = q) : (⟨Over.mk q, hq⟩ : R.arrows.category) ⟶ a :=
  ObjectProperty.homMk (Over.homMk g hg)

theorem mem_of_factor {Y : C} (q : Y ⟶ E) {a : R.arrows.category} (g : Y ⟶ a.obj.left)
    (hg : g ≫ a.obj.hom = q) : R q :=
  hg ▸ R.downward_closed a.property g

variable {y : ∀ a : R.arrows.category, F.obj (.mk (op a.obj.left))}
  (u : ∀ ⦃c a : R.arrows.category⦄ (l : c ⟶ a), y c ≅ pull l.hom.left (y a))
  (hu : ∀ ⦃a b c : R.arrows.category⦄ (k : a ⟶ b) (l : b ⟶ c),
    mkHom k.hom.left (u k).hom ≫ mkHom l.hom.left (u l).hom =
      mkHom (k ≫ l).hom.left (u (k ≫ l)).hom)

/-- The descent datum of a cartesian section whose objects are objects of the fibres. -/
@[implicit_reducible]
def datumOf : F.DescentData (family R) where
  obj := y
  hom Y q a b g k hg hk :=
    (u (homOfFactor q (mem_of_factor q g hg) g hg)).inv ≫
      (u (homOfFactor q (mem_of_factor q g hg) k hk)).hom
  pullHom_hom Y' Y l q q' hq a b g k hg hk g' k' hg' hk' := by
    have hR : R q := mem_of_factor q g hg
    have hR' : R q' := hq ▸ R.downward_closed hR l
    have hgq : g' ≫ a.obj.hom = q' := by rw [← hg', Category.assoc, hg, hq]
    have hkq : k' ≫ b.obj.hom = q' := by rw [← hk', Category.assoc, hk, hq]
    subst hg' hk'
    let m := homOfFactor q' hR' (a := ⟨Over.mk q, hR⟩) l hq
    exact pullHom_transition _ _ l _ _ rfl rfl (u (homOfFactor q' hR' (l ≫ g) hgq))
      (u (homOfFactor q' hR' (l ≫ k) hkq)).hom (u m).hom (hu m (homOfFactor q hR g hg))
      (hu m (homOfFactor q hR k hk))
  hom_self Y q a g hg := Iso.inv_hom_id _
  hom_comp Y q a b c g k l hg hk hl :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))

/-- Arrows compatible with the descent datum are compatible with the cartesian section. -/
theorem mkHom_datum {N : F.obj (.mk (op E))} (s : ∀ a, y a ⟶ pull (family R a) N)
    (hs : ∀ ⦃a b : R.arrows.category⦄ (l : a ⟶ b), cartesianLift (y a) (𝟙 _) ≫
      mkHom a.obj.hom (s a) = mkHom l.hom.left ((datumOf u hu).hom a.obj.hom (𝟙 _) l.hom.left
        (Category.id_comp _) (Over.w l.hom)) ≫ mkHom b.obj.hom (s b))
    (h1 : ∀ a, mkHom (𝟙 _) (u (𝟙 a)).hom = 𝟙 (tot (y a))) ⦃a b : R.arrows.category⦄ (l : a ⟶ b) :
    mkHom l.hom.left (u l).hom ≫ mkHom b.obj.hom (s b) = mkHom a.obj.hom (s a) := by
  have h2 : vert (u (𝟙 a)).hom ≫ mkHom l.hom.left ((datumOf u hu).hom a.obj.hom (𝟙 _) l.hom.left
      (Category.id_comp _) (Over.w l.hom)) = mkHom l.hom.left (u l).hom :=
    (vert_mkHom _ _ _).trans (congrArg (mkHom l.hom.left) (Iso.hom_inv_id_assoc _ _))
  have h3 : vert (u (𝟙 a)).hom ≫ cartesianLift (y a) (𝟙 _) = 𝟙 _ :=
    (vert_cartesianLift _ _).trans (h1 a)
  refine (congrArg (· ≫ _) h2.symm).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (hs l).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h3).trans (Category.id_comp _)

/-- If the descent data are effective, the objects are glued along the sieve. -/
theorem gluesObj_of_essSurj (h : (F.toDescentData (family R)).EssSurj) :
    GluesObj (forget F) (sieveDiagram R) := by
  intro D
  choose y e he he' using fun a : R.arrows.category =>
    exists_tot (D.F.obj a) (D.over_left a : _ = a.obj.left)
  have h1 ⦃c a : R.arrows.category⦄ (l : c ⟶ a) :
      (forget F).IsCartesian l.hom.left ((e c).hom ≫ D.F.map l ≫ (e a).inv) := by
    have h2 : (forget F).IsCartesian l.hom.left (D.F.map l) := D.cart l
    have h3 : (forget F).IsHomLift (𝟙 a.obj.left) (e a).symm.hom := he' a
    have h4 : (forget F).IsHomLift (𝟙 c.obj.left) (e c).hom := he c
    have h5 : (forget F).IsCartesian l.hom.left (D.F.map l ≫ (e a).inv) :=
      Functor.IsCartesian.of_comp_iso (forget F) l.hom.left (D.F.map l) (e a).symm
    exact Functor.IsCartesian.of_iso_comp (forget F) l.hom.left _ (e c)
  choose u₀ hu₀ using fun (c a : R.arrows.category) (l : c ⟶ a) => exists_mkHom (h1 l).toIsHomLift
  have h2 ⦃c a : R.arrows.category⦄ (l : c ⟶ a) : IsIso (u₀ c a l) :=
    isIso_of_cart l.hom.left ((congrArg ((forget F).IsCartesian l.hom.left) (hu₀ c a l)).mpr (h1 l))
  let u ⦃c a : R.arrows.category⦄ (l : c ⟶ a) : y c ≅ pull l.hom.left (y a) :=
    @asIso _ _ _ _ (u₀ c a l) (h2 l)
  have hu ⦃a b c : R.arrows.category⦄ (k : a ⟶ b) (l : b ⟶ c) :
      mkHom k.hom.left (u k).hom ≫ mkHom l.hom.left (u l).hom =
        mkHom (k ≫ l).hom.left (u (k ≫ l)).hom := by
    refine (congrArg₂ (· ≫ ·) (hu₀ _ _ k) (hu₀ _ _ l)).trans (Eq.trans ?_ (hu₀ _ _ (k ≫ l)).symm)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  obtain ⟨N, ⟨i⟩⟩ := h.mem_essImage (datumOf u hu)
  let s (a) : y a ⟶ pull (family R a) N := i.inv.hom a
  have hs (a) : IsIso (s a) := ⟨i.hom.hom a,
    congrArg (fun x => DescentData.Hom.hom x a) i.inv_hom_id,
    congrArg (fun x => DescentData.Hom.hom x a) i.hom_inv_id⟩
  have h3 := mkHom_datum u hu s (fun a b l => (comm_iff (datumOf u hu) s _ _ _ _ _).1
    (i.inv.comm a.obj.hom (𝟙 _) l.hom.left (Category.id_comp _) (Over.w l.hom)))
    fun a => (hu₀ a a (𝟙 a)).trans (by simp)
  exact ⟨{
    pt := tot N
    isOver := rfl
    leg := fun a => (e a).inv ≫ mkHom a.obj.hom (s a)
    cart := fun a => by
      have h4 := mkHom_cart a.obj.hom (s a)
      have h5 : (forget F).IsHomLift (𝟙 a.obj.left) (e a).symm.hom := he' a
      exact Functor.IsCartesian.of_iso_comp (forget F) a.obj.hom _ (e a).symm
    w := fun {a b} l => by
      refine (Iso.eq_inv_comp _).2 (Eq.trans ?_ (h3 l))
      refine Eq.trans ?_ (congrArg (· ≫ mkHom b.obj.hom (s b)) (hu₀ a b l).symm)
      simp only [Category.assoc] }⟩

end Datum

end Compare

end Sieve

/-- **Comparison.** A pseudofunctor is a stack in the sense of Mathlib if and only if its
Grothendieck construction is a stack in the sense of this project. -/
theorem isStack_iff_isDescentStack {J : GrothendieckTopology C} :
    F.IsStack J ↔ IsDescentStack (forget F) J := by
  constructor
  · intro h
    have h1 {E : C} (R : Sieve E) (hR : R ∈ J E) : (F.toDescentData (family R)).IsEquivalence :=
      (F.isStackFor_iff _).1 (F.isStackFor' R hR)
    exact ⟨inferInstance,
      fun E R hR => gluesHom_of_fullyFaithful (h1 R hR).faithful (h1 R hR).full,
      fun E R hR => gluesObj_of_essSurj (h1 R hR).essSurj⟩
  · intro h
    refine .of_isStackFor fun E R hR => (F.isStackFor_iff _).2 ?_
    exact { faithful := faithful_of_gluesHom (h.gluesHom R hR)
            full := full_of_gluesHom (h.gluesHom R hR)
            essSurj := essSurj_of_gluesObj (h.gluesObj R hR) }

instance (G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    (BasedCategory.ofFunctor (forget G)).p.IsFibered :=
  inferInstanceAs (forget G).IsFibered

/-- The restriction to a dense subsite is an equivalence on the categories of the cartesian
functors with values in the Grothendieck construction of a stack of Mathlib. -/
theorem restrHom_isEquivalence_of_isStack {S : Type u₁} [Category.{v₁} S] (i : C ⥤ S) [i.Full]
    [i.Faithful] (K : GrothendieckTopology S) [i.IsCoverDense K]
    (X : BasedCategory.{v₂, u₂} S) [X.p.IsFibered] (G : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{v', u'})
    [hG : G.IsStack K] :
    (restrHom i : CartHom X (BasedCategory.ofFunctor (forget G)) ⥤ _).IsEquivalence :=
  have h : IsDescentStack (BasedCategory.ofFunctor (forget G)).p K :=
    isStack_iff_isDescentStack.1 hG
  restrHom_isEquivalence h

end LeanPool.StacksDenseSubsite
