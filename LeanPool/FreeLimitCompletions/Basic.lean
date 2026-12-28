/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape

/-!
# Categories with a class of limits and colimits

A class `D = (D', D'')` of small shapes is fixed: `D'` is a family of small categories, the shapes
of the limits, and `D''` a family of small categories, the shapes of the colimits. The families may
be indexed by a large type, so that all the small categories are allowed on both sides. We write
`Cat_D` for the 2-category of the categories which have the limits of type `D'` and the colimits of
type `D''`, of the functors which preserve them (the `D`-functors) and of all the natural
transformations.

## Main definitions

* `ShapeClass`: a class `D`; `ShapeClass.IsSmall`, and the classes `empty`, `finiteLimits`,
  `limits`, `colimits`, `finiteLimitsColimits` and `limitsColimits`;
* `HasDLimits`, `IsDFunctor`, `DFunctor`: the objects of `Cat_D`, its functors, and the category of
  the `D`-functors between two categories;
* `DGenerates`: a family of objects generates a category under the limits and the colimits of `D`;
* `IsFreeCompletion`: the free `D`-completion of a category.

## References

* G. M. Kelly, *Basic concepts of enriched category theory*, London Math. Soc. Lecture Note Series
  64, Cambridge University Press (1982), Chapters 5 and 6
-/

@[expose] public section

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

/-! ## Classes of limits and colimits -/

/-- A class `D = (D', D'')` of shapes: a family of small categories `D'` (the limits) and a
family `D''` (the colimits), indexed by types in `Type t`. Large classes, such as all small
categories, have their index in `Type (w + 1)`. -/
structure ShapeClass.{w, t} where
  /-- The index of the limit shapes `D'`. -/
  LimIndex : Type t
  /-- The limit shapes. -/
  limShape : LimIndex → Type w
  /-- The category structure of each limit shape. -/
  limCat (i : LimIndex) : SmallCategory (limShape i)
  /-- The index of the colimit shapes `D''`. -/
  ColimIndex : Type t
  /-- The colimit shapes. -/
  colimShape : ColimIndex → Type w
  /-- The category structure of each colimit shape. -/
  colimCat (i : ColimIndex) : SmallCategory (colimShape i)

attribute [instance] ShapeClass.limCat ShapeClass.colimCat

universe w t ℓ v u v' u' v₀ u₀

namespace ShapeClass

/-- `D` is small: both families are indexed by `w`-small types. -/
def IsSmall (D : ShapeClass.{w, t}) : Prop :=
  Small.{w} D.LimIndex ∧ Small.{w} D.ColimIndex

/-- The empty class: `Cat_D` is `Cat`. -/
def empty : ShapeClass.{w, t} where
  LimIndex := PEmpty
  limShape i := i.elim
  limCat i := i.elim
  ColimIndex := PEmpty
  colimShape i := i.elim
  colimCat i := i.elim

/-- Finite limits: `D'` the finite categories in `Type w`, `D'' = ∅`. -/
def finiteLimits : ShapeClass.{w, w + 1} where
  LimIndex := Σ (J : Type w) (_ : SmallCategory J), FinCategory J
  limShape i := i.1
  limCat i := i.2.1
  ColimIndex := PEmpty
  colimShape i := i.elim
  colimCat i := i.elim

/-- All small limits: `D'` all the categories in `Type w`, `D'' = ∅`. -/
def limits : ShapeClass.{w, w + 1} where
  LimIndex := Σ J : Type w, SmallCategory J
  limShape i := i.1
  limCat i := i.2
  ColimIndex := PEmpty
  colimShape i := i.elim
  colimCat i := i.elim

/-- All small colimits: `D' = ∅`, `D''` all the categories in `Type w`. -/
def colimits : ShapeClass.{w, w + 1} where
  LimIndex := PEmpty
  limShape i := i.elim
  limCat i := i.elim
  ColimIndex := Σ J : Type w, SmallCategory J
  colimShape i := i.1
  colimCat i := i.2

/-- Finite limits and all small colimits, with no exactness condition. -/
def finiteLimitsColimits : ShapeClass.{w, w + 1} where
  LimIndex := Σ (J : Type w) (_ : SmallCategory J), FinCategory J
  limShape i := i.1
  limCat i := i.2.1
  ColimIndex := Σ J : Type w, SmallCategory J
  colimShape i := i.1
  colimCat i := i.2

/-- All small limits and all small colimits. -/
def limitsColimits : ShapeClass.{w, w + 1} where
  LimIndex := Σ J : Type w, SmallCategory J
  limShape i := i.1
  limCat i := i.2
  ColimIndex := Σ J : Type w, SmallCategory J
  colimShape i := i.1
  colimCat i := i.2

end ShapeClass

variable (D : ShapeClass.{w, t})

/-! ## The 2-category `Cat_D` -/

/-- `C` is an object of `Cat_D`: it has all `D'`-limits and all `D''`-colimits. -/
class HasDLimits (C : Type u) [Category.{v} C] : Prop where
  hasLimitsOfShape (i : D.LimIndex) : HasLimitsOfShape (D.limShape i) C
  hasColimitsOfShape (i : D.ColimIndex) : HasColimitsOfShape (D.colimShape i) C

/-- `F` is a `D`-functor, a 1-cell of `Cat_D`: it preserves `D'`-limits and `D''`-colimits. -/
def IsDFunctor {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E] (F : C ⥤ E) :
    Prop :=
  (∀ i, PreservesLimitsOfShape (D.limShape i) F) ∧ ∀ i, PreservesColimitsOfShape (D.colimShape i) F

/-- The hom-category `Hom_D(R, C)` of `Cat_D`: the `D`-functors and all natural
transformations. -/
abbrev DFunctor (R : Type u) [Category.{v} R] (C : Type u') [Category.{v'} C] :=
  ObjectProperty.FullSubcategory (fun F : R ⥤ C => IsDFunctor D F)

instance hasDLimits_empty (C : Type u) [Category.{v} C] : HasDLimits ShapeClass.empty.{w, t} C :=
  ⟨fun i => i.elim, fun i => i.elim⟩

lemma isDFunctor_empty {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    (F : C ⥤ E) : IsDFunctor ShapeClass.empty.{w, t} F :=
  ⟨fun i => i.elim, fun i => i.elim⟩

/-- For the class of the finite limits, the objects of `Cat_D` are the categories with finite
limits. -/
theorem hasDLimits_finiteLimits_iff (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.finiteLimits.{w} C ↔ HasFiniteLimits C := by
  constructor
  · intro h
    exact hasFiniteLimits_of_hasFiniteLimits_of_size.{w} C fun J _ hJ =>
      h.hasLimitsOfShape ⟨J, _, hJ⟩
  · intro _
    exact ⟨fun ⟨J, _, _⟩ => inferInstanceAs (HasLimitsOfShape J C), fun i => i.elim⟩

/-- For the class of the finite limits, the `D`-functors are the functors which
preserve the finite limits. -/
theorem isDFunctor_finiteLimits_iff {C : Type u} [Category.{v} C] {E : Type u'}
    [Category.{v'} E] (F : C ⥤ E) :
    IsDFunctor ShapeClass.finiteLimits.{w} F ↔ PreservesFiniteLimits F := by
  constructor
  · intro h
    exact preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{w} F fun J _ hJ =>
      h.1 ⟨J, _, hJ⟩
  · intro _
    exact ⟨fun ⟨J, _, _⟩ => inferInstanceAs (PreservesLimitsOfShape J F), fun i => i.elim⟩

/-- For the class of all the small limits, the objects of `Cat_D` are the complete categories. -/
theorem hasDLimits_limits_iff (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.limits.{w} C ↔ HasLimitsOfSize.{w, w} C := by
  constructor
  · intro h
    exact ⟨fun J _ => h.hasLimitsOfShape ⟨J, _⟩⟩
  · intro _
    exact ⟨fun ⟨J, _⟩ => inferInstanceAs (HasLimitsOfShape J C), fun i => i.elim⟩

/-- For the class of all the small limits, the `D`-functors are the continuous functors. -/
theorem isDFunctor_limits_iff {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    (F : C ⥤ E) : IsDFunctor ShapeClass.limits.{w} F ↔ PreservesLimitsOfSize.{w, w} F := by
  constructor
  · intro h
    exact ⟨fun {J} _ => h.1 ⟨J, _⟩⟩
  · intro _
    exact ⟨fun ⟨J, _⟩ => inferInstanceAs (PreservesLimitsOfShape J F), fun i => i.elim⟩

/-- For the class of all the small limits and colimits, the objects of `Cat_D` are the complete and
cocomplete categories. -/
theorem hasDLimits_limitsColimits_iff (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.limitsColimits.{w} C ↔
      HasLimitsOfSize.{w, w} C ∧ HasColimitsOfSize.{w, w} C :=
  ⟨fun h => ⟨⟨fun J _ => h.hasLimitsOfShape ⟨J, _⟩⟩, ⟨fun J _ => h.hasColimitsOfShape ⟨J, _⟩⟩⟩,
    fun ⟨_, _⟩ => ⟨fun ⟨J, _⟩ => inferInstanceAs (HasLimitsOfShape J C),
      fun ⟨J, _⟩ => inferInstanceAs (HasColimitsOfShape J C)⟩⟩

/-- For the class of all the small limits and colimits, the `D`-functors are the functors which
preserve the small limits and the small colimits. -/
theorem isDFunctor_limitsColimits_iff {C : Type u} [Category.{v} C] {E : Type u'}
    [Category.{v'} E] (F : C ⥤ E) : IsDFunctor ShapeClass.limitsColimits.{w} F ↔
      PreservesLimitsOfSize.{w, w} F ∧ PreservesColimitsOfSize.{w, w} F :=
  ⟨fun h => ⟨⟨fun {J} _ => h.1 ⟨J, _⟩⟩, ⟨fun {J} _ => h.2 ⟨J, _⟩⟩⟩,
    fun ⟨_, _⟩ => ⟨fun ⟨J, _⟩ => inferInstanceAs (PreservesLimitsOfShape J F),
      fun ⟨J, _⟩ => inferInstanceAs (PreservesColimitsOfShape J F)⟩⟩

lemma isDFunctor_id (C : Type u) [Category.{v} C] : IsDFunctor D (𝟭 C) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

lemma IsDFunctor.comp {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
    {E' : Type u₀} [Category.{v₀} E'] {F : C ⥤ E} {G : E ⥤ E'} (hF : IsDFunctor D F)
    (hG : IsDFunctor D G) : IsDFunctor D (F ⋙ G) :=
  ⟨fun i => have := hF.1 i; have := hG.1 i; inferInstance,
    fun i => have := hF.2 i; have := hG.2 i; inferInstance⟩

lemma IsDFunctor.of_iso {X : Type u'} [Category.{v'} X] {Y : Type u₀} [Category.{v₀} Y]
    {F F' : X ⥤ Y} (e : F ≅ F') (h : IsDFunctor D F) : IsDFunctor D F' :=
  ⟨fun k => have := h.1 k; preservesLimitsOfShape_of_natIso e,
    fun k => have := h.2 k; preservesColimitsOfShape_of_natIso e⟩

/-! ## Generation -/

section Generation

variable {I : Type ℓ} {R : Type u} [Category.{v} R]

/-- The objects `i x` generate `R` under the limits and the colimits of `D`: every full subcategory
of `R` which is closed under isomorphisms, contains the `i x` and is closed under the limits of type
`D'` and the colimits of type `D''` is `R` itself. -/
def DGenerates (i : I → R) : Prop :=
  ∀ P : ObjectProperty R, P.IsClosedUnderIsomorphisms → (∀ x, P (i x)) →
    (∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k)) →
    (∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) → ∀ X, P X

/-- If the `i x` generate `R`, two transformations between `D`-functors on `R` which agree on the
`i x` are equal. -/
theorem DGenerates.whiskerLeft_injective {i : I → R} (hi : DGenerates D i) {C : Type u'}
    [Category.{v'} C] {ψ ψ' : R ⥤ C} (hψ : IsDFunctor D ψ) (hψ' : IsDFunctor D ψ')
    {σ τ : ψ ⟶ ψ'} (h : ∀ x, σ.app (i x) = τ.app (i x)) : σ = τ := by
  let P : ObjectProperty R := fun X => σ.app X = τ.app X
  have hiso : P.IsClosedUnderIsomorphisms := ⟨fun {X Y} e (hX : σ.app X = τ.app X) => by
    change σ.app Y = τ.app Y
    rw [← cancel_epi (ψ.map e.hom), σ.naturality, τ.naturality, hX]⟩
  have hlim (k : D.LimIndex) : P.IsClosedUnderLimitsOfShape (D.limShape k) := by
    refine ⟨fun X ⟨p⟩ => ?_⟩
    have := hψ'.1 k
    let hc := isLimitOfPreserves ψ' p.isLimit
    refine hc.hom_ext fun j => ?_
    change σ.app X ≫ ψ'.map (p.π.app j) = τ.app X ≫ ψ'.map (p.π.app j)
    rw [← σ.naturality, ← τ.naturality, show σ.app (p.diag.obj j) = τ.app (p.diag.obj j) from
      p.prop_diag_obj j]
  have hcolim (k : D.ColimIndex) : P.IsClosedUnderColimitsOfShape (D.colimShape k) := by
    refine ⟨fun X ⟨p⟩ => ?_⟩
    have := hψ.2 k
    let hc := isColimitOfPreserves ψ p.isColimit
    refine hc.hom_ext fun j => ?_
    have e₁ := σ.naturality (p.ι.app j)
    have e₂ := τ.naturality (p.ι.app j)
    dsimp at e₁ e₂ ⊢
    rw [e₁, e₂, show σ.app (p.diag.obj j) = τ.app (p.diag.obj j) from p.prop_diag_obj j]
  ext X
  exact hi P hiso h hlim hcolim X

/-- The property `DGenerates` depends on the objects `i x` only up to isomorphism. -/
lemma DGenerates.of_iso {i i' : I → R} (hi : DGenerates D i)
    (e : ∀ x, i x ≅ i' x) : DGenerates D i' :=
  fun P _ hI hlim hcolim X => hi P inferInstance (fun x => P.prop_of_iso (e x).symm (hI x))
    hlim hcolim X

end Generation

/-! ## Free completions -/

section FreeCompletion

variable {R : Type u} [Category.{v} R]

/-- Restriction along `F : R ⥤ R` is fully faithful on the `D`-functors `R ⥤ C`: whiskering
by `F` is a bijection on natural transformations. -/
def WhiskerBijective {R₀ : Type u₀} [Category.{v₀} R₀] (F : R₀ ⥤ R) (C : Type u)
    [Category.{v} C] : Prop :=
  ∀ r r' : R ⥤ C, IsDFunctor D r → IsDFunctor D r' →
    Function.Bijective (fun τ : r ⟶ r' => whiskerLeft F τ)

/-- The functor `j : A ⥤ R` is a free `D`-completion of `A`: the category `R` is in `Cat_D` and, for
every `C` in `Cat_D`, the restriction along `j` is an equivalence from the category of the
`D`-functors `R ⥤ C` to the category of the functors `A ⥤ C`. The objects and the arrows of `C` are
in the same universes as those of `R`. The equivalence is `IsFreeCompletion.isEquivalence`. -/
structure IsFreeCompletion {A : Type u₀} [Category.{v₀} A] (j : A ⥤ R) : Prop where
  hasDLimits : HasDLimits D R
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G : A ⥤ C) :
    ∃ r : R ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D j C

variable {D}

/-- The restriction along a free `D`-completion `j : A ⥤ R`, from the category of the `D`-functors
`R ⥤ C` to the category of the functors `A ⥤ C`, is an equivalence. -/
theorem IsFreeCompletion.isEquivalence {A : Type u₀} [Category.{v₀} A] {j : A ⥤ R}
    (h : IsFreeCompletion D j) (C : Type u) [Category.{v} C] [HasDLimits D C] :
    ((ObjectProperty.ι _ : DFunctor D R C ⥤ R ⥤ C) ⋙
      (whiskeringLeft A R C).obj j).IsEquivalence where
  faithful := ⟨fun {r r'} σ τ hστ => ObjectProperty.hom_ext _
    ((h.bijective C r.obj r'.obj r.property r'.property).1 hστ)⟩
  full := ⟨fun {r r'} σ => by
    obtain ⟨τ, hτ⟩ := (h.bijective C r.obj r'.obj r.property r'.property).2 σ
    exact ⟨ObjectProperty.homMk τ, hτ⟩⟩
  essSurj := ⟨fun G => by
    obtain ⟨r, hr, e⟩ := h.exists_lift C G
    exact ⟨⟨r, hr⟩, e⟩⟩

end FreeCompletion

end LeanPool.FreeLimitCompletions
