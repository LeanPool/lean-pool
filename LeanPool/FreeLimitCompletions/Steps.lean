/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg
public import Mathlib.Order.Interval.Set.InitialSeg
public import Mathlib.Order.SuccPred.Limit

/-!
# Basic families and algebraic categories, relative to a class of limits and colimits

Let `D` be a class of small types of limits and colimits. From the free completion of a small set
`I` under these limits and colimits, one makes other categories of `Cat_D` by three kinds of steps:
make the arrows of a small family invertible, make the two arrows of each pair of a small family
equal, adjoin a small family of arrows between given objects. Each step is given by its universal
property among the categories with the limits and colimits of `D`. The steps can be repeated along a
small well-ordered set, with a 2-colimit in `Cat_D` at each limit element.

A family `i : I → R` of objects of a category is *basic* if `R` is obtained in this way from the
free completion of `I`, with `i` as the family of the free objects. The category `R` is *algebraic*
if it has a basic family. Intuitively, `R` is then the category for a theory with a small set of
sorts, a small set of operations and a small set of axioms, where the arities are taken among the
types of limits and colimits of `D`.

## Main definitions

* `IsDLocalisation`, `IsDEqualisation`, `IsArrowAdjunction`: the three steps; `IsStep`;
* `IsPseudoCoconeD`, `IsBicolimitD`: the 2-colimits in `Cat_D`, as functors on the Grothendieck
  construction;
* `BasicSequence`, `IsDBasic`, `IsDAlgebraic`.

## References

* A. Grothendieck, lectures on topos theory, Buffalo (1973), unpublished: the notion of basic family
  and the question whether every generating family is basic
* G. M. Kelly, *Basic concepts of enriched category theory*, Reprints in Theory and Applications of
  Categories 10 (2005), Chapter 6
-/

@[expose] public section

universe w t u v u' v' w'

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

variable (D : ShapeClass.{w, t})

/-! ## The free constructions -/

section Constructions

variable {R : Type u} [Category.{v} R] {R' : Type u} [Category.{v} R']

/-- The localisation `F : R ⥤ R'` of `R` at a small family of arrows `s` in `Cat_D`: for every `C`
in `Cat_D`, restriction along `F` is fully faithful on `D`-functors, with essential image the
`D`-functors that invert `s`. -/
structure IsDLocalisation {κ : Type w'} (s : κ → Arrow R) (F : R ⥤ R') : Prop where
  hasDLimits : HasDLimits D R'
  isDFunctor : IsDFunctor D F
  isIso_map (k : κ) : IsIso (F.map (s k).hom)
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (ψ : R ⥤ C) :
    IsDFunctor D ψ → (∀ k, IsIso (ψ.map (s k).hom)) →
      ∃ r : R' ⥤ C, IsDFunctor D r ∧ Nonempty (F ⋙ r ≅ ψ)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D F C

/-- The equalisation `F : R ⥤ R'` of a small family of parallel pairs `f k, g k` in `Cat_D`:
restriction along `F` is fully faithful on `D`-functors, with essential image the `D`-functors
`ψ` with `ψ (f k) = ψ (g k)` for all `k`. -/
structure IsDEqualisation {κ : Type w'} {a b : κ → R} (f g : ∀ k, a k ⟶ b k) (F : R ⥤ R') :
    Prop where
  hasDLimits : HasDLimits D R'
  isDFunctor : IsDFunctor D F
  map_eq (k : κ) : F.map (f k) = F.map (g k)
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (ψ : R ⥤ C) :
    IsDFunctor D ψ → (∀ k, ψ.map (f k) = ψ.map (g k)) →
      ∃ r : R' ⥤ C, IsDFunctor D r ∧ Nonempty (F ⋙ r ≅ ψ)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D F C

/-- The adjunction of a small family of arrows `γ k : F (a k) ⟶ F (b k)` :
`D`-functors `R' ⥤ C` are the pairs of a `D`-functor `ψ : R ⥤ C` and arrows
`β k : ψ (a k) ⟶ ψ (b k)`, and transformations are those compatible with the arrows. -/
structure IsArrowAdjunction {κ : Type w'} (a b : κ → R) (F : R ⥤ R')
    (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)) : Prop where
  hasDLimits : HasDLimits D R'
  isDFunctor : IsDFunctor D F
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (ψ : R ⥤ C)
      (β : ∀ k, ψ.obj (a k) ⟶ ψ.obj (b k)) : IsDFunctor D ψ →
    ∃ (r : R' ⥤ C) (e : F ⋙ r ≅ ψ), IsDFunctor D r ∧
      ∀ k, r.map (γ k) ≫ e.hom.app (b k) = e.hom.app (a k) ≫ β k
  injective (C : Type u) [Category.{v} C] [HasDLimits D C] (r r' : R' ⥤ C) :
    IsDFunctor D r → IsDFunctor D r' → Function.Injective (fun τ : r ⟶ r' => whiskerLeft F τ)
  surjective (C : Type u) [Category.{v} C] [HasDLimits D C] (r r' : R' ⥤ C)
      (σ : F ⋙ r ⟶ F ⋙ r') : IsDFunctor D r → IsDFunctor D r' →
    (∀ k, r.map (γ k) ≫ σ.app (b k) = σ.app (a k) ≫ r'.map (γ k)) →
      ∃ τ : r ⟶ r', whiskerLeft F τ = σ

/-- A step of a basic sequence: a localisation, an equalisation or an adjunction of arrows,
with data indexed by a small type. -/
def IsStep (F : R ⥤ R') : Prop :=
  (∃ (κ : Type w) (s : κ → Arrow R), IsDLocalisation D s F) ∨
  (∃ (κ : Type w) (a b : κ → R) (f g : ∀ k, a k ⟶ b k), IsDEqualisation D f g F) ∨
  ∃ (κ : Type w) (a b : κ → R) (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)),
    IsArrowAdjunction D a b F γ

end Constructions

/-! ## 2-colimits in `Cat_D` -/

section Bicolimits

variable {K : Type*} [Category K] (Ψ : K ⥤ Cat.{v, u})

/-- A pseudo-cocone in `Cat_D` over the strict diagram `Ψ`, with vertex `X`: a functor from the
Grothendieck construction `∫ Ψ` that inverts the cocartesian arrows and is a `D`-functor on
each fibre. Natural transformations between such functors are the modifications. -/
def IsPseudoCoconeD {X : Type u'} [Category.{v'} X] (G : Grothendieck Ψ ⥤ X) : Prop :=
  (∀ {x y : Grothendieck Ψ} (f : x ⟶ y), IsIso f.fiber → IsIso (G.map f)) ∧
    ∀ k, IsDFunctor D (Grothendieck.ι Ψ k ⋙ G)

/-- The pseudo-cocone `G` with vertex `X` is a 2-colimit in `Cat_D`: `X` is in `Cat_D` and, for
every `C` in `Cat_D`, composition with `G` is an equivalence from `Hom_D(X, C)` to the
pseudo-cocones with vertex `C`. -/
structure IsBicolimitD (X : Type u) [Category.{v} X] (G : Grothendieck Ψ ⥤ X) : Prop where
  hasDLimits : HasDLimits D X
  isPseudoCocone : IsPseudoCoconeD D Ψ G
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G' : Grothendieck Ψ ⥤ C) :
    IsPseudoCoconeD D Ψ G' → ∃ r : X ⥤ C, IsDFunctor D r ∧ Nonempty (G ⋙ r ≅ G')
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D G C

/-- The projection `∫ (const X) ⥤ X` of the Grothendieck construction of a constant diagram. -/
def constProj (X : Cat.{v, u}) : Grothendieck ((Functor.const K).obj X) ⥤ X where
  obj p := p.fiber
  map f := f.fiber
  map_id _ := rfl
  map_comp _ _ := by simp

/-- The pseudo-cocone `∫ Ψ ⥤ c.pt` of a strict cocone `c` over `Ψ` in `Cat`: `(k, x) ↦ c_k x`. -/
def coconeFunctor (c : Cocone Ψ) : Grothendieck Ψ ⥤ c.pt :=
  Grothendieck.map c.ι ⋙ constProj c.pt

end Bicolimits

/-! ## Basic and algebraic -/

section Basic

variable {I : Type w} {R : Type u} [Category.{v} R]

/-- A basic sequence for `i : I → R`: a strict chain `(R_α)_{α ∈ J}` in `Cat_D`, indexed by a small
well-ordered set with a top element. It starts at the free completion of the discrete category `I`;
each successor stage is obtained from the previous one by a step (`IsStep`); the stage at a limit
element is the 2-colimit in `Cat_D` of the earlier stages. An equivalence `R_⊤ ≌ R` is given, under
which `I → R_⊥ → R_⊤ → R` is isomorphic to `i`. -/
structure BasicSequence (i : I → R) where
  /-- The well-ordered index of the sequence. -/
  J : Type w
  /-- The order of the index. -/
  [linearOrder : LinearOrder J]
  /-- The index of the first stage. -/
  [orderBot : OrderBot J]
  /-- The index of the last stage. -/
  [orderTop : OrderTop J]
  /-- The successors, which exist because the order is a well-order. -/
  [succOrder : SuccOrder J]
  [wellFoundedLT : WellFoundedLT J]
  /-- The chain `α ↦ R_α`. -/
  Φ : J ⥤ Cat.{v, u}
  hasDLimits (j : J) : HasDLimits D (Φ.obj j)
  isDFunctor {j j' : J} (f : j ⟶ j') : IsDFunctor D (Φ.map f).toFunctor
  /-- The functor from `I` to the first stage. -/
  base : Discrete I ⥤ Φ.obj ⊥
  isFreeCompletion : IsFreeCompletion D base
  isStep (j : J) (hj : ¬ IsMax j) : IsStep D (Φ.map (homOfLE (Order.le_succ j))).toFunctor
  isBicolimit (j : J) (hj : Order.IsSuccLimit j) :
    IsBicolimitD D _ (Φ.obj j) (coconeFunctor _ ((Set.principalSegIio j).cocone Φ))
  /-- The last stage is `R`. -/
  equiv : Φ.obj ⊤ ≌ R
  compat : Nonempty (base ⋙ (Φ.map (homOfLE bot_le)).toFunctor ⋙ equiv.functor ≅
    Discrete.functor i)

/-- The family `i : I → R` is basic: `R` is obtained from the free completion of the set `I` by a
small transfinite sequence of steps, each of which makes given arrows invertible, makes given pairs
of parallel arrows equal, or adjoins arrows between given objects; and `i` is the family of the
free objects. -/
def IsDBasic (i : I → R) : Prop :=
  Nonempty (BasicSequence D i)

variable (R) in
/-- The category `R` is algebraic relative to `D`: some small family of objects of `R` is basic. -/
def IsDAlgebraic : Prop :=
  ∃ (I' : Type w) (i : I' → R), IsDBasic D i

end Basic

end

end LeanPool.FreeLimitCompletions
