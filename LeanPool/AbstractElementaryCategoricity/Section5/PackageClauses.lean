/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.WorkingScheme
public import LeanPool.AbstractElementaryCategoricity.Section5.PresentationClause

/-! # Package clauses -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Definition 5.2(2), presentations. Well-order presentations of eligible cardinality are
compared to scheme objects by vertexwise language equivalence, and an order embedding of
well-orders of eligible cardinalities induces a permitted arrow between any objects at those
levels. (Every object is isomorphic to a well-order presentation by the empty-diagram clause of
the scheme, so it is enough to state the arrow condition for arbitrary objects.) -/
class HasPresentations {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (F : TermTemplate K S) : Prop where
  /-- At an eligible level, the vertex models of `F.present I` are language-equivalent to those of
  any scheme object whenever `#I` equals that level. -/
  present_equiv : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
    (I : Type u) [LinearOrder I] [Nonempty I],
    #I = μ →
    ∀ v, Nonempty (((F.present I).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ X).obj v).carrier)
  /-- An order embedding of well-orders of eligible cardinalities induces a permitted arrow. -/
  wellOrder_arrow : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    [WellFoundedLT I] [WellFoundedLT J]
    (X : W.Object μ hμ) (Y : W.Object ν hν) (_f : I ↪o J),
    #I = μ → #J = ν →
    ∃ arr : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      W.permitted (X := X) (Y := Y) arr

/-- Definition 5.2(1), unions. Paper (aec.tex 2383): "For an increasing nonempty chain of objects
  at level
`µ`, whose union has total cardinality `µ`, the union is an object at that level and the inclusions
into it are
arrows. If all members of the chain map by the inclusions into one object `Z` at an eligible level
`ν ≥ µ`,
then the inclusion of the union into `Z` is an arrow."

The chain is indexed by a nonempty linear order, with arrows `le i j` only for `i ≤ j` (identity at
`i = i`,
composing along `i ≤ j ≤ k`). "whose union has total cardinality `µ`": at each vertex a set `A` of
at most `µ` elements
of the members represents every element up to the chain identifications. The union `U` receives
permitted
arrows `incl i` forming a cocone that jointly covers `U` (it is the union, not a larger object); a
cocone of
permitted arrows into `Z` at `ν ≥ µ` factors through `U` by a permitted arrow. -/
class HasChainUnions {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  union : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (index : Type u) [LinearOrder index]
    [Nonempty index] (obj : index → W.Object μ hμ)
    (le : ∀ i j : index, i ≤ j → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ (obj j)))
    (_le_arrow : ∀ i j h, W.permitted (X := obj i) (Y := obj j) (le i j h)),
    (∀ i, le i i le_rfl = SystemArrow.refl _) →
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk)) →
    (∀ v, ∃ A : Set (Σ i, ((W.asSystem hμ (obj i)).obj v).carrier), #A ≤ μ ∧
      ∀ i (x : ((W.asSystem hμ (obj i)).obj v).carrier), ∃ p, p ∈ A ∧ ∃ (k : index) (hik : i ≤ k)
        (hpk : p.1 ≤ k), (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2) →
    ∃ U : W.Object μ hμ,
      ∃ incl : (i : index) → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ U),
        (∀ i, W.permitted (X := obj i) (Y := U) (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
          (toZ : (i : index) →
            SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hν Z)),
          (∀ i, W.permitted (X := obj i) (Y := Z) (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Z),
            W.permitted (X := U) (Y := Z) toU ∧
            ∀ i, SystemArrow.comp (incl i) toU = toZ i

/-- Definition 5.2(2), mixed downward closure. At most `ν` vertex occurrences in a level-`μ`
object sit in an arrow image of some level-`ν` object. -/
class HasMixedDownward {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  downward : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (X : W.Object μ hμ) (ι : Type u)
    (occ : ι → Occurrence K S (W.asSystem hμ X)),
    ν ≤ μ → #ι ≤ ν →
    ∃ Y : W.Object ν hν,
      ∃ f : SystemArrow K S (W.asSystem hν Y) (W.asSystem hμ X),
        W.permitted (X := Y) (Y := X) f ∧
        ∀ i, ∃ y : Occurrence K S (W.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩

/-- Definition 5.2(3), saturation. A joint diagram of bounded length that extends the diagram
of an actual bounded list, and is witnessed in any eligible object, is realized over that list at
its own level.

The witness `ext` extends the list `base` whose diagram is that of the actual list `xs`
(`ext ∘ Sum.inl = base`). Without this link the clause would ask for a realization of an
arbitrary list `ext` over `xs`, which fails already for `ext` constant and `xs` injective. -/
class IsSaturated {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  saturated : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {α β : Type u} (X : W.Object μ hμ) (Y : W.Object ν hν)
    (xs : α → Occurrence K S (W.asSystem hμ X))
    (base : α → Occurrence K S (W.asSystem hν Y))
    (ext : α ⊕ β → Occurrence K S (W.asSystem hν Y)),
    #α < μ → #β < μ →
    (∀ i, ext (Sum.inl i) = base i) →
    W.DiagramEq (X := X) (Y := Y) xs base →
    ∃ (Z : W.Object μ hμ)
      (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
      (zs : α ⊕ β → Occurrence K S (W.asSystem hμ Z)),
      W.permitted (X := X) (Y := Z) f ∧
      (∀ i, zs (Sum.inl i) = ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩) ∧
      W.DiagramEq (X := Z) (Y := Y) zs ext

/-- Definition 5.2(4), paper form (`AEC/Section5/text.md` clause 4 / aec.tex 2389).

A `SystemArrow` (strong vertex maps + edge commutation) is `permitted` when it arises from
compatible `DiagramEq` matches on an **increasing `ℕ`-chain of bounded lists that exhaust the
domain**. Component strongness is already the `onVertex_strong` field; concluding `permitted` is
the additional scheme condition.

The previous Lean form (DiagramEq on **every** list of size `< μ`) was strictly stronger than the
paper and blocked `general_615_tower_exhaust`: at `cf μ = ω`, a countable list can meet every stage
of a countable exhaustion, so the tower supplies no match for that list. -/
class SatisfiesExhaustion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop where
  exhaustion : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    {α : ℕ → Type u}
    (xs : ∀ n, α n → Occurrence K S (W.asSystem hμ X))
    (_hα : ∀ n, #(α n) < μ)
    (_hmono : ∀ n, ∃ e : α n → α (n + 1), ∀ i, xs (n + 1) (e i) = xs n i)
    (_hcov : ∀ o : Occurrence K S (W.asSystem hμ X), ∃ n i, xs n i = o)
    (_hdiag : ∀ n, W.DiagramEq (X := X) (Y := Y) (xs n)
      (fun i => ⟨(xs n i).1, f.onVertex (xs n i).1 (xs n i).2⟩)),
    W.permitted (X := X) (Y := Y) f

/-- The working-package clauses of Definition 5.2 other than the presentation clause of
5.2(2): chain unions, mixed downward clause, saturation, exhaustion. -/
def IsWorkingPackageCore {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  HasChainUnions W ∧ HasMixedDownward W ∧ IsSaturated W ∧ SatisfiesExhaustion W

/-- **Definition 5.2**: the working-package clauses beyond the scheme data, including the
presentation clause of 5.2(2) (`HasTermPresentations`: finite-support term template, `F(I)`
objects, substitution arrows also across levels, every object isomorphic to a well-ordered
presentation). -/
def IsWorkingPackage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  HasChainUnions W ∧ HasMixedDownward W ∧ IsSaturated W ∧ SatisfiesExhaustion W ∧
    HasTermPresentations W

theorem IsWorkingPackage.core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (h : IsWorkingPackage W) : IsWorkingPackageCore W :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem IsWorkingPackageCore.restrictEligible {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (hW : IsWorkingPackageCore W)
    (T : Set Cardinal.{u}) (hT : T ⊆ W.eligible)
    (hunbounded : ∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) :
    IsWorkingPackageCore (W.restrictEligible T hT hunbounded) := by
  let W' := W.restrictEligible T hT hunbounded
  refine ⟨{ union := ?_ }, { downward := ?_ }, { saturated := ?_ }, { exhaustion := ?_ }⟩
  · intro μ hμ index _ _ obj le hle hid hcomp hA
    obtain ⟨U, incl, hincl, hcompat, hcov, hfac⟩ :=
      hW.1.union (hT hμ) index obj le hle hid hcomp hA
    refine ⟨U, incl, hincl, hcompat, hcov, ?_⟩
    intro ν hν Z toZ htoZ htoZcomp hμν
    exact hfac (hT hν) Z toZ htoZ htoZcomp hμν
  · intro μ ν hμ hν X ι occ hνμ hι
    exact hW.2.1.downward (hT hμ) (hT hν) X ι occ hνμ hι
  · intro μ ν hμ hν α β X Y xs base ext hα hβ hext hdiag
    exact hW.2.2.1.saturated (hμ := hT hμ) (hν := hT hν)
      X Y xs base ext hα hβ hext hdiag
  · intro μ hμ X Y f α xs hα hmono hcov hdiag
    exact hW.2.2.2.exhaustion (hμ := hT hμ) X Y f xs hα hmono hcov hdiag

theorem IsWorkingPackage.presentations {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (h : IsWorkingPackage W) : HasTermPresentations W :=
  h.2.2.2.2

theorem isWorkingPackage_of_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (h : IsWorkingPackageCore W) (hp : HasTermPresentations W) :
    IsWorkingPackage W :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hp⟩

end
end AEC
