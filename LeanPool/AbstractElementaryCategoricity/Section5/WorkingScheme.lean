/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.TermTemplate

/-! # Working scheme -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Definition 5.2.** A working scheme on an eligible class `S`, a finite system shape, and a
term template. Objects at level `μ` have every vertex of cardinality `μ`. Arrows are the
permitted system arrows. `D`-diagrams are the equivalence `DiagramEq`.

`DiagramEq` is a relation on lists of every length, but Definition 5.2(3) speaks of lists of
bounded cardinality: preservation under arrows (`diagram_preserved`) and homogeneity
(`diagram_iso`) are asserted for lists bounded at the levels involved (`#α < μ`). Unbounded,
these two clauses would make every same-level arrow vertexwise bijective.

`IsStructIso` is the scheme-specific notion of structural isomorphism at one level. For ordinary
(single-model / unmarked) schemes this is vertexwise bijectivity. For named schemes it also
requires that the arrow preserve the fixed names. -/
structure WorkingScheme (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) where
  /-- The cardinals at which the scheme supplies objects. -/
  eligible : Set Cardinal.{u}
  eligible_unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ eligible
  /-- Convention 5.1 (aec.tex 2088): "An eligible level is an infinite cardinal". -/
  eligible_infinite : ∀ μ ∈ eligible, ℵ₀ ≤ μ
  /-- The type of scheme objects at an eligible cardinal. -/
  Object : ∀ μ : Cardinal.{u}, μ ∈ eligible → Type u
  /-- Interpret an eligible scheme object as a system with the fixed shape. -/
  asSystem : ∀ {μ} (h : μ ∈ eligible), Object μ h → SystemObject K S
  vertex_card : ∀ {μ} (h : μ ∈ eligible) (X : Object μ h) (v : S.Vertex),
    Model.card ((asSystem h X).obj v) = μ
  /-- The order-indexed family used to present the scheme objects. -/
  template : TermTemplate K S
  /-- The chosen class of usable arrows between scheme objects at eligible levels. -/
  permitted : ∀ {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    SystemArrow K S (asSystem hμ X) (asSystem hν Y) → Prop
  /-- Scheme-specific structural isomorphisms at one level. -/
  IsStructIso : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ),
    SystemArrow K S (asSystem hμ X) (asSystem hμ Y) → Prop
  /-- Every structural isomorphism is vertexwise bijective. -/
  isStructIso_bijective : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
    IsStructIso (X := X) (Y := Y) f → ∀ v, Function.Bijective (f.onVertex v)
  /-- The identity arrow is a structural isomorphism. -/
  isStructIso_refl : ∀ {μ} {hμ : μ ∈ eligible} (X : Object μ hμ),
    IsStructIso (X := X) (Y := X) (SystemArrow.refl (asSystem hμ X))
  /-- Structural isomorphisms are permitted arrows. -/
  structural_iso : ∀ {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)),
    IsStructIso (X := X) (Y := Y) f → permitted (X := X) (Y := Y) f
  /-- Arrows compose. -/
  comp : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (f : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (g : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted (X := X) (Y := Y) f → permitted (X := Y) (Y := Z) g →
      permitted (X := X) (Y := Z) (SystemArrow.comp f g)
  /-- If `X` sits in `Y` and both inclusions into `Z` are arrows, then `X → Y` is an arrow. -/
  coherent : ∀ {μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    {X : Object μ hμ} {Y : Object ν hν} {Z : Object ρ hρ}
    (xy : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (xz : SystemArrow K S (asSystem hμ X) (asSystem hρ Z))
    (yz : SystemArrow K S (asSystem hν Y) (asSystem hρ Z)),
    permitted (X := X) (Y := Z) xz → permitted (X := Y) (Y := Z) yz →
    (∀ v, (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v) →
    permitted (X := X) (Y := Y) xy
  /-- Equality of `D`-diagrams of lists of occurrences. -/
  DiagramEq : ∀ {α : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    (α → Occurrence K S (asSystem hμ X)) →
    (α → Occurrence K S (asSystem hν Y)) → Prop
  diagram_refl : ∀ {α μ} {hμ : μ ∈ eligible} (X : Object μ hμ)
    (xs : α → Occurrence K S (asSystem hμ X)),
    DiagramEq (X := X) (Y := X) xs xs
  diagram_symm : ∀ {α μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y)),
    DiagramEq (X := X) (Y := Y) xs ys → DiagramEq (X := Y) (Y := X) ys xs
  diagram_trans : ∀ {α μ ν ρ} {hμ : μ ∈ eligible} {hν : ν ∈ eligible} {hρ : ρ ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν) (Z : Object ρ hρ)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y))
    (zs : α → Occurrence K S (asSystem hρ Z)),
    DiagramEq (X := X) (Y := Y) xs ys → DiagramEq (X := Y) (Y := Z) ys zs →
      DiagramEq (X := X) (Y := Z) xs zs
  /-- The empty list has a single diagram (Definition 5.2(3)). -/
  diagram_empty : ∀ {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν),
    DiagramEq (X := X) (Y := Y)
      (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim)
  /-- Every permitted arrow preserves the diagram of every list bounded at both levels
  (Definition 5.2(3): diagrams compare bounded lists in objects large enough for the index
  set). The bound is necessary: for a list enumerating a whole vertex, preservation at one level
  together with `diagram_iso` would force every same-level arrow to be surjective. -/
  diagram_preserved : ∀ {α : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hν Y))
    (_hf : permitted (X := X) (Y := Y) f)
    (xs : α → Occurrence K S (asSystem hμ X)),
    #α < μ → #α < ν →
    DiagramEq (X := X) (Y := Y) xs
      (fun i => ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩)
  /-- Diagram equality respects reindexing along an equivalence (Definition 5.2(3)). -/
  diagram_reindex : ∀ {α β : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν) (e : α ≃ β)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y)),
    DiagramEq (X := X) (Y := Y) xs ys ↔
      DiagramEq (X := X) (Y := Y) (fun b => xs (e.symm b)) (fun b => ys (e.symm b))
  /-- Diagram equality respects restrictions to summands (Definition 5.2(3)). -/
  diagram_restrict : ∀ {α β : Type u} {μ ν} {hμ : μ ∈ eligible} {hν : ν ∈ eligible}
    (X : Object μ hμ) (Y : Object ν hν)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hν Y))
    (xs' : β → Occurrence K S (asSystem hμ X))
    (ys' : β → Occurrence K S (asSystem hν Y)),
    DiagramEq (X := X) (Y := Y) (Sum.elim xs xs') (Sum.elim ys ys') →
      DiagramEq (X := X) (Y := Y) xs ys ∧ DiagramEq (X := X) (Y := Y) xs' ys'
  /-- At one level, two lists bounded at that level have equal diagrams exactly when a
  structural isomorphism matches them (Definition 5.2(3): "two bounded lists"). -/
  diagram_iso : ∀ {α : Type u} {μ} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (xs : α → Occurrence K S (asSystem hμ X))
    (ys : α → Occurrence K S (asSystem hμ Y)),
    #α < μ →
    (DiagramEq (X := X) (Y := Y) xs ys ↔
      ∃ f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y),
        IsStructIso (X := X) (Y := Y) f ∧
        ∀ i, ys i = ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩)
  /-- Definition 5.2(3): "The number of diagrams at a fixed arity has a set-sized bound
  independent of the level." For each arity `α` there is a cardinal `B` such that every family
  of lists of arity `α`, in objects of eligible levels `μ i > #α`, whose members have pairwise
  distinct `D`-diagrams, has at most `B` members. -/
  diagram_count_bound : ∀ (α : Type u), ∃ B : Cardinal.{u},
    ∀ {ι : Type u} (μ : ι → Cardinal.{u}) (hμ : ∀ i, μ i ∈ eligible)
      (X : ∀ i, Object (μ i) (hμ i))
      (xs : ∀ i, α → Occurrence K S (asSystem (hμ i) (X i))),
      (∀ i, #α < μ i) →
      (∀ i j, i ≠ j → ¬ DiagramEq (X := X i) (Y := X j) (xs i) (xs j)) → #ι ≤ B

/-- Restrict the eligible levels while retaining the same objects and arrows. -/
def WorkingScheme.restrictEligible (W : WorkingScheme K S) (T : Set Cardinal.{u})
    (hT : T ⊆ W.eligible) (hunbounded : ∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) :
    WorkingScheme K S where
  eligible := T
  eligible_unbounded := hunbounded
  eligible_infinite := fun μ hμ => W.eligible_infinite μ (hT hμ)
  Object := fun μ hμ => W.Object μ (hT hμ)
  asSystem := fun {μ} hμ X => W.asSystem (hT hμ) X
  vertex_card := fun {μ} hμ X v => W.vertex_card (hT hμ) X v
  template := W.template
  permitted := fun {μ ν} {hμ} {hν} X Y f => W.permitted (X := X) (Y := Y) f
  IsStructIso := fun {μ} {hμ} X Y f => W.IsStructIso X Y f
  isStructIso_bijective := fun {μ} {hμ} X Y f h => W.isStructIso_bijective X Y f h
  isStructIso_refl := fun {μ} {hμ} X => W.isStructIso_refl X
  structural_iso := fun {μ} {hμ} X Y f h => W.structural_iso X Y f h
  comp := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} f g hf hg => W.comp f g hf hg
  coherent := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} xy xz yz hxz hyz h =>
    W.coherent xy xz yz hxz hyz h
  DiagramEq := fun {α μ ν} {hμ} {hν} X Y xs ys => W.DiagramEq X Y xs ys
  diagram_refl := fun {α μ} {hμ} X xs => W.diagram_refl X xs
  diagram_symm := fun {α μ ν} {hμ} {hν} X Y xs ys h => W.diagram_symm X Y xs ys h
  diagram_trans := fun {α μ ν ρ} {hμ} {hν} {hρ} X Y Z xs ys zs hxy hyz =>
    W.diagram_trans X Y Z xs ys zs hxy hyz
  diagram_empty := fun {μ ν} {hμ} {hν} X Y => W.diagram_empty X Y
  diagram_preserved := fun {α μ ν} {hμ} {hν} X Y f hf xs hαμ hαν =>
    W.diagram_preserved X Y f hf xs hαμ hαν
  diagram_reindex := fun {α β μ ν} {hμ} {hν} X Y e xs ys =>
    W.diagram_reindex X Y e xs ys
  diagram_restrict := fun {α β μ ν} {hμ} {hν} X Y xs ys xs' ys' h =>
    W.diagram_restrict X Y xs ys xs' ys' h
  diagram_iso := fun {α μ} {hμ} X Y xs ys hα =>
    W.diagram_iso X Y xs ys hα
  diagram_count_bound := fun α => by
    obtain ⟨B, hB⟩ := W.diagram_count_bound α
    refine ⟨B, ?_⟩
    intro ι μ hμ X xs hα hdistinct
    exact hB μ (fun i => hT (hμ i)) X xs hα hdistinct

/-- Ordinary schemes: structural isomorphism is vertexwise bijectivity. -/
abbrev bijectiveStructIso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {eligible : Set Cardinal.{u}}
    {Object : ∀ μ : Cardinal.{u}, μ ∈ eligible → Type u}
    (asSystem : ∀ {μ} (h : μ ∈ eligible), Object μ h → SystemObject K S)
    {μ : Cardinal.{u}} {hμ : μ ∈ eligible} (X Y : Object μ hμ)
    (f : SystemArrow K S (asSystem hμ X) (asSystem hμ Y)) : Prop :=
  ∀ v, Function.Bijective (f.onVertex v)

/-- **Ordinary (unmarked) working scheme.** English Def 5.2: for schemes without an extra
isomorphism condition, “structural isomorphism” is vertexwise bijectivity. Named schemes add
name preservation and are not ordinary. Required by `general_proposition_7_5` so that clause 2’s
“isomorphic over those data” matches the English (not an adversarially stricter `IsStructIso`). -/
def IsOrdinaryScheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)),
    W.IsStructIso (X := X) (Y := Y) f ↔ ∀ v, Function.Bijective (f.onVertex v)

end
end AEC
