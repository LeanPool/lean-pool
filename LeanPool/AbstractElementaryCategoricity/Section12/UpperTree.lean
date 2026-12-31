/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BranchTree
public import LeanPool.AbstractElementaryCategoricity.Section12.JointDiagram
public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape

/-!
# Children of a branch world, opposite comparisons, and the stages of the tree

- result: Lemma 12.3 (Joint boundary comparisons), children of a branch world and the stages of the
  tree of branch worlds
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:94-102
- step: definitions: the differing comparisons (13) of a list with an occurrence-tagged upper test
  in two tops; a pair of children of a branch world with opposite comparisons (4710); the splitting
  property of the tree; leaf isomorphisms (4718); the hypotheses supplied by the return isomorphism
  (4710), the plus-child boundary extension (4714) and the limit stage (4716).
- excerpt: aec.tex 4690 "The comparisons of (f, d⁻) in Y⁻ and (e(f), d⁺) in Y⁺ (13) differ. The
  notation in (13) includes the indicated vertex occurrences."; 4710 "Transport the minus and plus
  extensions along this return isomorphism, using e on the plus base. They give children C_{η⌢0}
  and C_{η⌢1} over C_η, with opposite comparisons to f_η and with the given identification between
  their proper upper vertices. On their lower proper vertices that identification is the identity
  of the current branch world."; 4716 "At a limit i ≤ ε, take unions along each branch and in the
  reference chain."; 4718 "Obtain a full isomorphism j_η: C_η ≃ R_ε."
- note: INTERPRETATION (Dec 15): a "comparison" of (13) is the bounded K-diagram (Lemma 12.3's own
  notion, aec.tex 4678 "preserves the bounded K-diagram of every occurrence-tagged boundary list,
  computed in the respective top models") of the list followed by the occurrence-tagged test, read
  in the top; "differ" means some admissible bound σ separates them (`TopListsDiffer`). "Opposite
  comparisons" of the two children is this difference between them. The identification of the
  children is a prescribed boundary isomorphism (Definition 12.1) that is the identity on the image
  of the current branch world and carries one copy of the test to the other. The stage hypotheses
  (`ReturnTransport`, `PlusBoundaryExt`, `ChainUnionAt`) are the three constructions of the
  successor and limit stages, stated without the tree so that each is a separate node; the tree is
  assembled from them in `infra_12_3_up_tree`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The comparisons of two lists in two tops differ (aec.tex 4690, (13)): some admissible bound
separates their bounded K-diagrams. -/
def TopListsDiffer (SD : StableDiagram K) (Z0 Z1 : GeometricSystem K n L) {α : Type u}
    (x0 : α → (Z0.vertex Finset.univ).carrier) (x1 : α → (Z1.vertex Finset.univ).carrier) :
    Prop :=
  ∃ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (_ : aleph0 ≤ σ)
    (h0 : SD.t σ ≤ Model.card (Z0.vertex Finset.univ))
    (h1 : SD.t σ ≤ Model.card (Z1.vertex Finset.univ)),
    ¬ SD.same hσ (Z0.inK Finset.univ) (Z1.inK Finset.univ) h0 h1 x0 x1

/-- A list of the top followed by an occurrence-tagged list of proper vertices, read in the top
(aec.tex 4690 "The notation in (13) includes the indicated vertex occurrences"). -/
def topTestList (Z : GeometricSystem K n L) {α β : Type u}
    (x : α → (Z.vertex Finset.univ).carrier)
    (tf : β → {s : Finset (Fin n) // s ≠ Finset.univ}) (d : ∀ j, (Z.vertex (tf j).val).carrier) :
    α ⊕ β → (Z.vertex Finset.univ).carrier :=
  Sum.elim x (fun j => Z.le (Finset.subset_univ _) (d j))

/-- **The two children of a branch world** (aec.tex 4710): steps of shape `Q` over `C`, an
upper test with one copy in each child, the given identification between their proper vertices
(the identity on the current branch world, carrying one copy of the test to the other), and
opposite comparisons to the copy of `f`. -/
structure BranchChildren (D : MinimalData K) (SD : StableDiagram K) (Q : Set (Finset (Fin n)))
    (μ : Cardinal.{u}) {α : Type u} (β : Type u) {C : GeometricSystem K n L}
    (PC : C.IsPointed D) (f : α → (C.vertex Finset.univ).carrier) where
  /-- The geometric system assigned to each of the two children. -/
  child : Bool → GeometricSystem K n L
  /-- The pointed structure on each child of the branch node. -/
  P : ∀ c, (child c).IsPointed D
  uniform : ∀ c, (child c).UniformAt μ
  /-- The geometric embedding of the branch node into the chosen child. -/
  inc : ∀ c, GeometricArrow K C (child c)
  inc_pointed : ∀ c, (inc c).IsPointed PC (P c)
  inc_step : ∀ c, (inc c).IsStepOfShape Q μ
  /-- The proper face used by each distinguishing test. -/
  testFace : β → {s : Finset (Fin n) // s ≠ Finset.univ}
  /-- The test occurrence in the indicated face of a child. -/
  test : ∀ c j, ((child c).vertex (testFace j).val).carrier
  /-- The prescribed boundary comparison between the two children. -/
  ident : PrescribedBoundaryIso K (child false) (child true)
  ident_pointed : ident.IsPointed (P false) (P true)
  ident_inc : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.vertex s).carrier),
    ident.onFace s hs ((inc false).onVertex s x) = (inc true).onVertex s x
  ident_test : ∀ j, ident.onFace _ (testFace j).property (test false j) = test true j
  opposite : TopListsDiffer SD (child false) (child true)
    (topTestList _ (fun a => (inc false).onVertex Finset.univ (f a)) testFace (test false))
    (topTestList _ (fun a => (inc true).onVertex Finset.univ (f a)) testFace (test true))

/-- The splitting property of the tree (aec.tex 4710, 4720): at every splitting node the two
children have opposite comparisons of their copies of `f` with the two copies of the test. -/
def BranchTree.Splits {D : MinimalData K} {Q : Set (Finset (Fin n))} {μ : Cardinal.{u}}
    {tailEpsilon : Ordinal.{u}} {α β : Type u} {X : GeometricSystem K n L}
    {f : α → (X.vertex Finset.univ).carrier} (SD : StableDiagram K)
    (Tr : BranchTree K D L Q μ tailEpsilon β X f) : Prop :=
  ∀ (i : Ordinal.{u}) (hi : Order.succ i ≤ tailEpsilon) (η : Set.Iio i → Bool),
    TopListsDiffer SD (Tr.C _ hi (branchSnoc η false)) (Tr.C _ hi (branchSnoc η true))
      (topTestList _ (Tr.copyF _ hi (branchSnoc η false)) (Tr.testFace i hi η)
        (Tr.test i hi η false))
      (topTestList _ (Tr.copyF _ hi (branchSnoc η true)) (Tr.testFace i hi η)
        (Tr.test i hi η true))

/-- A leaf isomorphism `j_η : C_η ≃ R_ε` (aec.tex 4718): pointed, strong, extending the boundary
map `b_η`, and commuting with the inclusions. -/
def BranchTree.LeafIsoAt {D : MinimalData K} {Q : Set (Finset (Fin n))} {μ : Cardinal.{u}}
    {tailEpsilon : Ordinal.{u}} {α β : Type u} {X : GeometricSystem K n L}
    {f : α → (X.vertex Finset.univ).carrier} (Tr : BranchTree K D L Q μ tailEpsilon β X f)
    (η : Set.Iio tailEpsilon → Bool) : Prop :=
  ∃ e : ∀ t, ((Tr.C tailEpsilon le_rfl η).vertex t).carrier ≃[K.τ]
    ((Tr.R tailEpsilon le_rfl).vertex t).carrier,
    (∀ t, K.Strong (e t).toEmbedding) ∧
    (∀ t a, e t ((Tr.PC tailEpsilon le_rfl η).copy t a) = (Tr.PR tailEpsilon le_rfl).copy t a) ∧
    (∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : ((Tr.C tailEpsilon le_rfl η).vertex
      s).carrier),
      e s x = (Tr.b tailEpsilon le_rfl η).onFace s hs x) ∧
    ∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : ((Tr.C tailEpsilon le_rfl η).vertex s).carrier),
      e t ((Tr.C tailEpsilon le_rfl η).le hst x) = (Tr.R tailEpsilon le_rfl).le hst (e s x)

/-- The return isomorphism and transport (aec.tex 4710): over every pointed uniform `C` receiving
a pointed arrow `g` from `X`, the children `ch0` of `X` transport to children of `C` for the copy
`g(f)` of `f`. -/
def ReturnTransport (D : MinimalData K) (SD : StableDiagram K) (Q : Set (Finset (Fin n)))
    (μ : Cardinal.{u}) {α β : Type u} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (f : α → (X.vertex Finset.univ).carrier) (_ch0 : BranchChildren D SD Q μ β PX f) : Prop :=
  ∀ (C : GeometricSystem K n L) (PC : C.IsPointed D), C.UniformAt μ →
    ∀ g : GeometricArrow K X C, g.IsPointed PX PC →
      Nonempty (BranchChildren D SD Q μ β PC (fun a => g.onVertex Finset.univ (f a)))

/-- The plus-child boundary extension (aec.tex 4714): for a reference step `r : R → R'` of shape
`Q` and a boundary map `b : ∂C ≃ ∂R`, both children receive boundary maps onto `∂R'` extending
`b`, under which the two copies of the test have the same image. -/
def PlusBoundaryExt {D : MinimalData K} {SD : StableDiagram K} {Q : Set (Finset (Fin n))}
    {μ : Cardinal.{u}} {α β : Type u} {C : GeometricSystem K n L} {PC : C.IsPointed D}
    {f : α → (C.vertex Finset.univ).carrier} (ch : BranchChildren D SD Q μ β PC f) : Prop :=
  ∀ (R R' : GeometricSystem K n L) (PR : R.IsPointed D) (PR' : R'.IsPointed D),
    R.UniformAt μ → R'.UniformAt μ →
    ∀ r : GeometricArrow K R R', r.IsPointed PR PR' → r.IsStepOfShape Q μ →
    ∀ b : PrescribedBoundaryIso K C R, b.IsPointed PC PR →
    ∃ b' : ∀ c, PrescribedBoundaryIso K (ch.child c) R',
      (∀ c, (b' c).IsPointed (ch.P c) PR') ∧
      (∀ c (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (C.vertex s).carrier),
        (b' c).onFace s hs ((ch.inc c).onVertex s x) = r.onVertex s (b.onFace s hs x)) ∧
      ∀ j, (b' false).onFace _ (ch.testFace j).property (ch.test false j) =
        (b' true).onFace _ (ch.testFace j).property (ch.test true j)

/-- Unions of chains at the level (aec.tex 4716 "take unions along each branch and in the
reference chain. The lower-dimensional working scheme has the chain and common-upper-bound
properties, and these unions have size µ"): a coherent well-ordered chain of fewer than `μ`
pointed uniform systems has a pointed uniform union. -/
def ChainUnionAt (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) :
    Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I], #I < μ →
    ∀ (Z : I → GeometricSystem K n L) (PZ : ∀ i, (Z i).IsPointed D),
      (∀ i, (Z i).UniformAt μ) →
      ∀ inc : ∀ i j : I, i ≤ j → GeometricArrow K (Z i) (Z j),
        (∀ i j h, (inc i j h).IsPointed (PZ i) (PZ j)) →
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) t x, (inc j k hjk).onVertex t
          ((inc i j hij).onVertex t x) = (inc i k (hij.trans hjk)).onVertex t x) →
        ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D) (_ : U.UniformAt μ)
          (g : ∀ i, GeometricArrow K (Z i) U),
          (∀ i, (g i).IsPointed (PZ i) PU) ∧
          (∀ i j (h : i ≤ j) t x, (g j).onVertex t ((inc i j h).onVertex t x) =
            (g i).onVertex t x) ∧
          ∀ t (y : (U.vertex t).carrier), ∃ i x, (g i).onVertex t x = y

end
end AEC
