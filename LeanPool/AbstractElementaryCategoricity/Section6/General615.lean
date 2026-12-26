/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary
public import LeanPool.AbstractElementaryCategoricity.Section7.ClosureLevelT
public import LeanPool.AbstractElementaryCategoricity.Section6.FreshStripAbstract
public import LeanPool.AbstractElementaryCategoricity.Section6.FreshStripGeneral
public import LeanPool.AbstractElementaryCategoricity.Section5.PresentationClause
public import LeanPool.AbstractElementaryCategoricity.Section5.PaddedOrder
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPlacedTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralCompactPlacement

/-!
# Proposition 6.15 for a presentation `G` of a working scheme (`fid_67_general_package`)

Paper, Proposition 6.15 (aec.tex 2761): "Let C already satisfy the working package. In addition to
its
fixed template F, one may use a presentation G with the following properties: it has a fixed set of
finite-support labels; every presentation G(J) used below, for an order of size µ, is an object of
C at
level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural, including
in the
order enlargements and padded orders used. Assume also that these labels represent every element of
G(J).
Require µ to exceed the cardinality of the label set of G and to be closed under the bounds below
with
that cardinal included in their fixed input data. Put A = G(J). Insert into J a fresh convex strip
of
size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting
object by
A⁺. Then every same-level extension of A embeds into A⁺ over A. In particular this applies to G = F
and
to well-ordered presentations."

Definition 5.2(2) (aec.tex 2096-2111): "For every well-order I of eligible cardinality µ, F(I) is an
object of C_µ. Its elements are represented by labels applied to finite increasing lists from I;
equality,
the symbols of the system structure, and the specified maps are evaluated from the labels and the
finite
order and equality patterns. Substitution of positions along an order embedding induces an arrow,
including
when the source and target levels differ. Every object at a level is isomorphic to a well-ordered
presentation."  Definition 5.2(3): "On term lists diagrams are natural: they depend only on labels
and the
order and equality pattern of all positions used, including in comparisons between eligible levels."

`PresentationData W fs μ hμ Adm` packages these hypotheses for `G = W.template` at one eligible
level `μ`. It
has the *shape* of the existential in `HasTermPresentations.present` (`pres`, `e`, edge
compatibility,
arrows) but for every order of size `μ`, not only well-orders; `HasPresentations W F` does not match
exactly (vertexwise language equivalence without edges; arrows only for well-orders) and is not
reused.
-/

@[expose] public section

universe u

open Cardinal FirstOrder

namespace AEC.General

noncomputable section

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The hypotheses of Proposition 6.15 on the presentation `G = W.template` at level `μ`, for
  orders of
size `μ`: (a) `G(J)` is an object of `C` at level `μ` (`pres`, `e`, `e_edge`); (b) order embeddings
give
`C`-arrows (`arrow`); (c) the labels `fs.Lab` represent every element is `fs.realize_surjective`;
(d) the diagrams of term lists are natural (`natural`): they are unchanged when the positions used
are
moved along an order embedding of the set of positions used. -/
structure PresentationData (W : WorkingScheme K S) (fs : W.template.FiniteSupport)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (Adm : ∀ (J : Type u) [LinearOrder J], Prop) where
  /-- The orders used are closed under same-size enlargement: an order of the same cardinality
  containing an order at which `G` is an object is again one (the enlargements `J*`, the order
  amalgams,
  the tower stages, `J⁺ ⊇ J` and `S ∪ V ⊇ V` of the proof of Proposition 6.15). -/
  adm_mono : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J], Adm I → (I ↪o J) → #J = #I → Adm J
  /-- The scheme object presented by an admissible order of the chosen cardinality. -/
  pres : ∀ (I : Type u) [LinearOrder I] [Nonempty I] [Fact (Adm I)], #I = μ → W.Object μ hμ
  /-- The isomorphisms on vertices identifying the template with that presented object. -/
  e : ∀ (I : Type u) [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) (v : S.Vertex),
    ((W.template.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ (pres I hI)).obj v).carrier
  e_edge : ∀ (I : Type u) [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) {i j : S.Vertex}
    (h : S.specified i j) (x : ((W.template.present I).obj i).carrier),
    (W.asSystem hμ (pres I hI)).edge h (e I hI i x) =
      e I hI j ((W.template.present I).edge h x)
  arrow : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    [Fact (Adm I)] [Fact (Adm J)] (f : I ↪o J) (hI : #I = μ) (hJ : #J = μ),
    ∃ arr : SystemArrow K S (W.asSystem hμ (pres I hI)) (W.asSystem hμ (pres J hJ)),
      W.permitted (X := pres I hI) (Y := pres J hJ) arr ∧
      ∀ v x, arr.onVertex v (e I hI v x) = e J hJ v ((W.template.onOrder f).onVertex v x)
  natural : ∀ (J J' : Type u) [LinearOrder J] [LinearOrder J'] [Nonempty J] [Nonempty J']
    [Fact (Adm J)] [Fact (Adm J')] (hJ : #J = μ) (hJ' : #J' = μ) {α : Type u} (_hα : #α < μ)
      (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) J) (U : Set J)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J'),
    W.DiagramEq (X := pres J hJ) (Y := pres J' hJ')
      (fun i => ⟨v i, e J hJ (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, e J' hJ' (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩)

/-- **A single presentation `G` across the eligible levels** (Proposition 6.15 with Definition
  5.2(3)).
Paper, Proposition 6.15 (aec.tex 2761): "one may use a presentation G with the following
properties: it has a
fixed set of finite-support labels; every presentation G(J) used below, for an order of size µ, is
an object of
C at level µ; order embeddings give C-arrows; and the diagrams of its term lists are natural".
Definition 5.2(3)
(aec.tex 2387): "On term lists diagrams are natural: they depend only on labels and the order and
equality
pattern of all positions used, including in comparisons between eligible levels." A permitted
layout is "a
natural layout covered by Proposition 6.3" (aec.tex 4818), and Proposition 6.3's bound "is
independent of the
eligible level" (aec.tex 2606), so `G` is one presentation at every eligible level, with arrows and
naturality
also between levels, exactly as `F` in `HasTermPresentations`. `atLevel` is its restriction to one
level.

`adm_padded`: padded orders are among the orders used. Paper, Proposition 6.15 (aec.tex 2761): "the
diagrams
of its term lists are natural, including in the order enlargements and padded orders used"; Lemma
12.5 proof
(aec.tex 4814), as in Proposition 4.8: "Diagrams on any particular set-sized query can be evaluated
in a
sufficiently large eligible padded presentation". For `F` (`Adm = IsPadded`) it is trivial. -/
structure NaturalPresentation (W : WorkingScheme K S) (fs : W.template.FiniteSupport)
    (Adm : ∀ (J : Type u) [LinearOrder J], Prop) where
  adm_mono : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J], Adm I → (I ↪o J) → #J = #I → Adm J
  adm_padded : ∀ (J : Type u) [LinearOrder J], IsPadded J → Adm J
  /-- The assignment of a presented scheme object to an order at an eligible level. -/
  pres : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)], #I = μ → W.Object μ hμ
  /-- The vertexwise identifications of the template with the naturally presented system. -/
  e : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ) (v : S.Vertex),
    ((W.template.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ (pres hμ I hI)).obj v).carrier
  e_edge : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ) {i j : S.Vertex}
    (h : S.specified i j) (x : ((W.template.present I).obj i).carrier),
    (W.asSystem hμ (pres hμ I hI)).edge h (e hμ I hI i x) =
      e hμ I hI j ((W.template.present I).edge h x)
  arrow : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    [Fact (Adm I)] [Fact (Adm J)] (f : I ↪o J) (hI : #I = μ) (hJ : #J = ν),
    ∃ arr : SystemArrow K S (W.asSystem hμ (pres hμ I hI)) (W.asSystem hν (pres hν J hJ)),
      W.permitted (X := pres hμ I hI) (Y := pres hν J hJ) arr ∧
      ∀ v x, arr.onVertex v (e hμ I hI v x) = e hν J hJ v ((W.template.onOrder f).onVertex v x)
  natural : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (J J' : Type u) [LinearOrder J] [LinearOrder J'] [Nonempty J] [Nonempty J']
    [Fact (Adm J)] [Fact (Adm J')] (hJ : #J = μ) (hJ' : #J' = ν) {α : Type u} (_hαμ : #α < μ)
    (_hαν : #α < ν) (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) J) (U : Set J)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J'),
    W.DiagramEq (X := pres hμ J hJ) (Y := pres hν J' hJ')
      (fun i => ⟨v i, e hμ J hJ (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, e hν J' hJ' (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩)

/-- The restriction of a cross-level natural presentation to one eligible level. -/
def NaturalPresentation.atLevel {W : WorkingScheme K S} {fs : W.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} (N : NaturalPresentation W fs Adm)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) : PresentationData W fs μ hμ Adm where
  adm_mono := N.adm_mono
  pres I _ _ _ hI := N.pres hμ I hI
  e I _ _ _ hI v := N.e hμ I hI v
  e_edge I _ _ _ hI _ _ h x := N.e_edge hμ I hI h x
  arrow I J _ _ _ _ _ _ f hI hJ := N.arrow hμ hμ I J f hI hJ
  natural J J' _ _ _ _ _ _ hJ hJ' _ hα v t U hU ρ := N.natural hμ hμ J J' hJ hJ' hα hα v t U hU ρ

variable {W : WorkingScheme K S} {fs : W.template.FiniteSupport} {μ : Cardinal.{u}}
  {hμ : μ ∈ W.eligible} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}

/-! ## Natural diagrams of term lists over arbitrary orders (Proposition 6.3)

Proposition 4.8, which Proposition 6.3 ports (aec.tex 2606), compares lists of terms over orders of
any
size: "Diagrams on any particular set-sized query can be evaluated in a sufficiently large eligible
padded
presentation, as in Proposition 4.8" (aec.tex 4814). For a natural presentation `N` the diagram of
a list of
terms over an order `I` is computed in `N(M)` for any admissible `M ⊇ I` of eligible size above the
length of
the list; by `N.natural` it does not depend on `M` (`natDiag_transfer`), and such `M` exist by
`adm_padded`
(append a well-order, `exists_ext`). The labels are tagged with their vertex (`SigLab`). -/

/-- The finite-support labels of `fs` over all vertices; a label carries its vertex. -/
abbrev SigLab (fs : W.template.FiniteSupport) : Type u := Σ v : S.Vertex, fs.Lab v

/-- The arity of a vertex-tagged label. -/
abbrev sigArity (fs : W.template.FiniteSupport) : SigLab fs → ℕ := fun l => fs.arity l.1 l.2

/-- A term over the vertex-tagged labels, read at its vertex. -/
def sigTerm {I : Type u} [LinearOrder I] (t : SupportTerm (SigLab fs) (sigArity fs) I) :
    SupportTerm (fs.Lab t.label.1) (fs.arity t.label.1) I :=
  ⟨t.label.2, t.pos, t.increasing⟩

/-- A bound on the label sets of `fs` (finitely many vertices). -/
def labelSup (fs : W.template.FiniteSupport) : Cardinal.{u} := ⨆ v, #(fs.Lab v)

namespace NaturalPresentation

variable (N : NaturalPresentation W fs Adm)

/-- The occurrence of `N(M)` named by a vertex-tagged term over `M`. -/
def occ {κ : Cardinal.{u}} (hκ : κ ∈ W.eligible) (M : Type u) [LinearOrder M] [Nonempty M]
    [Fact (Adm M)] (hM : #M = κ) (t : SupportTerm (SigLab fs) (sigArity fs) M) :
    Occurrence K S (W.asSystem hκ (N.pres hκ M hM)) :=
  ⟨t.label.1, N.e hκ M hM t.label.1 (fs.realize t.label.1 (sigTerm t))⟩

/-- **Natural diagram equality of two lists of terms** over arbitrary orders `I`, `I'`: in every
  pair of
admissible presentations `N(M)`, `N(M')` of eligible sizes above the length of the lists, into
which the
orders embed, the two realized lists have the same diagram (aec.tex 4814, Definition 4.4). -/
def NatDiag {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I') : Prop :=
  ∀ {κ κ' : Cardinal.{u}} (hκ : κ ∈ W.eligible) (hκ' : κ' ∈ W.eligible) (M M' : Type u)
    [LinearOrder M] [LinearOrder M'] [Nonempty M] [Nonempty M'] [Fact (Adm M)] [Fact (Adm M')]
    (hM : #M = κ) (hM' : #M' = κ'), #γ < κ → #γ < κ' → ∀ (e : I ↪o M) (e' : I' ↪o M'),
      W.DiagramEq (X := N.pres hκ M hM) (Y := N.pres hκ' M' hM')
        (fun a => N.occ hκ M hM (SupportTerm.along e (t a)))
        (fun a => N.occ hκ' M' hM' (SupportTerm.along e' (s a)))

include N in
/-- **Admissible extensions exist** (`adm_padded`; Lemma 5.4 proof, aec.tex 2164: "Append a
  well-order of
sufficiently large eligible cardinality to make the amalgam padded"). -/
theorem exists_ext (I : Type u) [LinearOrder I] (κ₀ : Cardinal.{u}) :
    ∃ (κ : Cardinal.{u}) (_hκ : κ ∈ W.eligible) (M : Type u) (_ : LinearOrder M) (_ : Nonempty M)
      (_ : Fact (Adm M)) (_hM : #M = κ) (_e : I ↪o M), κ₀ < κ := by
  classical
  obtain ⟨κ, hκ, hκel⟩ := W.eligible_unbounded (max (max #I ℵ₀) (Order.succ κ₀))
  have hinf : ℵ₀ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hIκ : #I ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have : Nonempty κ.ord.ToType := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_ord_toType]; exact (aleph0_pos.trans_le hinf).ne')
  let M : Type u := I ⊕ₗ κ.ord.ToType
  have : Nonempty M := ⟨toLex (Sum.inr (Classical.arbitrary _))⟩
  have hM : #M = κ := by
    change #(I ⊕ κ.ord.ToType) = κ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact Cardinal.add_eq_right hinf hIκ
  let inr : κ.ord.ToType ↪o M := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inr x))
    (fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h)
  let inl : I ↪o M := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)
  have hpad : IsPadded M := ⟨⟨inr '' Set.univ, by
      rw [Cardinal.mk_image_eq inr.injective, Cardinal.mk_univ, Cardinal.mk_ord_toType, hM],
    wellFounded_image_orderEmbed inr (subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt))⟩⟩
  exact ⟨κ, hκel, M, inferInstance, inferInstance, ⟨N.adm_padded M hpad⟩, hM, inl,
    (Order.lt_succ κ₀).trans_le ((le_max_right _ _).trans hκ)⟩

/-- **Independence of the presentation used** (Definition 4.4, from `N.natural`): a list of terms
  over `I`
has the same diagram in any two admissible presentations into which `I` embeds. -/
theorem natDiag_transfer {I : Type u} [LinearOrder I] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I) {κ κ₂ : Cardinal.{u}} (hκ : κ ∈ W.eligible)
    (hκ₂ : κ₂ ∈ W.eligible) (M M₂ : Type u) [LinearOrder M] [LinearOrder M₂] [Nonempty M]
    [Nonempty M₂] [Fact (Adm M)] [Fact (Adm M₂)] (hM : #M = κ) (hM₂ : #M₂ = κ₂)
    (hγ : #γ < κ) (hγ₂ : #γ < κ₂) (e : I ↪o M) (e₂ : I ↪o M₂) :
    W.DiagramEq (X := N.pres hκ M hM) (Y := N.pres hκ₂ M₂ hM₂)
      (fun a => N.occ hκ M hM (SupportTerm.along e (t a)))
      (fun a => N.occ hκ₂ M₂ hM₂ (SupportTerm.along e₂ (t a))) := by
  classical
  let ρ : ↥(Set.range e) ↪o M₂ :=
    (OrderEmbedding.orderIso (f := e)).symm.toOrderEmbedding.trans e₂
  have hρ : ∀ x : I, ρ ⟨e x, Set.mem_range_self x⟩ = e₂ x := by
    intro x
    change e₂ ((OrderEmbedding.orderIso (f := e)).symm ⟨e x, Set.mem_range_self x⟩) = e₂ x
    congr 1
    rw [OrderIso.symm_apply_eq, OrderEmbedding.orderIso_apply]
  have h := N.natural hκ hκ₂ M M₂ hM hM₂ hγ hγ₂ (fun a => (t a).label.1)
    (fun a => sigTerm (SupportTerm.along e (t a))) (Set.range e)
    (fun a k => Set.mem_range_self _) ρ
  have heq : ∀ a, (⟨(sigTerm (SupportTerm.along e (t a))).label,
      fun k => ρ ⟨(sigTerm (SupportTerm.along e (t a))).pos k, Set.mem_range_self _⟩,
      ρ.strictMono.comp ((sigTerm (SupportTerm.along e (t a))).increasing.codRestrict
        (fun k => Set.mem_range_self _))⟩ : SupportTerm (fs.Lab (t a).label.1)
          (fs.arity (t a).label.1) M₂) = sigTerm (SupportTerm.along e₂ (t a)) :=
    fun a => SupportTerm.ext_of_label_eq rfl fun k => hρ _
  simp only [heq] at h
  exact h

theorem natDiag_along {X X' I I' : Type u} [LinearOrder X] [LinearOrder X'] [LinearOrder I]
    [LinearOrder I'] {γ : Type u} (t : γ → SupportTerm (SigLab fs) (sigArity fs) X)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) X') (e : X ↪o I) (e' : X' ↪o I')
    (h : N.NatDiag t s) :
    N.NatDiag (fun a => SupportTerm.along e (t a)) (fun a => SupportTerm.along e' (s a)) := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 f f'
  exact h hκ hκ' M M' hM hM' h1 h2 (e.trans f) (e'.trans f')

theorem natDiag_of_along {X X' I I' : Type u} [LinearOrder X] [LinearOrder X'] [LinearOrder I]
    [LinearOrder I'] {γ : Type u} (t : γ → SupportTerm (SigLab fs) (sigArity fs) X)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) X') (e : X ↪o I) (e' : X' ↪o I')
    (h : N.NatDiag (fun a => SupportTerm.along e (t a)) (fun a => SupportTerm.along e' (s a))) :
    N.NatDiag t s := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 f f'
  obtain ⟨κ₂, hκ₂, M₂, _, _, _, hM₂, g, hlt⟩ := N.exists_ext I #γ
  obtain ⟨κ₂', hκ₂', M₂', _, _, _, hM₂', g', hlt'⟩ := N.exists_ext I' #γ
  have H := h hκ₂ hκ₂' M₂ M₂' hM₂ hM₂' hlt hlt' g g'
  have T1 := N.natDiag_transfer t hκ hκ₂ M M₂ hM hM₂ h1 hlt f (e.trans g)
  have T2 := N.natDiag_transfer s hκ₂' hκ' M₂' M' hM₂' hM' hlt' h2 (e'.trans g') f'
  exact W.diagram_trans _ _ _ _ _ _ T1 (W.diagram_trans _ _ _ _ _ _ H T2)

theorem natDiag_reindex {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ γ' : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I') (ι : γ' → γ) (h : N.NatDiag t s) :
    N.NatDiag (fun c => t (ι c)) (fun c => s (ι c)) := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 f f'
  obtain ⟨ρ, hρ, M₂, _, _, _, hM₂, g, hlt⟩ := N.exists_ext (I ⊕ₗ I') (max #γ #γ')
  let inl : I ↪o I ⊕ₗ I' := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)
  let inr : I' ↪o I ⊕ₗ I' := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inr x))
    (fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h)
  have hγ : #γ < ρ := (le_max_left _ _).trans_lt hlt
  have hγ' : #γ' < ρ := (le_max_right _ _).trans_lt hlt
  have H := h hρ hρ M₂ M₂ hM₂ hM₂ hγ hγ (inl.trans g) (inr.trans g)
  obtain ⟨φ, hφ, hy⟩ := (W.diagram_iso _ _ _ _ hγ).1 H
  have H' := (W.diagram_iso (N.pres hρ M₂ hM₂) (N.pres hρ M₂ hM₂)
    (fun c => N.occ hρ M₂ hM₂ (SupportTerm.along (inl.trans g) (t (ι c))))
    (fun c => N.occ hρ M₂ hM₂ (SupportTerm.along (inr.trans g) (s (ι c)))) hγ').2
    ⟨φ, hφ, fun c => hy (ι c)⟩
  have T1 := N.natDiag_transfer (fun c => t (ι c)) hκ hρ M M₂ hM hM₂ h1 hγ' f (inl.trans g)
  have T2 := N.natDiag_transfer (fun c => s (ι c)) hρ hκ' M₂ M' hM₂ hM' hγ' h2 (inr.trans g) f'
  exact W.diagram_trans _ _ _ _ _ _ T1 (W.diagram_trans _ _ _ _ _ _ H' T2)

/-- The natural diagram relation of `N`, in the form used by the Proposition 4.8 argument. -/
def natRel : NatRel (SigLab fs) (sigArity fs) where
  R := fun t s => N.NatDiag t s
  of_along := fun t s e e' h => N.natDiag_of_along t s e e' h
  along := fun t s e e' h => N.natDiag_along t s e e' h
  reindex := fun t s ι h => N.natDiag_reindex t s ι h


theorem natDiag_refl {I : Type u} [LinearOrder I] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I) : N.NatDiag t t := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 f f'
  exact N.natDiag_transfer t hκ hκ' M M' hM hM' h1 h2 f f'

theorem natDiag_symm {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I') (h : N.NatDiag t s) : N.NatDiag s t := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 f f'
  exact W.diagram_symm _ _ _ _ (h hκ' hκ M' M hM' hM h2 h1 f' f)

theorem natDiag_trans {I I' I'' : Type u} [LinearOrder I] [LinearOrder I'] [LinearOrder I'']
    {γ : Type u} (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I')
    (r : γ → SupportTerm (SigLab fs) (sigArity fs) I'') (h₁ : N.NatDiag t s)
    (h₂ : N.NatDiag s r) : N.NatDiag t r := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 f f'
  obtain ⟨κ₂, hκ₂, M₂, _, _, _, hM₂, g, hlt⟩ := N.exists_ext I' #γ
  exact W.diagram_trans _ _ _ _ _ _ (h₁ hκ hκ₂ M M₂ hM hM₂ h1 hlt f g)
    (h₂ hκ₂ hκ' M₂ M' hM₂ hM' hlt h2 g f')

/-- Natural diagrams depend only on the labels and the order pattern of all positions used
(Definition 5.2(3), aec.tex 2387). -/
theorem natDiag_pattern {I₁ I₂ : Type u} [LinearOrder I₁] [LinearOrder I₂] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I₁)
    (t' : γ → SupportTerm (SigLab fs) (sigArity fs) I₂)
    (hlab : ∀ c, (t c).label = (t' c).label)
    (hpat : ∀ c d k l (hk : k < sigArity fs (t c).label) (hl : l < sigArity fs (t d).label)
      (hk' : k < sigArity fs (t' c).label) (hl' : l < sigArity fs (t' d).label),
      (t c).pos ⟨k, hk⟩ < (t d).pos ⟨l, hl⟩ ↔ (t' c).pos ⟨k, hk'⟩ < (t' d).pos ⟨l, hl'⟩) :
    N.NatDiag t t' := by
  classical
  have hex : ∀ x : ↥(tupleSupport t), ∃ c, ∃ k : Fin (sigArity fs (t c).label),
      (t c).pos k = x.val := by
    rintro ⟨x, hx⟩
    obtain ⟨c, k, hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨c, k, hk⟩
  choose cc kk hck using hex
  let g₀ : ↥(tupleSupport t) → I₂ := fun x =>
    (t' (cc x)).pos (Fin.cast (congrArg (sigArity fs) (hlab (cc x))) (kk x))
  have hg₀ : StrictMono g₀ := by
    intro x y hxy
    have h : (t (cc x)).pos (kk x) < (t (cc y)).pos (kk y) := by
      rw [hck x, hck y]; exact hxy
    exact (hpat (cc x) (cc y) (kk x) (kk y) (kk x).isLt (kk y).isLt
      (by rw [← hlab]; exact (kk x).isLt) (by rw [← hlab]; exact (kk y).isLt)).mp h
  have hg₀val : ∀ c (k : Fin (sigArity fs (t c).label)),
      g₀ ⟨(t c).pos k, termSupport_subset_tupleSupport t c (Set.mem_range_self k)⟩ =
        (t' c).pos (Fin.cast (congrArg (sigArity fs) (hlab c)) k) := by
    intro c k
    set x : ↥(tupleSupport t) :=
      ⟨(t c).pos k, termSupport_subset_tupleSupport t c (Set.mem_range_self k)⟩ with hx
    have h : (t (cc x)).pos (kk x) = (t c).pos k := hck x
    have h1 := hpat (cc x) c (kk x) k (kk x).isLt k.isLt
      (by rw [← hlab]; exact (kk x).isLt) (by rw [← hlab]; exact k.isLt)
    have h2 := hpat c (cc x) k (kk x) k.isLt (kk x).isLt
      (by rw [← hlab]; exact k.isLt) (by rw [← hlab]; exact (kk x).isLt)
    refine le_antisymm (not_lt.mp fun hlt => ?_) (not_lt.mp fun hlt => ?_)
    · exact absurd (h2.mpr hlt) (by rw [h]; exact lt_irrefl _)
    · exact absurd (h1.mpr hlt) (by rw [h]; exact lt_irrefl _)
  obtain ⟨L₀, linL₀, F, H, hFH⟩ := exists_linearOrder_amalgam
    (OrderEmbedding.subtype (· ∈ tupleSupport t)) (OrderEmbedding.ofStrictMono g₀ hg₀)
  have key : ∀ c, SupportTerm.along F (t c) = SupportTerm.along H (t' c) := by
    intro c
    refine SupportTerm.ext_of_label_eq (hlab c) fun k => ?_
    have h := hFH ⟨(t c).pos k, termSupport_subset_tupleSupport t c (Set.mem_range_self k)⟩
    simp only [OrderEmbedding.coe_ofStrictMono] at h
    rw [hg₀val c k] at h
    exact h
  have H0 : N.NatDiag (fun c => SupportTerm.along F (t c)) (fun c =>
    SupportTerm.along H (t' c)) := by
    simp only [key]
    exact N.natDiag_refl _
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 f f'
  exact N.natDiag_of_along t t' F H H0 hκ hκ' M M' hM hM' h1 h2 f f'

/-- The cut of a position `p` of a well-order over a set `S`: the least point `m` of `S` above `p`,
  tagged
`inl` when `p = m` and `inr` when `p < m`; `none` when `p` lies above all of `S`. In a well-order
this
determines all comparisons of `p` with `S` (`wellOrderCut_cmp`). -/
noncomputable def wellOrderCut {W' : Type u} [LinearOrder W'] [WellFoundedLT W'] (S : Set W')
    (p : W') :
    Option (↥S ⊕ ↥S) :=
  open Classical in
  if h : ∃ s ∈ S, p ≤ s then
    if p = wellFounded_lt.min {s | s ∈ S ∧ p ≤ s} (let ⟨s, hs, hps⟩ := h; ⟨s, hs, hps⟩) then
      some (Sum.inl ⟨_, (wellFounded_lt.min_mem {s | s ∈ S ∧ p ≤ s}
        (let ⟨s, hs, hps⟩ := h; ⟨s, hs, hps⟩)).1⟩)
    else
      some (Sum.inr ⟨_, (wellFounded_lt.min_mem {s | s ∈ S ∧ p ≤ s}
        (let ⟨s, hs, hps⟩ := h; ⟨s, hs, hps⟩)).1⟩)
  else none

theorem wellOrderCut_spec {W' : Type u} [LinearOrder W'] [WellFoundedLT W'] (S : Set W') (p : W') :
    (wellOrderCut S p = none ∧ ∀ s ∈ S, s < p) ∨
    (∃ m : ↥S, wellOrderCut S p = some (Sum.inl m) ∧ p = m) ∨
    (∃ m : ↥S, wellOrderCut S p = some (Sum.inr m) ∧ p < m ∧ ∀ s ∈ S, p ≤ s → (m : W') ≤ s) := by
  classical
  unfold wellOrderCut
  by_cases h : ∃ s ∈ S, p ≤ s
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hne : ({s | s ∈ S ∧ p ≤ s} : Set W').Nonempty := let ⟨s, hs, hps⟩ := h; ⟨s, hs, hps⟩
    have hmem := wellFounded_lt.min_mem {s | s ∈ S ∧ p ≤ s} hne
    have hmin : ∀ s ∈ S, p ≤ s → wellFounded_lt.min {s | s ∈ S ∧ p ≤ s} hne ≤ s := fun s hs hps =>
      not_lt.mp (wellFounded_lt.not_lt_min {s | s ∈ S ∧ p ≤ s}
        (show s ∈ {s | s ∈ S ∧ p ≤ s} from ⟨hs, hps⟩))
    by_cases hp : p = wellFounded_lt.min {s | s ∈ S ∧ p ≤ s} hne
    · rw [ite_eq_left hp]
      exact Or.inr (Or.inl ⟨_, rfl, hp⟩)
    · rw [ite_eq_right hp]
      exact Or.inr (Or.inr ⟨_, rfl, lt_of_le_of_ne hmem.2 hp, hmin⟩)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine Or.inl ⟨rfl, fun s hs => ?_⟩
    exact lt_of_not_ge fun hps => h ⟨s, hs, hps⟩

/-- In a well-order, positions with the same cut over `S` compare in the same way with every point
  of
`S`. -/
theorem wellOrderCut_cmp {W' : Type u} [LinearOrder W'] [WellFoundedLT W'] (S : Set W') {p p' : W'}
    (h : wellOrderCut S p = wellOrderCut S p') {s : W'} (hs : s ∈ S) :
    (p < s ↔ p' < s) ∧ (s < p ↔ s < p') := by
  -- comparisons with `S` through an `inr` cut `m`
  have key : ∀ (q : W') (m : ↥S), q < m → (∀ s ∈ S, q ≤ s → (m : W') ≤ s) →
      (q < s ↔ (m : W') ≤ s) ∧ (s < q ↔ s < m) := by
    intro q m hqm hmin
    refine ⟨⟨fun hqs => hmin s hs hqs.le, fun hms => hqm.trans_le hms⟩,
      ⟨fun hsq => hsq.trans hqm, fun hsm => lt_of_not_ge fun hqs => ?_⟩⟩
    exact absurd (hmin s hs hqs) (not_le.mpr hsm)
  rcases wellOrderCut_spec S p with ⟨hp, hpS⟩ | ⟨m, hp, hpm⟩ | ⟨m, hp, hpm, hpmin⟩ <;>
  rcases wellOrderCut_spec S p' with ⟨hp', hpS'⟩ | ⟨m', hp', hpm'⟩ | ⟨m', hp', hpm', hpmin'⟩ <;>
  rw [hp, hp'] at h <;> simp only [reduceCtorEq, Option.some.injEq, Sum.inl.injEq,
    Sum.inr.injEq] at h
  · exact ⟨⟨fun h1 => absurd (hpS s hs) (not_lt.mpr h1.le),
      fun h1 => absurd (hpS' s hs) (not_lt.mpr h1.le)⟩, ⟨fun _ => hpS' s hs, fun _ => hpS s hs⟩⟩
  · subst h
    rw [hpm, hpm']
    exact ⟨Iff.rfl, Iff.rfl⟩
  · subst h
    rw [(key p m hpm hpmin).1, (key p' m hpm' hpmin').1, (key p m hpm hpmin).2,
      (key p' m hpm' hpmin').2]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Parameter patterns over a well-order** (first sentence of Lemma 6.1, aec.tex 2578, in the
  presentation
`N`): over a well-ordered index set a list of terms has at most `χ` order patterns over a fixed
list of at most
`χ` parameter terms, so among more than `χ` lists two have the same natural diagram over the
parameters
(`natDiag_pattern`, Definition 5.2(3): "On term lists diagrams are natural: they depend only on
labels and the
order and equality pattern of all positions used"). -/
theorem natDiag_param_count_wo {W' : Type u} [LinearOrder W'] [WellFoundedLT W']
    {χ σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσχ : σ ≤ χ) (hpow : χ ^ σ = χ)
    (hlab : #(SigLab fs) ≤ χ) {α ι Jx : Type u} (hα : #α ≤ σ) (hι : #ι ≤ χ)
    (P : ι → SupportTerm (SigLab fs) (sigArity fs) W')
    (x : Jx → α → SupportTerm (SigLab fs) (sigArity fs) W') (hJx : χ < #Jx) :
    ∃ j j', j ≠ j' ∧ N.NatDiag (Sum.elim (x j) P) (Sum.elim (x j') P) := by
  classical
  have hχinf : ℵ₀ ≤ χ := hσ.trans hσχ
  have hχ0 : χ ≠ 0 := (aleph0_pos.trans_le hχinf).ne'
  -- the parameter support has at most `χ` points
  set S : Set W' := tupleSupport P with hSdef
  have hS : #S ≤ χ := by
    refine mk_iUnion_le_sum_mk.trans ?_
    refine (sum_le_sum _ (fun _ => ℵ₀) fun i => (Set.finite_range _).mk_lt_aleph0.le).trans ?_
    rw [sum_const']
    exact (mul_le_mul' hι hχinf).trans (mul_eq_self hχinf).le
  have harrow : ∀ {β γ : Type u}, #β ≤ σ → #γ ≤ χ → #(β → γ) ≤ χ := by
    intro β γ hβ hγ
    rw [mk_arrow, lift_id, lift_id]
    calc #γ ^ #β ≤ χ ^ #β := power_le_power_right hγ
      _ ≤ χ ^ σ := power_le_power_left hχ0 hβ
      _ = χ := hpow
  have hαℕ : #(α × ℕ) ≤ σ := by
    simp only [mk_prod, lift_uzero, mk_nat, lift_aleph0]
    exact (mul_le_mul' hα hσ).trans (mul_eq_self hσ).le
  have hαℕ2 : #((α × ℕ) × (α × ℕ)) ≤ σ := by
    rw [mk_prod, lift_id]
    exact (mul_le_mul' hαℕ hαℕ).trans (mul_eq_self hσ).le
  have hcut : #(Option (↥S ⊕ ↥S)) ≤ χ := by
    simp only [mk_option, mk_sum, lift_id]
    calc #S + #S + 1 ≤ χ + χ + χ :=
          add_le_add (add_le_add hS hS) (one_le_aleph0.trans hχinf)
      _ = χ := by rw [add_eq_self hχinf, add_eq_self hχinf]
  have hset : #(Set ((α × ℕ) × (α × ℕ))) ≤ χ := by
    rw [mk_set]
    calc (2 : Cardinal.{u}) ^ #((α × ℕ) × (α × ℕ)) ≤ χ ^ #((α × ℕ) × (α × ℕ)) :=
          power_le_power_right ((by exact_mod_cast (Cardinal.natCast_lt_aleph0 (n :=
            2)).le : (2 : Cardinal.{u}) ≤ ℵ₀).trans hχinf)
      _ ≤ χ ^ σ := power_le_power_left hχ0 hαℕ2
      _ = χ := hpow
  -- the pattern code of a list over the parameters
  let C : Type u := (α → SigLab fs) × (α × ℕ → Option (↥S ⊕ ↥S)) × Set ((α × ℕ) × (α × ℕ))
  let code : (α → SupportTerm (SigLab fs) (sigArity fs) W') → C := fun y =>
    (fun a => (y a).label,
     fun q => if h : q.2 < sigArity fs (y q.1).label then wellOrderCut S ((y q.1).pos ⟨q.2, h⟩)
       else none,
     {r | ∃ h1 h2, (y r.1.1).pos ⟨r.1.2, h1⟩ < (y r.2.1).pos ⟨r.2.2, h2⟩})
  have hC : #C ≤ χ := by
    simp only [C, mk_prod, lift_id]
    calc #(α → SigLab fs) * (#(α × ℕ → Option (↥S ⊕ ↥S)) * #(Set ((α × ℕ) × (α × ℕ))))
        ≤ χ * (χ * χ) := mul_le_mul' (harrow hα hlab) (mul_le_mul' (harrow hαℕ hcut) hset)
      _ = χ := by rw [mul_eq_self hχinf, mul_eq_self hχinf]
  -- more than `χ` lists: two have the same code
  obtain ⟨j, j', hne, hcode⟩ : ∃ j j', j ≠ j' ∧ code (x j) = code (x j') := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (fun j => code (x j)) := fun j j' h => by
      by_contra hjj; exact hcon j j' hjj h
    exact absurd ((mk_le_of_injective hinj).trans hC) (not_le.mpr hJx)
  have hlab' : ∀ a, (x j a).label = (x j' a).label := fun a => congrFun (congrArg Prod.fst hcode) a
  refine ⟨j, j', hne, N.natDiag_pattern _ _ (fun c => ?_) ?_⟩
  · rcases c with a | i
    · exact hlab' a
    · rfl
  · intro c d k l hk hl hk' hl'
    have hmem : ∀ i (l : Fin (sigArity fs (P i).label)), (P i).pos l ∈ S := fun i l =>
      termSupport_subset_tupleSupport P i (Set.mem_range_self l)
    have hcutEq : ∀ a k (hk : k < sigArity fs (x j a).label) (hk' : k < sigArity fs (x j' a).label),
        wellOrderCut S ((x j a).pos ⟨k, hk⟩) = wellOrderCut S ((x j' a).pos ⟨k, hk'⟩) := by
      intro a k hk hk'
      have h2 := congrFun (congrArg (fun c : C => c.2.1) hcode) (a, k)
      simp only [code, hk, hk', ↓reduceDIte] at h2
      exact h2
    rcases c with a | i <;> rcases d with b | i'
    · have h3 := congrArg (fun c : C => ((a, k), (b, l)) ∈ c.2.2) hcode
      simp only [code, Set.mem_ofPred_eq, eq_iff_iff] at h3
      exact ⟨fun h => let ⟨_, _, h'⟩ := h3.mp ⟨hk, hl, h⟩; h',
        fun h => let ⟨_, _, h'⟩ := h3.mpr ⟨hk', hl', h⟩; h'⟩
    · exact (wellOrderCut_cmp S (hcutEq a k hk hk') (hmem i' _)).1
    · exact (wellOrderCut_cmp S (hcutEq b l hl hl') (hmem i _)).2
    · exact Iff.rfl

/-- **Lemma 6.1, first sentence, for `N`** (aec.tex 2578): "If `χ > b + σ` and `χ^σ = χ`, then, at
  every
sufficiently closed level greater than `χ`, there are at most `χ` diagrams of `σ`-tuples over a
fixed
parameter tuple of length at most `χ`." Stated as the pigeonhole form used in Lemma 4.6: among more
than `χ`
`σ`-tuples of an object `N(M)` of level `κ > χ`, two have the same diagram over the parameters. The
object is
identified with a well-ordered presentation ("Consequently all objects at any one eligible level are
isomorphic", Definition 5.2) and `natDiag_param_count_wo` applies there. -/
theorem param_count {κ : Cardinal.{u}} (hκ : κ ∈ W.eligible) (M : Type u) [LinearOrder M]
    [Nonempty M] [Fact (Adm M)] (hM : #M = κ)
    {χ σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσχ : σ ≤ χ) (hpow : χ ^ σ = χ)
    (hlab : #(SigLab fs) ≤ χ) (hχκ : χ < κ) {α ι Jx : Type u} (hα : #α ≤ σ) (hι : #ι ≤ χ)
    (P : ι → Occurrence K S (W.asSystem hκ (N.pres hκ M hM)))
    (x : Jx → α → Occurrence K S (W.asSystem hκ (N.pres hκ M hM))) (hJx : χ < #Jx) :
    ∃ j j', j ≠ j' ∧ W.DiagramEq (X := N.pres hκ M hM) (Y := N.pres hκ M hM)
      (Sum.elim (x j) P) (Sum.elim (x j') P) := by
  classical
  have hχinf : ℵ₀ ≤ χ := hσ.trans hσχ
  have hκinf : ℵ₀ ≤ κ := hχinf.trans hχκ.le
  -- the well-ordered presentation at level `κ`
  let W0 : Type u := κ.ord.ToType
  have : Nonempty W0 := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_ord_toType]; exact (aleph0_pos.trans_le hκinf).ne')
  have hW0 : #W0 = κ := Cardinal.mk_ord_toType κ
  have hpad : IsPadded W0 := ⟨⟨Set.univ, by rw [Cardinal.mk_univ],
    subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩
  have : Fact (Adm W0) := ⟨N.adm_padded W0 hpad⟩
  -- "Consequently all objects at any one eligible level are isomorphic" (Definition 5.2)
  have h0 : #PEmpty.{u + 1} < κ := by
    rw [Cardinal.mk_eq_zero]; exact aleph0_pos.trans_le hκinf
  obtain ⟨θ, hθ, -⟩ := (W.diagram_iso (N.pres hκ M hM) (N.pres hκ W0 hW0) _ _ h0).1
    (W.diagram_empty (N.pres hκ M hM) (N.pres hκ W0 hW0))
  -- terms over `W0` representing the images under `θ`
  choose T hT using fun o : Occurrence K S (W.asSystem hκ (N.pres hκ M hM)) =>
    fs.realize_surjective (I := W0) o.1 ((N.e hκ W0 hW0 o.1).symm (θ.onVertex o.1 o.2))
  let rep : Occurrence K S (W.asSystem hκ (N.pres hκ M hM)) →
      SupportTerm (SigLab fs) (sigArity fs) W0 :=
    fun o => ⟨⟨o.1, (T o).label⟩, (T o).pos, (T o).increasing⟩
  have hrep : ∀ o, N.occ hκ W0 hW0 (rep o) = ⟨o.1, θ.onVertex o.1 o.2⟩ := by
    intro o
    refine Sigma.ext rfl (heq_of_eq ?_)
    change N.e hκ W0 hW0 o.1 (fs.realize o.1 (T o)) = θ.onVertex o.1 o.2
    rw [hT o]
    exact (N.e hκ W0 hW0 o.1).apply_symm_apply _
  obtain ⟨j, j', hne, hD⟩ := N.natDiag_param_count_wo hσ hσχ hpow hlab hα hι (fun i => rep (P i))
    (fun j a => rep (x j a)) hJx
  have hlen : #(α ⊕ ι) < κ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hα.trans hσχ) hι).trans_lt ((add_eq_self hχinf).le.trans_lt hχκ)
  have H := hD hκ hκ W0 W0 hW0 hW0 hlen hlen (OrderIso.refl W0).toOrderEmbedding
    (OrderIso.refl W0).toOrderEmbedding
  have himg : ∀ j, (fun c => N.occ hκ W0 hW0 (SupportTerm.along (OrderIso.refl W0).toOrderEmbedding
      (Sum.elim (fun a => rep (x j a)) (fun i => rep (P i)) c))) =
      fun c => ⟨(Sum.elim (x j) P c).1,
        θ.onVertex (Sum.elim (x j) P c).1 (Sum.elim (x j) P c).2⟩ := by
    intro j
    funext c
    rw [SupportTerm.along_refl]
    rcases c with a | i
    · exact hrep (x j a)
    · exact hrep (P i)
  rw [himg j, himg j'] at H
  refine ⟨j, j', hne, ?_⟩
  have D1 := (W.diagram_iso (N.pres hκ M hM) (N.pres hκ W0 hW0) (Sum.elim (x j) P) _ hlen).2
    ⟨θ, hθ, fun c => rfl⟩
  have D3 := (W.diagram_iso (N.pres hκ M hM) (N.pres hκ W0 hW0) (Sum.elim (x j') P) _ hlen).2
    ⟨θ, hθ, fun c => rfl⟩
  exact W.diagram_trans _ _ _ _ _ _ D1 (W.diagram_trans _ _ _ _ _ _ H (W.diagram_symm _ _ _ _ D3))

/-- **The orbit argument of Lemma 4.6 for a scheme** (aec.tex 1826): if the block pairs of a joint
configuration repeat along the binary-tree order with dividers, the original and the modified
configurations
have the same natural diagram. The divider tuples are at most `χ` parameters; by `param_count`
(Lemma 6.1)
two branch tuples have the same diagram over them, and a divider between the two branches
identifies the
original and the modified diagrams. -/
theorem natDiag_of_repeatsAlong {I I' : Type u} [LinearOrder I] [LinearOrder I'] {α β : Type u}
    (t : α → SupportTerm (SigLab fs) (sigArity fs) I) (s : β →
      SupportTerm (SigLab fs) (sigArity fs) I)
    (t' : α → SupportTerm (SigLab fs) (sigArity fs) I')
    (s' : β → SupportTerm (SigLab fs) (sigArity fs) I')
    (hrep : RepeatsAlong t s t' s'
      (LexTree.Point (LexTree.chi #(SigLab fs) (#(α ⊕ β) ⊔ ℵ₀)))) :
    N.NatDiag (Sum.elim t s) (Sum.elim t' s') := by
  classical
  set σ : Cardinal.{u} := #(α ⊕ β) ⊔ ℵ₀ with hσdef
  set χ : Cardinal.{u} := LexTree.chi #(SigLab fs) σ with hχdef
  have hσ : ℵ₀ ≤ σ := le_sup_right
  have hpow : χ ^ σ = χ := LexTree.chi_pow _ σ hσ
  have hχinf : ℵ₀ ≤ χ := LexTree.aleph0_le_chi _ σ hσ
  have hσχ : σ ≤ χ := LexTree.sigma_le_chi _ σ
  have hlab : #(SigLab fs) ≤ χ := le_self_add.trans (LexTree.le_chi _ σ)
  have hαβ : #(α ⊕ β) ≤ σ := le_sup_left
  have hα : #α ≤ σ := (mk_le_of_injective Sum.inl_injective).trans hαβ
  have hβ : #β ≤ σ := (mk_le_of_injective Sum.inr_injective).trans hαβ
  obtain ⟨J, linJ, d, e, hlt, hgt⟩ := hrep
  obtain ⟨κ, hκ, M, _, _, _, hM, pad, hχκ⟩ := N.exists_ext J χ
  let occM : SupportTerm (SigLab fs) (sigArity fs) J →
      Occurrence K S (W.asSystem hκ (N.pres hκ M hM)) :=
    fun r => N.occ hκ M hM (SupportTerm.along pad r)
  let par : LexTree.Node χ × β → Occurrence K S (W.asSystem hκ (N.pres hκ M hM)) :=
    fun q => occM (e (LexTree.divider q.1) q.2)
  have hι : #(LexTree.Node χ × β) ≤ χ := by
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' (LexTree.mk_node_le hχinf) (hβ.trans hσχ)).trans (mul_eq_self hχinf).le
  have hlenαβ : #(α ⊕ β) < κ := (hαβ.trans hσχ).trans_lt hχκ
  have hlen : #(α ⊕ (LexTree.Node χ × β)) < κ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hα.trans hσχ) hι).trans_lt ((add_eq_self hχinf).le.trans_lt hχκ)
  -- a divider between two branch tuples with one diagram over the dividers identifies the diagrams
  have core : ∀ (i i' : LexTree.Point χ) (n : LexTree.Node χ),
      i < LexTree.divider n → LexTree.divider n < i' →
      W.DiagramEq (X := N.pres hκ M hM) (Y := N.pres hκ M hM)
        (Sum.elim (fun a => occM (d i a)) par) (Sum.elim (fun a => occM (d i' a)) par) →
      N.NatDiag (Sum.elim t s) (Sum.elim t' s') := by
    intro i i' n hin hni' H
    obtain ⟨φ, hφt, hφs⟩ := hlt i (LexTree.divider n) hin
    obtain ⟨φ', hφ't, hφ's⟩ := hgt i' (LexTree.divider n) hni'
    let ι : α ⊕ β → α ⊕ (LexTree.Node χ × β) := Sum.map id (fun b => (n, b))
    obtain ⟨f, hf, hy⟩ := (W.diagram_iso _ _ _ _ hlen).1 H
    have H' := (W.diagram_iso (N.pres hκ M hM) (N.pres hκ M hM)
      (fun c => Sum.elim (fun a => occM (d i a)) par (ι c))
      (fun c => Sum.elim (fun a => occM (d i' a)) par (ι c)) hlenαβ).2
      ⟨f, hf, fun c => hy (ι c)⟩
    have e1 : (fun c => Sum.elim (fun a => occM (d i a)) par (ι c)) =
        fun c => N.occ hκ M hM (SupportTerm.along (φ.trans pad) (Sum.elim t s c)) := by
      funext c
      rcases c with a | b
      · change N.occ hκ M hM (SupportTerm.along pad (d i a)) =
          N.occ hκ M hM (SupportTerm.along pad (SupportTerm.along φ (t a)))
        rw [hφt a]
      · change N.occ hκ M hM (SupportTerm.along pad (e (LexTree.divider n) b)) =
          N.occ hκ M hM (SupportTerm.along pad (SupportTerm.along φ (s b)))
        rw [hφs b]
    have e2 : (fun c => Sum.elim (fun a => occM (d i' a)) par (ι c)) =
        fun c => N.occ hκ M hM (SupportTerm.along (φ'.trans pad) (Sum.elim t' s' c)) := by
      funext c
      rcases c with a | b
      · change N.occ hκ M hM (SupportTerm.along pad (d i' a)) =
          N.occ hκ M hM (SupportTerm.along pad (SupportTerm.along φ' (t' a)))
        rw [hφ't a]
      · change N.occ hκ M hM (SupportTerm.along pad (e (LexTree.divider n) b)) =
          N.occ hκ M hM (SupportTerm.along pad (SupportTerm.along φ' (s' b)))
        rw [hφ's b]
    rw [e1, e2] at H'
    intro κ₁ κ₁' hκ₁ hκ₁' M₁ M₁' _ _ _ _ _ _ hM₁ hM₁' h₁ h₂ f₁ f₁'
    have T1 := N.natDiag_transfer (Sum.elim t s) hκ₁ hκ M₁ M hM₁ hM h₁ hlenαβ f₁ (φ.trans pad)
    have T2 := N.natDiag_transfer (Sum.elim t' s') hκ hκ₁' M M₁' hM hM₁' hlenαβ h₂
      (φ'.trans pad) f₁'
    exact W.diagram_trans _ _ _ _ _ _ T1 (W.diagram_trans _ _ _ _ _ _ H' T2)
  -- Lemma 6.1: two of the more than `χ` branch tuples have one diagram over the dividers
  obtain ⟨b, b', hne, hD⟩ := N.param_count hκ M hM hσ hσχ hpow hlab hχκ hα hι par
    (fun (b : LexTree.Level χ → Bool) a => occM (d (LexTree.branch b) a)) (LexTree.lt_mk_branches χ)
  obtain ⟨n, hn | hn⟩ := LexTree.exists_divider_between hne
  · intro κ₁ κ₁'
    exact core _ _ n hn.1 hn.2 hD
  · intro κ₁ κ₁'
    exact core _ _ n hn.1 hn.2 (W.diagram_symm _ _ _ _ hD)

/-- **Lemma 4.6 for a scheme** (disjoint block transpositions, aec.tex 1818), for the natural
diagrams of `N`; the proof of Lemma 4.6 uses the diagram counting bound
(`WorkingScheme.diagram_count_bound`, Definition 5.2(3)) in place of the stability of `K`. -/
theorem natDiag_block {I : Type u} [LinearOrder I] {α β : Type u}
    (t : α → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : β → SupportTerm (SigLab fs) (sigArity fs) I) (Rg : BlockRegions I)
    (ht : ∀ a k, (t a).pos k ∉ Rg.second) (hs : ∀ b k, (s b).pos k ∉ Rg.first) :
    N.NatDiag (Sum.elim t s)
      (Sum.elim (fun a => Rg.interchange.move (t a) (Or.inl (ht a)))
        (fun b => Rg.interchange.move (s b) (Or.inr (hs b)))) :=
  N.natDiag_of_repeatsAlong t s _ _ (Rg.interchange.repeatsAlong t s ht hs _)

/-- The natural diagram relation of `N` with the properties used by compact placement. -/
def placementRel : PlacementRel (SigLab fs) (sigArity fs) where
  toNatRel := N.natRel
  refl := fun t => N.natDiag_refl t
  symm := fun t s h => N.natDiag_symm t s h
  trans := fun t s r h₁ h₂ => N.natDiag_trans t s r h₁ h₂
  pattern := fun t t' hlab hpat => N.natDiag_pattern t t' hlab hpat
  block := fun t s Rg ht hs => N.natDiag_block t s Rg ht hs

end NaturalPresentation

/-- Move an occurrence of `G(I)` along an order embedding `I ↪o Jt` into `G(Jt)`. -/
def PresentationData.pushOcc (G : PresentationData W fs μ hμ Adm) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)]
      (slot : I ↪o Jt)
    (hI : #I = μ) (hJt : #Jt = μ) (c : Occurrence K S (W.asSystem hμ (G.pres I hI))) :
    Occurrence K S (W.asSystem hμ (G.pres Jt hJt)) :=
  ⟨c.1, G.e Jt hJt c.1 ((W.template.onOrder slot).onVertex c.1 ((G.e I hI c.1).symm c.2))⟩

/-- Image of an occurrence under a system arrow. -/
def occMap {X Y : SystemObject K S} (f : SystemArrow K S X Y) (c : Occurrence K S X) :
    Occurrence K S Y :=
  ⟨c.1, f.onVertex c.1 c.2⟩

/-- `z` lifts `d` over `f` along `slot`: the tuple `z` in `G(Jt)` has, over every bounded list `c`
  of
`G(I)`, the diagram that `d` has over `f c` in `B` (the general-scheme form of `LiftsTuple`,
"realizes
the type of `d` over `G(I)`"). -/
def PresentationData.Lifts (G : PresentationData W fs μ hμ Adm) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)]
      (slot : I ↪o Jt)
    (hI : #I = μ) (hJt : #Jt = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B))
    {α : Type u} (d : α → Occurrence K S (W.asSystem hμ B))
    (z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt))) : Prop :=
  ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β < μ →
    W.DiagramEq (X := B) (Y := G.pres Jt hJt)
      (Sum.elim (fun i => occMap f (c i)) d)
      (Sum.elim (fun i => G.pushOcc slot hI hJt (c i)) z)

/-! ## The Section 6 calculus for a working scheme, as used by Proposition 6.15

The paper states Section 6 for a general scheme: "Throughout this Section, C is a scheme satisfying
the working package of Definition 5.2. Its fixed presentation is denoted by F, and b is an infinite
cardinal bounding the set of labels and the finite amount of structural data in the scheme ... A
level
is an eligible strong limit cardinal of countable cofinality." In Lean Propositions 6.3, Lemmas
6.4, 6.5
and Theorem 6.6 exist only for `OrderPresentation K` / `ClosedLevel` (the docstrings of
`AEC/Section6/Results.lean` say "The scheme-level form is deferred"); Lemma 6.14 is pure order
theory
(`lemma_6_14`). The `general_*` statements below are the scheme-level forms, for the presentation
`G = W.template` and arrows of `W`. -/

/-- The two lists `z` in `G(J)` and `z'` in `G(J')` have the same diagram over every bounded list of
`G(I)` (moved along `slot`, `slot'`). -/
def PresentationData.Same (G : PresentationData W fs μ hμ Adm) {I J J' : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder J] [Nonempty J] [Fact (Adm J)]
      [LinearOrder J'] [Nonempty J'] [Fact (Adm J')]
    (slot : I ↪o J) (slot' : I ↪o J') (hI : #I = μ) (hJ : #J = μ) (hJ' : #J' = μ)
    {α : Type u} (z : α → Occurrence K S (W.asSystem hμ (G.pres J hJ)))
    (z' : α → Occurrence K S (W.asSystem hμ (G.pres J' hJ'))) : Prop :=
  ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β < μ →
    W.DiagramEq (X := G.pres J hJ) (Y := G.pres J' hJ')
      (Sum.elim (fun i => G.pushOcc slot hI hJ (c i)) z)
      (Sum.elim (fun i => G.pushOcc slot' hI hJ' (c i)) z')

/-- **The testing clause of Lemma 6.5 over one base** (aec.tex 2634: "Two such actual tuples have
  equal
comparisons if and only if their diagrams agree over queries in A of size at most g(|v| + ℵ₀)").
Over
`A = G(I)`, the comparison of `d` in an extension `f : A → B` is its family of diagrams over
bounded lists of
`A`; `g σ < μ` is the closure of the level under the bound. -/
abbrev TestingClause (g : Cardinal.{u} → Cardinal.{u}) (G : PresentationData W fs μ hμ Adm)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) : Prop :=
  ∀ {B₀ B₁ : W.Object μ hμ}
    (f₀ : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B₁)),
    W.permitted (X := G.pres I hI) (Y := B₀) f₀ → W.permitted (X := G.pres I hI) (Y := B₁) f₁ →
    ∀ {σ : Cardinal.{u}}, ℵ₀ ≤ σ → g σ < μ → ∀ {α : Type u}, #α ≤ σ →
      ∀ (d₀ : α → Occurrence K S (W.asSystem hμ B₀))
        (d₁ : α → Occurrence K S (W.asSystem hμ B₁)),
        (∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β < μ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (c i)) d₀) (Sum.elim (fun i => occMap f₁ (c i)) d₁)) ↔
        (∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β ≤ g σ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (c i)) d₀) (Sum.elim (fun i => occMap f₁ (c i)) d₁))

variable (W) (fs) in
/-- **Lemma 6.5's testing sentence as a property of a bound `g`** (aec.tex 2634), at one level,
  over every
admissible base: `g` is monotone, `σ ≤ g σ`, and at closed levels the testing clause holds. -/
def TestingBoundAt {T5 : Set Cardinal.{u}} (C : LevelClosure W T5) (g : Cardinal.{u} → Cardinal.{u})
    (G : PresentationData W fs μ hμ Adm) : Prop :=
  Monotone g ∧ (∀ σ, σ ≤ g σ) ∧
  (μ ∈ C.tail → ℵ₀ < μ → (∀ v, #(fs.Lab v) < μ) →
    ∀ {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ), TestingClause g G hI)

/-- **Proposition 6.3 for a scheme (`general_proposition_6_3`).** Paper (aec.tex 2606): "For each
  fixed
natural layout there is a monotone cardinal function g(σ) with the following property. Two placed
comparison types of tuples of length at most σ over that layout are equal if and only if they agree
on
parameter queries of size at most g(σ). The bound is independent of the eligible level. The extra
tuple
supports may lie in a non-well-ordered extension of the layout." Natural layouts consist of
"finitely many
well-ordered segments" (Definition 6.2, aec.tex 2592), so the base is a well-order
(`NatRel.PlacedTester`
quantifies over `WellFoundedLT` bases); the placed tuples are terms over an arbitrary extension; the
comparison is the natural diagram of `N` (`natRel`), which does not mention a level. Proof: the
Proposition
4.8 argument for `N.natRel` (`NatRel.exists_placedTester`), increased to `σ ≤ g σ`. -/
theorem general_proposition_6_3 (_hW : IsWorkingPackageCore W) (fs : W.template.FiniteSupport)
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} (N : NaturalPresentation W fs Adm) :
    ∃ g : Cardinal.{u} → Cardinal.{u}, Monotone g ∧ (∀ σ, σ ≤ g σ) ∧ (∀ σ, ℵ₀ ≤ g σ) ∧
      N.natRel.PlacedTester g := by
  obtain ⟨g, hmono, hinf, ht⟩ := N.natRel.exists_placedTester
  refine ⟨fun σ => g σ ⊔ σ, fun a b h => sup_le_sup (hmono a b h) h, fun σ => le_sup_right,
    fun σ => (hinf σ).trans le_sup_left, ht.mono fun σ => le_sup_left⟩

/-- **Closure under a bound (`general_tail_closed_under`).** Convention 5.3 (aec.tex 2132): "For a
  fixed
definable bound function, choose successive members of T beyond all its values on the ordinals
below the
previous member, and take their countable supremum. This gives arbitrarily large members of T
strictly
closed under that bound. The intersection with the bound-closure class is still closed under
strictly
increasing countable suprema." The paper's "closed under the bounds below with that cardinal
included in
their fixed input data" (Prop 6.15): a sub-tail of the closure tail `C.tail` of levels above `ℵ₀`
closed under
`g` (the testing function of Proposition 6.3).
REPAIR OF STUB DECOMPOSITION (not of the paper): aec.tex 2132 also says the intersection
is closed under strictly increasing countable suprema. That clause is
`infra_general_tail_closed_under_subclass`. This Tail statement is what remains after
forgetting `CountablySupClosed`. The proof is not routed through that sorry. -/
theorem general_tail_closed_under {T5 : Set Cardinal.{u}} (hT5 : EligibleSubclass W.eligible T5)
    (C : LevelClosure W T5) (g : Cardinal.{u} → Cardinal.{u}) :
    ∃ T, Tail W.eligible T ∧ T ⊆ C.tail ∧
      ∀ μ ∈ T, ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ := by
  refine ⟨{μ | μ ∈ C.tail ∧ ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ},
    ⟨fun μ hμ => hT5.1 hμ.1.1, fun κ => ?_⟩, fun μ hμ => hμ.1, fun μ hμ => hμ.2⟩
  obtain ⟨μ, hκ, hcl, h0, hg⟩ := general_closedTail_under C.P T5 hT5.2.1 hT5.2.2 g κ
  exact ⟨μ, hκ, hcl, h0, hg⟩

theorem diagEq_sumComm {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α β : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ X)) (xs' : β → Occurrence K S (W.asSystem hμ X))
    (ys : α → Occurrence K S (W.asSystem hν Y)) (ys' : β → Occurrence K S (W.asSystem hν Y)) :
    W.DiagramEq (X := X) (Y := Y) (Sum.elim xs xs') (Sum.elim ys ys') ↔
      W.DiagramEq (X := X) (Y := Y) (Sum.elim xs' xs) (Sum.elim ys' ys) := by
  refine (W.diagram_reindex X Y (Equiv.sumComm α β) _ _).trans ?_
  have h1 : (fun b => Sum.elim xs xs' ((Equiv.sumComm α β).symm b)) = Sum.elim xs' xs := by
    funext b; cases b <;> rfl
  have h2 : (fun b => Sum.elim ys ys' ((Equiv.sumComm α β).symm b)) = Sum.elim ys' ys := by
    funext b; cases b <;> rfl
  rw [h1, h2]

/-- **Saturation in the object (`general_615_saturated_in_object`).** Paper, Lemma 12.6 proof: "The
subpresentation E(S ∪ V) is a strong submodel of E(J) and has cardinality µ. The complete list of
elements
generated by S is bounded, since the number of labels and |S| are below µ. Saturation for bounded
K-diagrams in E(S ∪ V) therefore realizes the joint diagram of z* with this entire list, producing
z."
Def 5.2(3): "A possible joint diagram of bounded length extending the diagram of an actual bounded
list is
realized over that list at its level." `IsSaturated W` realizes the diagram in an *extension* `Z`
of `X`; Lemma 12.6 realizes it *in*
`E(S ∪ V)`. The paper settles the difference, immediately after Definition 5.2: "The empty list is
included
in the third condition, and has one diagram. Consequently all objects at any one eligible level are
isomorphic." Here `xs` and its image `f xs` have the same diagram (`diagram_preserved`), so by
homogeneity
(`diagram_iso`) a structural isomorphism `θ : X → Z` carries `xs` to `f xs`; pull the realization
in `Z` back
along the bijection `θ`. No strengthening of `IsSaturated` is needed. -/
theorem general_615_saturated_in_object (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (_hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) {ν : Cardinal.{u}}
      {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν) {α β : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ X)) (base : α → Occurrence K S (W.asSystem hν Y))
    (ext : α ⊕ β → Occurrence K S (W.asSystem hν Y)) (hα : #α < μ) (hβ : #β < μ)
    (hext : ∀ i, ext (Sum.inl i) = base i) (hdiag : W.DiagramEq (X := X) (Y := Y) xs base) :
    ∃ zs : α ⊕ β → Occurrence K S (W.asSystem hμ X),
      (∀ i, zs (Sum.inl i) = xs i) ∧ W.DiagramEq (X := X) (Y := Y) zs ext := by
  classical
  have hsum : #(α ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0.le hα hβ
  obtain ⟨Z, f, zs, hf, hzs1, hzs2⟩ := hW.2.2.1.saturated X Y xs base ext hα hβ hext hdiag
  -- "Consequently all objects at any one eligible level are isomorphic": the list `xs` and its
  -- image
  -- `f xs` have the same diagram, so a structural isomorphism `θ : X → Z` carries `xs` to `f xs`.
  have hd1 := W.diagram_preserved X Z f hf xs hα hα
  obtain ⟨θ, hθ, hθx⟩ := (W.diagram_iso X Z xs _ hα).1 hd1
  have hbij := W.isStructIso_bijective X Z θ hθ
  choose x hx using fun j : α ⊕ β => (hbij (zs j).1).2 (zs j).2
  let zs' : α ⊕ β → Occurrence K S (W.asSystem hμ X) := fun j => ⟨(zs j).1, x j⟩
  refine ⟨zs', fun i => ?_, ?_⟩
  · have key : ∀ (a : Occurrence K S (W.asSystem hμ Z))
        (y : ((W.asSystem hμ X).obj a.1).carrier) (b : Occurrence K S (W.asSystem hμ X)),
        a = ⟨b.1, θ.onVertex b.1 b.2⟩ → θ.onVertex a.1 y = a.2 →
          (⟨a.1, y⟩ : Occurrence K S (W.asSystem hμ X)) = b := by
      rintro ⟨v, a2⟩ y ⟨v', b2⟩ h hy
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := eq_of_heq h
      subst h'
      exact congrArg (Sigma.mk v) ((hbij v).1 hy)
    exact key (zs (Sum.inl i)) (x (Sum.inl i)) (xs i) ((hzs1 i).trans (hθx i)) (hx _)
  · have h6 : W.DiagramEq (X := X) (Y := Z) zs' zs :=
      (W.diagram_iso X Z zs' zs hsum).2 ⟨θ, hθ, fun j => Sigma.ext rfl (heq_of_eq (hx j).symm)⟩
    exact W.diagram_trans X Z Y zs' zs ext h6 hzs2

/-- Diagram equality at one level passes to reindexed (bounded) sublists, by homogeneity. -/
theorem diagEq_comp_map {X Y : W.Object μ hμ} {α β : Type u}
    (φ : β → α) (xs : α → Occurrence K S (W.asSystem hμ X))
    (ys : α → Occurrence K S (W.asSystem hμ Y)) (hα : #α < μ) (hβ : #β < μ)
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) :
    W.DiagramEq (X := X) (Y := Y) (fun b => xs (φ b)) (fun b => ys (φ b)) := by
  obtain ⟨f, hf, hy⟩ := (W.diagram_iso X Y xs ys hα).1 h
  exact (W.diagram_iso X Y _ _ hβ).2 ⟨f, hf, fun b => hy (φ b)⟩

/-- `pushOcc` of a term-represented occurrence is the term moved along the embedding
(`FiniteSupport.realize_map`). -/
theorem PresentationData.pushOcc_term (G : PresentationData W fs μ hμ Adm) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)]
      (slot : I ↪o Jt)
    (hI : #I = μ) (hJt : #Jt = μ) (v : S.Vertex)
    (t : SupportTerm (fs.Lab v) (fs.arity v) I) :
    G.pushOcc slot hI hJt ⟨v, G.e I hI v (fs.realize v t)⟩ =
      ⟨v, G.e Jt hJt v (fs.realize v ⟨t.label, fun a => slot (t.pos a),
        slot.strictMono.comp t.increasing⟩)⟩ := by
  simp only [PresentationData.pushOcc, Language.Equiv.symm_apply_apply]
  rw [fs.realize_map slot v t]
  rfl

/-- **Diagrams in one presentation are natural diagrams** (Definition 4.4 via `natDiag_transfer`): a
diagram equality of two realized term lists in admissible presentations of eligible sizes above the
length
gives the natural diagram equality. -/
theorem NaturalPresentation.natDiag_of_diagramEq (N : NaturalPresentation W fs Adm)
    {I I' : Type u} [LinearOrder I] [LinearOrder I'] {γ : Type u}
    (t : γ → SupportTerm (SigLab fs) (sigArity fs) I)
    (s : γ → SupportTerm (SigLab fs) (sigArity fs) I')
    {κ κ' : Cardinal.{u}} (hκ : κ ∈ W.eligible) (hκ' : κ' ∈ W.eligible) (M M' : Type u)
    [LinearOrder M] [LinearOrder M'] [Nonempty M] [Nonempty M'] [Fact (Adm M)] [Fact (Adm M')]
    (hM : #M = κ) (hM' : #M' = κ') (h1 : #γ < κ) (h2 : #γ < κ') (e : I ↪o M) (e' : I' ↪o M')
    (h : W.DiagramEq (X := N.pres hκ M hM) (Y := N.pres hκ' M' hM')
        (fun a => N.occ hκ M hM (SupportTerm.along e (t a)))
        (fun a => N.occ hκ' M' hM' (SupportTerm.along e' (s a)))) :
    N.NatDiag t s := by
  intro κ₁ κ₁' hκ₁ hκ₁' M₁ M₁' _ _ _ _ _ _ hM₁ hM₁' g₁ g₂ f₁ f₁'
  have T1 := N.natDiag_transfer t hκ₁ hκ M₁ M hM₁ hM g₁ h1 f₁ e
  have T2 := N.natDiag_transfer s hκ' hκ₁' M' M₁' hM' hM₁' h2 g₂ e' f₁'
  exact W.diagram_trans _ _ _ _ _ _ T1 (W.diagram_trans _ _ _ _ _ _ h T2)

/-- Every occurrence of `N(M)` is named by a vertex-tagged term (Definition 5.2(2): "Its elements
  are
represented by labels applied to finite increasing lists from I"; `fs.realize_surjective`). -/
theorem NaturalPresentation.exists_termRep (N : NaturalPresentation W fs Adm) {κ : Cardinal.{u}}
    (hκ : κ ∈ W.eligible) (M : Type u) [LinearOrder M] [Nonempty M] [Fact (Adm M)] (hM : #M = κ)
    (o : Occurrence K S (W.asSystem hκ (N.pres hκ M hM))) :
    ∃ t : SupportTerm (SigLab fs) (sigArity fs) M, N.occ hκ M hM t = o := by
  obtain ⟨t, ht⟩ := fs.realize_surjective (I := M) o.1 ((N.e hκ M hM o.1).symm o.2)
  refine ⟨⟨⟨o.1, t.label⟩, t.pos, t.increasing⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
  change N.e hκ M hM o.1 (fs.realize o.1 t) = o.2
  rw [ht]
  exact (N.e hκ M hM o.1).apply_symm_apply _

/-- **An admissible enlargement of size `μ` carrying a bounded placement**: the old positions
  together with
the supports of a bounded list of terms form an order of size `μ` containing `I`, admissible by
`adm_mono`. -/
theorem NaturalPresentation.exists_adm_hull (N : NaturalPresentation W fs Adm) {I : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) (hμ0 : ℵ₀ < μ) {Jp : Type u}
    [LinearOrder Jp] (fP : I ↪o Jp) {α : Type u} (hα : #α < μ)
    (z : α → SupportTerm (SigLab fs) (sigArity fs) Jp) :
    ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J') (_ : Fact (Adm J')) (_ : #J' = μ)
      (slot : I ↪o J') (incl : J' ↪o Jp) (z' : α → SupportTerm (SigLab fs) (sigArity fs) J'),
      (∀ i, incl (slot i) = fP i) ∧ ∀ a, SupportTerm.along incl (z' a) = z a := by
  classical
  have hμinf : ℵ₀ ≤ μ := hμ0.le
  let U : Set Jp := Set.range fP ∪ tupleSupport z
  have hzU : ∀ a k, (z a).pos k ∈ U := fun a k =>
    Or.inr (termSupport_subset_tupleSupport z a (Set.mem_range_self k))
  let slot : I ↪o ↥U := OrderEmbedding.ofStrictMono (fun i => ⟨fP i, Or.inl ⟨i, rfl⟩⟩)
    (fun _ _ h => fP.strictMono h)
  let incl : ↥U ↪o Jp := OrderEmbedding.subtype _
  have hcard : #↥U = μ := by
    refine le_antisymm ?_ (hI ▸ mk_le_of_injective slot.injective)
    refine (mk_union_le _ _).trans ?_
    have h1 : #(Set.range fP) ≤ μ := mk_range_le.trans hI.le
    have h2 : #(tupleSupport z) ≤ μ := by
      refine mk_iUnion_le_sum_mk.trans ?_
      refine (sum_le_sum _ (fun _ => ℵ₀) fun a => (Set.finite_range _).mk_lt_aleph0.le).trans ?_
      rw [sum_const']
      exact (mul_le_mul' hα.le hμinf).trans (mul_eq_self hμinf).le
    exact (add_le_add h1 h2).trans (add_eq_self hμinf).le
  have : Nonempty ↥U := ⟨slot (Classical.arbitrary I)⟩
  have : Fact (Adm ↥U) := ⟨N.adm_mono I ↥U Fact.out slot (hcard.trans hI.symm)⟩
  refine ⟨↥U, inferInstance, inferInstance, inferInstance, hcard, slot, incl,
    fun a => ⟨(z a).label, fun k => ⟨(z a).pos k, hzU a k⟩, fun _ _ h => (z a).increasing h⟩,
    fun i => rfl, fun a => SupportTerm.ext_of_label_eq rfl fun k => rfl⟩

/-- **Local placements by saturation (`general_64_local`)**: a bounded prescription `d` over `f p`,
  witnessed
in an object `B` reached by an arrow from `X`, is realized over `p` in `X` itself (Definition 5.2(3)
saturation, `general_615_saturated_in_object`; aec.tex 3640). -/
theorem general_64_local (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (X B : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ B)) (hf : W.permitted (X := X) (Y := B) f)
    {α β : Type u} (hα : #α < μ) (hβ : #β < μ) (d : α → Occurrence K S (W.asSystem hμ B))
    (p : β → Occurrence K S (W.asSystem hμ X)) :
    ∃ z0 : α → Occurrence K S (W.asSystem hμ X),
      W.DiagramEq (X := B) (Y := X) (Sum.elim d (fun b => occMap f (p b))) (Sum.elim z0 p) := by
  classical
  have hd := W.diagram_preserved X B f hf p hβ hβ
  obtain ⟨zs, hzs1, hzs2⟩ := general_615_saturated_in_object hW C hμC hμ0 X B p
    (fun b => occMap f (p b)) (Sum.elim (fun b => occMap f (p b)) d) hβ hα (fun _ => rfl) hd
  refine ⟨fun a => zs (Sum.inr a), ?_⟩
  have hzs : zs = Sum.elim p (fun a => zs (Sum.inr a)) := by
    funext c; rcases c with b | a
    · exact hzs1 b
    · rfl
  rw [hzs] at hzs2
  exact W.diagram_symm _ _ _ _ ((diagEq_sumComm _ _ _ _).1 hzs2)

/-- **Lemma 6.4, well-ordered parameter base (`general_64_wellOrdered`).** Paper (aec.tex 2630):
  "Let P be
any chosen parameter set in a well-ordered presentation ... one order enlargement realizes all these
prescriptions simultaneously." Proof: local placements by saturation in `G(I)` (aec.tex 3640) and
`PlacementRel.compact_placement` for `N.placementRel` (profiles, inert continuations, the `σ⁺`-stage
obstruction of Proposition 4.9). -/
theorem general_64_wellOrdered (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (_hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm) {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
      [WellFoundedLT I] (hI : #I = μ)
    (σ χ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hσχ : σ < χ) (hχμ : χ < μ)
    (hpow : χ ^ σ = χ) (hb : ∀ v, #(fs.Lab v) < χ) {α : Type u} (hα : #α ≤ σ)
    (host : ∀ {β : Type u}, #β ≤ χ → (β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))) →
      W.Object μ hμ)
    (f : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
      SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ (host hβ p)))
    (hf : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
      W.permitted (X := (N.atLevel hμ).pres I hI) (Y := host hβ p) (f hβ p))
    (d : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
      α → Occurrence K S (W.asSystem hμ (host hβ p)))
    (hcoh : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ)
      (p : β → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))) (ι : β' → β),
      W.DiagramEq (X := host hβ p) (Y := host hβ' (fun b => p (ι b)))
        (fun i => Sum.elim (d hβ p) (fun b => occMap (f hβ p) (p b)) (Sum.map id ι i))
        (Sum.elim (d hβ' (fun b => p (ι b)))
          (fun b => occMap (f hβ' (fun b => p (ι b))) (p (ι b))))) :
    ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J') (_ : Fact (Adm J')) (hJ' : #J' = μ)
      (slot : I ↪o J')
      (z : α → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ'))),
      ∀ {β : Type u} (hβ : #β ≤ χ) (p : β →
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
        W.DiagramEq (X := host hβ p) (Y := (N.atLevel hμ).pres J' hJ')
          (Sum.elim (d hβ p) (fun b => occMap (f hβ p) (p b)))
          (Sum.elim z (fun b => (N.atLevel hμ).pushOcc slot hI hJ' (p b))) := by
  classical
  have hχinf : ℵ₀ ≤ χ := hσ.trans hσχ.le
  have hlen : ∀ {β : Type u}, #β ≤ χ → #(α ⊕ β) < μ := fun {β} hβ => by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hα.trans hσχ.le) hβ).trans_lt ((add_eq_self hχinf).le.trans_lt hχμ)
  have hαμ : #α < μ := (hα.trans hσχ.le).trans_lt hχμ
  have hlab' : #(SigLab fs) ≤ χ := by
    have := S.vertexFinite
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => χ) fun v => (hb v).le).trans ?_
    rw [sum_const']
    exact (mul_le_mul' ((mk_lt_aleph0 S.Vertex).le.trans hχinf) le_rfl).trans
      (mul_eq_self hχinf).le
  -- term representatives of the occurrences of `G(I)`
  choose rep hrep using N.exists_termRep hμ I hI
  -- every host object is isomorphic to `G(I)` (Definition 5.2: "Consequently all objects at any one
  -- eligible level are isomorphic")
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans hμ0
  have hiso : ∀ B : W.Object μ hμ, ∃ θ : SystemArrow K S (W.asSystem hμ B)
      (W.asSystem hμ (N.pres hμ I hI)), W.IsStructIso (X := B) (Y := N.pres hμ I hI) θ := by
    intro B
    obtain ⟨θ, hθ, -⟩ := (W.diagram_iso B (N.pres hμ I hI) _ _ h0).1
      (W.diagram_empty B (N.pres hμ I hI))
    exact ⟨θ, hθ⟩
  choose θ hθ using hiso
  -- the prescriptions as term lists over `I`
  let Lp : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))),
      α ⊕ β → Occurrence K S (W.asSystem hμ (host hβ p)) :=
    fun hβ p => Sum.elim (d hβ p) (fun b => occMap (f hβ p) (p b))
  let q : ∀ {β : Type u}, #β ≤ χ → (β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))) →
      α ⊕ β → SupportTerm (SigLab fs) (sigArity fs) I :=
    fun hβ p c => rep (occMap (θ (host hβ p)) (Lp hβ p c))
  have hθL : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))),
      W.DiagramEq (X := host hβ p) (Y := N.pres hμ I hI) (Lp hβ p)
        (fun c => N.occ hμ I hI (q hβ p c)) := fun hβ p =>
    (W.diagram_iso _ _ _ _ (hlen hβ)).2 ⟨θ (host hβ p), hθ _, fun c => hrep _⟩
  let refl : I ↪o I := (OrderIso.refl I).toOrderEmbedding
  -- coherence of the term prescriptions
  have hcoh' : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ)
      (p : β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))) (ι : β' → β),
      N.placementRel.R (fun i => q hβ p (Sum.map id ι i)) (q hβ' (fun b => p (ι b))) := by
    intro β β' hβ hβ' p ι
    change N.NatDiag _ _
    refine N.natDiag_of_diagramEq _ _ hμ hμ I I hI hI (hlen hβ') (hlen hβ') refl refl ?_
    simp only [refl, SupportTerm.along_refl]
    have h1 := diagEq_comp_map (Sum.map id ι) _ _ (hlen hβ) (hlen hβ') (hθL hβ p)
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ h1)
      (W.diagram_trans _ _ _ _ _ _ (hcoh hβ hβ' p ι) (hθL hβ' (fun b => p (ι b))))
  -- each individual prescription has a placement (saturation in `G(I)`)
  have hloc : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β →
    Occurrence K S (W.asSystem hμ (N.pres hμ I hI))),
      ∃ P : Placement (SigLab fs) (sigArity fs) I α,
        N.placementRel.R (P.joint (fun b => rep (p b))) (q hβ p) := by
    intro β hβ p
    obtain ⟨z0, hz0⟩ := general_64_local hW C hμC hμ0 (N.pres hμ I hI) (host hβ p) (f hβ p)
      (hf hβ p)
      hαμ ((hβ.trans_lt hχμ)) (d hβ p) p
    refine ⟨{ J := I, f := refl, z := fun a => rep (z0 a) }, ?_⟩
    change N.NatDiag _ _
    refine N.natDiag_of_diagramEq _ _ hμ hμ I I hI hI (hlen hβ) (hlen hβ) refl refl ?_
    have hj : (fun c => N.occ hμ I hI (SupportTerm.along refl
        (Placement.joint { J := I, f := refl, z := fun a => rep (z0 a) }
          (fun b => rep (p b)) c))) = Sum.elim z0 p := by
      funext c
      rcases c with a | b
      · change N.occ hμ I hI (SupportTerm.along refl (rep (z0 a))) = z0 a
        rw [SupportTerm.along_refl]; exact hrep _
      · change N.occ hμ I hI (SupportTerm.along refl (SupportTerm.along refl (rep (p b)))) = p b
        rw [SupportTerm.along_refl, SupportTerm.along_refl]; exact hrep _
    rw [hj]
    simp only [refl, SupportTerm.along_refl]
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hz0) (hθL hβ p)
  -- compact placement (Proposition 4.9 / Lemma 6.4 for `N`)
  obtain ⟨P, hP⟩ := N.placementRel.compact_placement rep σ χ hσ hα hσχ hlab' hpow q hcoh' hloc
  -- an admissible enlargement of size `μ`
  obtain ⟨J', _, _, _, hJ', slot, incl, z', hslot, hz'⟩ := N.exists_adm_hull hI hμ0 P.f hαμ P.z
  refine ⟨J', inferInstance, inferInstance, inferInstance, hJ', slot,
    fun a => N.occ hμ J' hJ' (z' a), fun {β} hβ p => ?_⟩
  have hPβ : N.NatDiag (P.joint (fun b => rep (p b))) (q hβ p) := hP hβ p
  let jt : α ⊕ β → SupportTerm (SigLab fs) (sigArity fs) J' :=
    Sum.elim z' (fun b => SupportTerm.along slot (rep (p b)))
  have hjt : P.joint (fun b => rep (p b)) = fun c => SupportTerm.along incl (jt c) := by
    funext c
    rcases c with a | b
    · exact (hz' a).symm
    · exact SupportTerm.ext_of_label_eq rfl fun k => (hslot _).symm
  have hq : q hβ p = fun c => SupportTerm.along refl (q hβ p c) := by
    funext c; exact (SupportTerm.along_refl _).symm
  rw [hjt, hq] at hPβ
  have H := N.natDiag_of_along jt (q hβ p) incl refl hPβ hμ hμ J' I hJ' hI (hlen hβ) (hlen hβ)
    (OrderIso.refl J').toOrderEmbedding refl
  simp only [refl, SupportTerm.along_refl] at H
  have hjtocc : (fun c => (N.occ hμ J' hJ' (jt c) :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ')))) =
      Sum.elim (fun a => (N.occ hμ J' hJ' (z' a) :
          Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ'))))
        (fun b => (N.atLevel hμ).pushOcc slot hI hJ' (p b)) := by
    funext c
    rcases c with a | b
    · rfl
    · exact ((N.atLevel hμ).pushOcc_term slot hI hJ' _ _).symm.trans
        (congrArg (fun o => (N.atLevel hμ).pushOcc slot hI hJ' o) (hrep (p b)))
  rw [hjtocc] at H
  exact W.diagram_trans _ _ _ _ _ _ (hθL hβ p) (W.diagram_symm _ _ _ _ H)

/-- **Closure of a tail level under the profile-count recursion (`general_tail_pad_closed`).** Paper
(aec.tex 2761): "Require µ to exceed the cardinality of the label set of G and to be closed under
the
bounds below with that cardinal included in their fixed input data"; Convention 5.3's refined
subclass is
`C.tail` (`closureTail`), whose members lie in `infra73TailSet C.P σ ⊆ recursionClosedLevels C.P
σ` for
every infinite `σ < µ`: the `σ⁺` profile recursion (aec.tex 2630: "closure under the profile-count
growth
used in the proof") from every test size below `µ` stays below `µ`, with `b = max (ls K) ℵ₀`. -/
theorem general_tail_pad_closed {T5 : Set Cardinal.{u}} (C : LevelClosure W T5) (hμC : μ ∈ C.tail)
    {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (hκμ : κ < μ) :
    max (ls K) ℵ₀ < μ ∧ infra69PadRecursionClosed σ (max (ls K) ℵ₀) κ μ := by
  have ht : μ ∈ infra73TailSet C.P σ := hμC.2.1 σ hσ hσμ
  refine ⟨?_, ht.1.2 κ hκμ⟩
  have h1 : max (ls K) ℵ₀ ≤ infra73Chi C.P σ :=
    (le_add_self : max (ls K) ℵ₀ ≤ C.P.g σ + max (ls K) ℵ₀).trans (le_max_right _ _)
  have h2 : infra73Chi C.P σ ≤ infra73H C.P σ :=
    (le_max_right σ _).trans (Order.le_succ _)
  exact (h1.trans h2).trans_lt (infra_73_h_lt ht.1.1 ht)

/-- **Lemma 6.4, padded clause (`general_64_padded`).** Paper (aec.tex 2630): "For a padded order
  that need
not be well-ordered, it suffices instead to have locally possible coherent prescriptions on every
bounded
subset and closure under the profile-count growth used in the proof. The conclusion then holds
simultaneously at any one specified bounded test size." Used at aec.tex 4850: "For each bounded
desired
test size, closure under the full profile-count recursion in that lemma supplies a placement in an
enlargement of this E-order realizing all prescriptions through that size." Lean: prescriptions
(host
tuples over `G(I)`, the "locally possible" diagrams) on every bounded list (`#β < µ`), coherent;
the closure
hypothesis `hclosed` is the `σ⁺` profile recursion from the test size `κ` staying below `µ`
(`infra69PadRecursionClosed`); the conclusion holds for all lists of size at most `κ`. -/
theorem general_64_padded (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (_hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm) {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
      (hI : #I = μ)
    (σ b κ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hb : ℵ₀ ≤ b) (hσκ : σ ≤ κ) (hbκ : b ≤ κ)
    (hlabκ : ∀ v, #(fs.Lab v) ≤ κ) (hclosed : infra69PadRecursionClosed σ b κ μ)
    {α : Type u} (hα : #α ≤ σ)
    (host : ∀ {β : Type u}, #β < μ → (β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))) → W.Object μ hμ)
    (f : ∀ {β : Type u} (hβ : #β < μ) (p : β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
      SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ (host hβ p)))
    (hf : ∀ {β : Type u} (hβ : #β < μ) (p : β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
      W.permitted (X := (N.atLevel hμ).pres I hI) (Y := host hβ p) (f hβ p))
    (d : ∀ {β : Type u} (hβ : #β < μ) (p : β →
      Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
      α → Occurrence K S (W.asSystem hμ (host hβ p)))
    (hcoh : ∀ {β β' : Type u} (hβ : #β < μ) (hβ' : #β' < μ)
      (p : β → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))) (ι : β' → β),
      W.DiagramEq (X := host hβ p) (Y := host hβ' (fun b => p (ι b)))
        (fun i => Sum.elim (d hβ p) (fun b => occMap (f hβ p) (p b)) (Sum.map id ι i))
        (Sum.elim (d hβ' (fun b => p (ι b)))
          (fun b => occMap (f hβ' (fun b => p (ι b))) (p (ι b))))) :
    ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J') (_ : Fact (Adm J')) (hJ' : #J' = μ)
      (slot : I ↪o J')
      (z : α → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ'))),
      ∀ {β : Type u} (hβ : #β < μ), #β ≤ κ → ∀ (p : β →
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
        W.DiagramEq (X := host hβ p) (Y := (N.atLevel hμ).pres J' hJ')
          (Sum.elim (d hβ p) (fun b => occMap (f hβ p) (p b)))
          (Sum.elim z (fun b => (N.atLevel hμ).pushOcc slot hI hJ' (p b))) := by
  classical
  have hκinf : ℵ₀ ≤ κ := hσ.trans hσκ
  have hγμ : (infra69PadRecursion σ b κ (Order.succ σ).ord) < μ := hclosed
  have hγκ : κ ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord) :=
    infra_69_pad_recursion_ge_start σ b κ _
  have hσμ : σ < μ := (hσκ.trans hγκ).trans_lt hγμ
  have hαμ : #α < μ := hα.trans_lt hσμ
  have hlen : ∀ {β : Type u}, #β < μ → #(α ⊕ β) < μ := fun {β} hβ => by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμ0.le hαμ hβ
  have hlab' : #(SigLab fs) ≤ κ := by
    have := S.vertexFinite
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) fun v => hlabκ v).trans ?_
    rw [sum_const']
    exact (mul_le_mul' ((mk_lt_aleph0 S.Vertex).le.trans hκinf) le_rfl).trans
      (mul_eq_self hκinf).le
  have hG : ∀ {β : Type u}, #β ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord) → #β < μ :=
    fun hβ => hβ.trans_lt hγμ
  -- term representatives of the occurrences of `G(I)`
  choose rep hrep using N.exists_termRep hμ I hI
  -- every host object is isomorphic to `G(I)` (Definition 5.2: "Consequently all objects at any one
  -- eligible level are isomorphic")
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans hμ0
  have hiso : ∀ B : W.Object μ hμ, ∃ θ : SystemArrow K S (W.asSystem hμ B)
      (W.asSystem hμ (N.pres hμ I hI)), W.IsStructIso (X := B) (Y := N.pres hμ I hI) θ := by
    intro B
    obtain ⟨θ, hθ, -⟩ := (W.diagram_iso B (N.pres hμ I hI) _ _ h0).1
      (W.diagram_empty B (N.pres hμ I hI))
    exact ⟨θ, hθ⟩
  choose θ hθ using hiso
  -- the prescriptions as term lists over `I`
  let Lp : ∀ {β : Type u} (hβ : #β < μ) (p : β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))),
      α ⊕ β → Occurrence K S (W.asSystem hμ (host hβ p)) :=
    fun hβ p => Sum.elim (d hβ p) (fun b => occMap (f hβ p) (p b))
  let q : ∀ {β : Type u}, #β ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord) → (β →
    Occurrence K S (W.asSystem hμ (N.pres hμ I hI))) →
      α ⊕ β → SupportTerm (SigLab fs) (sigArity fs) I :=
    fun hβ p c => rep (occMap (θ (host (hG hβ) p)) (Lp (hG hβ) p c))
  have hθL : ∀ {β : Type u} (hβ : #β ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord))
    (p : β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))),
      W.DiagramEq (X := host (hG hβ) p) (Y := N.pres hμ I hI) (Lp (hG hβ) p)
        (fun c => N.occ hμ I hI (q hβ p c)) := fun hβ p =>
    (W.diagram_iso _ _ _ _ (hlen (hG hβ))).2 ⟨θ (host (hG hβ) p), hθ _, fun c => hrep _⟩
  let refl : I ↪o I := (OrderIso.refl I).toOrderEmbedding
  -- coherence of the term prescriptions
  have hcoh' : ∀ {β β' : Type u} (hβ : #β ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord))
    (hβ' : #β' ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord))
      (p : β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))) (ι : β' → β),
      N.placementRel.R (fun i => q hβ p (Sum.map id ι i)) (q hβ' (fun b => p (ι b))) := by
    intro β β' hβ hβ' p ι
    change N.NatDiag _ _
    refine N.natDiag_of_diagramEq _ _ hμ hμ I I hI hI (hlen (hG hβ')) (hlen (hG hβ')) refl refl ?_
    simp only [refl, SupportTerm.along_refl]
    have h1 := diagEq_comp_map (Sum.map id ι) _ _ (hlen (hG hβ)) (hlen (hG hβ')) (hθL hβ p)
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ h1)
      (W.diagram_trans _ _ _ _ _ _ (hcoh (hG hβ) (hG hβ') p ι) (hθL hβ' (fun b => p (ι b))))
  -- each individual prescription has a placement (saturation in `G(I)`)
  have hloc : ∀ {β : Type u} (hβ : #β ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord))
    (p : β → Occurrence K S (W.asSystem hμ (N.pres hμ I hI))),
      ∃ P : Placement (SigLab fs) (sigArity fs) I α,
        N.placementRel.R (P.joint (fun b => rep (p b))) (q hβ p) := by
    intro β hβ p
    obtain ⟨z0, hz0⟩ := general_64_local hW C hμC hμ0 (N.pres hμ I hI) (host (hG hβ) p)
      (f (hG hβ) p)
      (hf (hG hβ) p) hαμ (hG hβ) (d (hG hβ) p) p
    refine ⟨{ J := I, f := refl, z := fun a => rep (z0 a) }, ?_⟩
    change N.NatDiag _ _
    refine N.natDiag_of_diagramEq _ _ hμ hμ I I hI hI (hlen (hG hβ)) (hlen (hG hβ)) refl refl ?_
    have hj : (fun c => N.occ hμ I hI (SupportTerm.along refl
        (Placement.joint { J := I, f := refl, z := fun a => rep (z0 a) }
          (fun b => rep (p b)) c))) = Sum.elim z0 p := by
      funext c
      rcases c with a | b
      · change N.occ hμ I hI (SupportTerm.along refl (rep (z0 a))) = z0 a
        rw [SupportTerm.along_refl]; exact hrep _
      · change N.occ hμ I hI (SupportTerm.along refl (SupportTerm.along refl (rep (p b)))) = p b
        rw [SupportTerm.along_refl, SupportTerm.along_refl]; exact hrep _
    rw [hj]
    simp only [refl, SupportTerm.along_refl]
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hz0) (hθL hβ p)
  -- compact placement (Proposition 4.9 / Lemma 6.4 for `N`)
  obtain ⟨P, hP⟩ := N.placementRel.padded_compact_placement rep σ b κ hσ hα hb hσκ hbκ hlab' q
    hcoh' hloc
  -- an admissible enlargement of size `μ`
  obtain ⟨J', _, _, _, hJ', slot, incl, z', hslot, hz'⟩ := N.exists_adm_hull hI hμ0 P.f hαμ P.z
  refine ⟨J', inferInstance, inferInstance, inferInstance, hJ', slot,
    fun a => N.occ hμ J' hJ' (z' a), fun {β} hβμ hβκ p => ?_⟩
  have hβ : #β ≤ (infra69PadRecursion σ b κ (Order.succ σ).ord) := hβκ.trans hγκ
  have hPβ : N.NatDiag (P.joint (fun b => rep (p b))) (q hβ p) := hP hβκ p
  let jt : α ⊕ β → SupportTerm (SigLab fs) (sigArity fs) J' :=
    Sum.elim z' (fun b => SupportTerm.along slot (rep (p b)))
  have hjt : P.joint (fun b => rep (p b)) = fun c => SupportTerm.along incl (jt c) := by
    funext c
    rcases c with a | b
    · exact (hz' a).symm
    · exact SupportTerm.ext_of_label_eq rfl fun k => (hslot _).symm
  have hq : q hβ p = fun c => SupportTerm.along refl (q hβ p c) := by
    funext c; exact (SupportTerm.along_refl _).symm
  rw [hjt, hq] at hPβ
  have H := N.natDiag_of_along jt (q hβ p) incl refl hPβ hμ hμ J' I hJ' hI (hlen hβμ) (hlen hβμ)
    (OrderIso.refl J').toOrderEmbedding refl
  simp only [refl, SupportTerm.along_refl] at H
  have hjtocc : (fun c => (N.occ hμ J' hJ' (jt c) :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ')))) =
      Sum.elim (fun a => (N.occ hμ J' hJ' (z' a) :
          Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ'))))
        (fun b => (N.atLevel hμ).pushOcc slot hI hJ' (p b)) := by
    funext c
    rcases c with a | b
    · rfl
    · exact ((N.atLevel hμ).pushOcc_term slot hI hJ' _ _).symm.trans
        (congrArg (fun o => (N.atLevel hμ).pushOcc slot hI hJ' o) (hrep (p b)))
  rw [hjtocc] at H
  exact W.diagram_trans _ _ _ _ _ _ (hθL hβ p) (W.diagram_symm _ _ _ _ H)


/-- **Lemma 6.4 for a scheme (`general_lemma_6_4`).** Paper (aec.tex 2630): "Let P be any chosen
parameter set in a well-ordered presentation, with one fixed term representation for each
parameter. Let
v have length at most σ, and let χ > b + σ, χ^σ = χ. Suppose that coherent diagrams for (v, X) are
prescribed for every X ⊆ P of size at most χ, and that each individual prescription has a
placement. At a
sufficiently closed eligible level containing the data, one order enlargement realizes all these
prescriptions simultaneously. ... For a padded order that need not be well-ordered, it suffices
instead to
have locally possible coherent prescriptions on every bounded subset and closure under the
profile-count
growth used in the proof. The conclusion then holds simultaneously at any one specified bounded test
size." The lemma is the pair of its two clauses: the well-ordered case (`general_64_wellOrdered`)
and the
padded clause (`general_64_padded`). -/
theorem general_lemma_6_4 :
    type_of% @general_64_wellOrdered ∧ type_of% @general_64_padded :=
  ⟨@general_64_wellOrdered, @general_64_padded⟩

/-- **Lemma 6.5's testing sentence over a well-ordered base (`general_65_testing_wellOrdered`).**
  Paper
(aec.tex 2634): "Its diagrams over bounded subsets of A have a placed comparison over a well-ordered
presentation of A ... Two such actual tuples have equal comparisons if and only if their diagrams
agree over
queries in A of size at most g(|v| + ℵ₀)." Proof: for a bounded query `c`, choose `χ = 2^(gσ + σ +
b + |c|)`;
Lemma 6.4 lifts `d₀`, `d₁` to term tuples `z₀`, `z₁` of enlargements over all lists of size at most
`χ`;
the agreement of `d₀`, `d₁` on queries of size at most `g σ` (the terms over at most `g₀ σ`
positions)
passes to `z₀`, `z₁`; Proposition 6.3 (`N.natRel.PlacedTester`) gives agreement of the placed
comparisons
on all queries, in particular on `c`, and this passes back to `d₀`, `d₁`. -/
theorem general_65_testing_wellOrdered (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (N : NaturalPresentation W fs Adm) {g : Cardinal.{u} → Cardinal.{u}}
    (hg : N.natRel.PlacedTester g) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
    [WellFoundedLT I] (hI : #I = μ) :
    TestingClause (fun σ => g σ ⊔ σ ⊔ labelSup fs) (N.atLevel hμ) hI := by
  classical
  intro B₀ B₁ f₀ f₁ hf₀ hf₁ σ hσ hgσ α hα d₀ d₁
  refine ⟨fun h β c hc => h c (hc.trans_lt hgσ), fun h => ?_⟩
  intro β c hc
  set Gσ : Cardinal.{u} := g σ ⊔ σ ⊔ labelSup fs with hGσ
  have hσG : σ ≤ Gσ := le_sup_right.trans le_sup_left
  have hgG : g σ ≤ Gσ := le_sup_left.trans le_sup_left
  have hLG : labelSup fs ≤ Gσ := le_sup_right
  have := S.vertexFinite
  have hlabv : ∀ v, #(fs.Lab v) ≤ labelSup fs := fun v =>
    le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v
  have hGinf : ℵ₀ ≤ Gσ := hσ.trans hσG
  have hsig : #(SigLab fs) ≤ Gσ := by
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => Gσ) fun v => (hlabv v).trans hLG).trans ?_
    rw [sum_const']
    exact (mul_le_mul' ((mk_lt_aleph0 S.Vertex).le.trans hGinf) le_rfl).trans
      (mul_eq_self hGinf).le
  -- the test cardinal `χ = 2 ^ (|c| + g σ + σ + b)`
  have hel : μ ∈ C.P.eligible := (hμC.2.1 ℵ₀ le_rfl hμ0).1.1
  have hsl := hel.1.working.strongLimit
  let lam : Cardinal.{u} := #β + Gσ
  have hlamμ : lam < μ := add_lt_of_lt hμ0.le hc hgσ
  have hGlam : Gσ ≤ lam := le_add_left le_rfl
  have hσlam : σ ≤ lam := hσG.trans hGlam
  have hβlam : #β ≤ lam := le_add_right le_rfl
  let χ : Cardinal.{u} := (2 : Cardinal.{u}) ^ lam
  have hχμ : χ < μ := hsl.isStrongPrelimit hlamμ
  have hlamχ : lam < χ := cantor lam
  have hpow : χ ^ σ = χ := by
    rw [← power_mul, mul_eq_left (hσ.trans hσlam) hσlam (ne_of_gt (aleph0_pos.trans_le hσ))]
  have hbχ : ∀ v, #(fs.Lab v) < χ := fun v => (((hlabv v).trans hLG).trans hGlam).trans_lt hlamχ
  have hlenG : ∀ {γ : Type u}, #γ ≤ Gσ → #(α ⊕ γ) < μ := fun {γ} hγ => by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hα.trans hσG) hγ).trans_lt ((add_eq_self hGinf).le.trans_lt hgσ)
  -- Lemma 6.4 for the constant prescriptions `d₀` over `f₀` and `d₁` over `f₁`
  have hcohc : ∀ {B : W.Object μ hμ}
      (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B))
      (d : α → Occurrence K S (W.asSystem hμ B)) {β β' : Type u} (p : β →
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))) (ι : β' → β),
      W.DiagramEq (X := B) (Y := B)
        (fun i => Sum.elim d (fun b => occMap f (p b)) (Sum.map id ι i))
        (Sum.elim d (fun b => occMap f (p (ι b)))) := by
    intro B f d β β' p ι
    have heq : (fun i => Sum.elim d (fun b => occMap f (p b)) (Sum.map id ι i)) =
        Sum.elim d (fun b => occMap f (p (ι b))) := by
      funext i; cases i <;> rfl
    rw [heq]
    exact W.diagram_refl B _
  obtain ⟨J₀, _, _, _, hJ₀, slot₀, z₀, hz₀⟩ := general_64_wellOrdered hW C hμC hμ0 hlab N hI σ χ hσ
    (hσlam.trans_lt hlamχ) hχμ hpow hbχ hα (fun _ _ => B₀) (fun _ _ => f₀) (fun _ _ => hf₀)
    (fun _ _ => d₀) (fun {β β'} _ _ p ι => hcohc f₀ d₀ p ι)
  obtain ⟨J₁, _, _, _, hJ₁, slot₁, z₁, hz₁⟩ := general_64_wellOrdered hW C hμC hμ0 hlab N hI σ χ hσ
    (hσlam.trans_lt hlamχ) hχμ hpow hbχ hα (fun _ _ => B₁) (fun _ _ => f₁) (fun _ _ => hf₁)
    (fun _ _ => d₁) (fun {β β'} _ _ p ι => hcohc f₁ d₁ p ι)
  -- the outputs as placements over `I`
  choose rep₀ hrep₀ using N.exists_termRep hμ J₀ hJ₀
  choose rep₁ hrep₁ using N.exists_termRep hμ J₁ hJ₁
  choose repI hrepI using N.exists_termRep hμ I hI
  let P₀ : Placement (SigLab fs) (sigArity fs) I α :=
    { J := J₀
      f := slot₀
      z := fun a => rep₀ (z₀ a) }
  let P₁ : Placement (SigLab fs) (sigArity fs) I α :=
    { J := J₁
      f := slot₁
      z := fun a => rep₁ (z₁ a) }
  have ev₀ : ∀ {γ : Type u} (par : γ → SupportTerm (SigLab fs) (sigArity fs) I),
      (fun c => (N.occ hμ J₀ hJ₀ (SupportTerm.along (OrderIso.refl J₀).toOrderEmbedding (P₀.joint
        par c)) :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J₀ hJ₀)))) =
      Sum.elim z₀ (fun b => (N.atLevel hμ).pushOcc slot₀ hI hJ₀ (N.occ hμ I hI (par b))) := by
    intro γ par
    funext c
    rw [SupportTerm.along_refl]
    rcases c with a | b
    · exact hrep₀ (z₀ a)
    · change N.occ hμ J₀ hJ₀ (SupportTerm.along slot₀ (par b)) =
        (N.atLevel hμ).pushOcc slot₀ hI hJ₀ (N.occ hμ I hI (par b))
      exact ((N.atLevel hμ).pushOcc_term slot₀ hI hJ₀ (par b).label.1 (sigTerm (par b))).symm
  have ev₁ : ∀ {γ : Type u} (par : γ → SupportTerm (SigLab fs) (sigArity fs) I),
      (fun c => (N.occ hμ J₁ hJ₁ (SupportTerm.along (OrderIso.refl J₁).toOrderEmbedding (P₁.joint
        par c)) :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J₁ hJ₁)))) =
      Sum.elim z₁ (fun b => (N.atLevel hμ).pushOcc slot₁ hI hJ₁ (N.occ hμ I hI (par b))) := by
    intro γ par
    funext c
    rw [SupportTerm.along_refl]
    rcases c with a | b
    · exact hrep₁ (z₁ a)
    · change N.occ hμ J₁ hJ₁ (SupportTerm.along slot₁ (par b)) =
        (N.atLevel hμ).pushOcc slot₁ hI hJ₁ (N.occ hμ I hI (par b))
      exact ((N.atLevel hμ).pushOcc_term slot₁ hI hJ₁ (par b).label.1 (sigTerm (par b))).symm
  -- the outputs of Lemma 6.4 agree over every set of at most `g σ` positions
  have hagree : ∀ X : Set I, #X ≤ g σ → N.natRel.AgreeOn P₀ P₁ X := by
    intro X hX
    let T : Type u := Σ l : SigLab fs, {pos : Fin (sigArity fs l) → ↥X // StrictMono pos}
    let tm : T → SupportTerm (SigLab fs) (sigArity fs) I := fun t =>
      ⟨t.1, fun k => (t.2.val k).val, fun _ _ h => t.2.property h⟩
    have hT : #T ≤ Gσ := by
      rw [mk_sigma]
      refine (sum_le_sum _ (fun _ => Gσ) fun l => ?_).trans ?_
      · refine (mk_subtype_le _).trans ?_
        simp only [mk_arrow, lift_uzero, mk_fin, lift_natCast]
        exact (power_le_power_right (hX.trans hgG)).trans (power_nat_le hGinf)
      · rw [sum_const']
        exact (mul_le_mul' hsig le_rfl).trans (mul_eq_self hGinf).le
    let c' : T → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) :=
      fun t => N.occ hμ I hI (tm t)
    have hTχ : #T ≤ χ := (hT.trans hGlam).trans hlamχ.le
    have H0 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (hz₀ hTχ c'))
      (W.diagram_trans _ _ _ _ _ _ ((diagEq_sumComm _ _ _ _).1 (h c' hT)) (hz₁ hTχ c'))
    rw [← ev₀ tm, ← ev₁ tm] at H0
    have hND : N.NatDiag (P₀.joint tm) (P₁.joint tm) :=
      N.natDiag_of_diagramEq (P₀.joint tm) (P₁.joint tm) hμ hμ J₀ J₁ hJ₀ hJ₁
      (hlenG hT) (hlenG hT) (OrderIso.refl J₀).toOrderEmbedding (OrderIso.refl
        J₁).toOrderEmbedding H0
    intro γ par hpar
    let ι : γ → T := fun b => ⟨(par b).label, ⟨fun k => ⟨(par b).pos k, hpar b ⟨k, rfl⟩⟩,
      fun _ _ h => (par b).increasing h⟩⟩
    have hι : ∀ (P : Placement (SigLab fs) (sigArity fs) I α),
        P.joint par = fun x => P.joint tm (Sum.map id ι x) := by
      intro P
      funext x
      rcases x with a | b
      · rfl
      · exact congrArg (SupportTerm.along P.f) (SupportTerm.ext_of_label_eq rfl fun k => rfl)
    change N.NatDiag _ _
    rw [hι P₀, hι P₁]
    exact N.natDiag_reindex _ _ (Sum.map id ι) hND
  -- Proposition 6.3: they agree over all of `I`
  have hall := hg σ hσ hα P₀ P₁ hagree
  have hND : N.NatDiag (P₀.joint (fun b => repI (c b))) (P₁.joint (fun b => repI (c b))) :=
    hall (fun b => repI (c b)) (fun _ => Set.subset_univ _)
  have hlenβ : #(α ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hα.trans hσlam) hβlam).trans_lt
      ((add_eq_self (hσ.trans hσlam)).le.trans_lt hlamμ)
  have H := hND hμ hμ J₀ J₁ hJ₀ hJ₁ hlenβ hlenβ (OrderIso.refl J₀).toOrderEmbedding
    (OrderIso.refl J₁).toOrderEmbedding
  rw [ev₀, ev₁] at H
  have e₀ : (fun b => (N.atLevel hμ).pushOcc slot₀ hI hJ₀ (N.occ hμ I hI (repI (c b)))) =
      fun b => (N.atLevel hμ).pushOcc slot₀ hI hJ₀ (c b) :=
    funext fun b => congrArg (fun o => (N.atLevel hμ).pushOcc slot₀ hI hJ₀ o) (hrepI (c b))
  have e₁ : (fun b => (N.atLevel hμ).pushOcc slot₁ hI hJ₁ (N.occ hμ I hI (repI (c b)))) =
      fun b => (N.atLevel hμ).pushOcc slot₁ hI hJ₁ (c b) :=
    funext fun b => congrArg (fun o => (N.atLevel hμ).pushOcc slot₁ hI hJ₁ o) (hrepI (c b))
  rw [e₀, e₁] at H
  have hβχ : #β ≤ χ := hβlam.trans hlamχ.le
  exact (diagEq_sumComm _ _ _ _).2 (W.diagram_trans _ _ _ _ _ _ (hz₀ hβχ c)
    (W.diagram_trans _ _ _ _ _ _ H (W.diagram_symm _ _ _ _ (hz₁ hβχ c))))

/-- **Lemma 6.5's testing sentence over an admissible base that need not be well-ordered
(`general_65_testing_padded`).** Lemma 6.4 (aec.tex 2625): "For a padded order that need not be
well-ordered, it suffices instead to have locally possible coherent prescriptions on every bounded
subset
and closure under the profile-count growth used in the proof. The conclusion then holds
simultaneously at
any one specified bounded test size." Reduction of the testing clause over an admissible base to the
well-ordered bases (owner decision, route one; Proposition 6.15, aec.tex 2761, allows any `J`).
Definition 5.2
(aec.tex 2112): "The empty list is included in the third condition, and has one diagram.
Consequently all
objects at any one eligible level are isomorphic." A structural isomorphism `θ : G(W₀) → G(I)` from
a
well-ordered admissible `W₀` of size `μ` is permitted, so `f ∘ θ` are arrows (Definition 5.2(1):
"Arrows
include all structural isomorphisms, compose"); the clause over `W₀` for `f₀ ∘ θ`, `f₁ ∘ θ` gives
the clause
over `I`, queries being moved along the bijection `θ`. -/
theorem general_65_testing_padded (_hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (N : NaturalPresentation W fs Adm) {g : Cardinal.{u} → Cardinal.{u}}
    (_hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (_hlab : ∀ v, #(fs.Lab v) < μ)
    (hWO : ∀ {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] [WellFoundedLT I]
      (hI : #I = μ),
      TestingClause g (N.atLevel hμ) hI)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) :
    TestingClause g (N.atLevel hμ) hI := by
  classical
  intro B₀ B₁ f₀ f₁ hf₀ hf₁ σ hσ hgσ α hα d₀ d₁
  refine ⟨fun h β c hc => h c (hc.trans_lt hgσ), fun h => ?_⟩
  -- a well-ordered admissible base of size `μ`
  let W0 : Type u := μ.ord.ToType
  have : Nonempty W0 := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_ord_toType]; exact (aleph0_pos.trans hμ0).ne')
  have hW0 : #W0 = μ := Cardinal.mk_ord_toType μ
  have hpad : IsPadded W0 := ⟨⟨Set.univ, by rw [Cardinal.mk_univ],
    subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩
  have : Fact (Adm W0) := ⟨N.adm_padded W0 hpad⟩
  -- "Consequently all objects at any one eligible level are isomorphic" (Definition 5.2)
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans hμ0
  obtain ⟨θ, hθ, -⟩ := (W.diagram_iso ((N.atLevel hμ).pres W0 hW0)
    ((N.atLevel hμ).pres I hI) _ _ h0).1
    (W.diagram_empty _ _)
  have hθp := W.structural_iso _ _ θ hθ
  have hbij := W.isStructIso_bijective _ _ θ hθ
  -- the testing clause over the well-ordered base, for the composite arrows
  intro β c hc
  choose x hx using fun i => (hbij (c i).1).2 (c i).2
  have H := (hWO hW0 (SystemArrow.comp θ f₀) (SystemArrow.comp θ f₁) (W.comp θ f₀ hθp hf₀)
    (W.comp θ f₁ hθp hf₁) hσ hgσ hα d₀ d₁).mpr
    (fun {β'} c' hc' => h (fun i => occMap θ (c' i)) hc')
    (fun i => (⟨(c i).1, x i⟩ : Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres W0 hW0)))) hc
  have e0 : ∀ (f' : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₀)),
      (fun i => occMap (SystemArrow.comp θ f') (⟨(c i).1, x i⟩ :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres W0 hW0)))) = fun i =>
          occMap f' (c i) := by
    intro f'
    funext i
    refine Sigma.ext rfl (heq_of_eq ?_)
    change f'.onVertex (c i).1 (θ.onVertex (c i).1 (x i)) = f'.onVertex (c i).1 (c i).2
    rw [hx i]
  have e1 : ∀ (f' : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₁)),
      (fun i => occMap (SystemArrow.comp θ f') (⟨(c i).1, x i⟩ :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres W0 hW0)))) = fun i =>
          occMap f' (c i) := by
    intro f'
    funext i
    refine Sigma.ext rfl (heq_of_eq ?_)
    change f'.onVertex (c i).1 (θ.onVertex (c i).1 (x i)) = f'.onVertex (c i).1 (c i).2
    rw [hx i]
  rw [e0 f₀, e1 f₁] at H
  exact H

/-- **Lemma 6.5, testing sentence (`general_lemma_6_5_testing`)** (aec.tex 2634), for a natural
presentation `N`, with one bound `g` for every level: from Proposition 6.3 and Lemma 6.4. -/
theorem general_lemma_6_5_testing (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (fs : W.template.FiniteSupport)
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} (N : NaturalPresentation W fs Adm) :
    ∃ g : Cardinal.{u} → Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible),
      TestingBoundAt W fs C g (N.atLevel hμ) := by
  obtain ⟨g, hmono, hle, -, hg⟩ := general_proposition_6_3 hW fs N
  refine ⟨fun σ => g σ ⊔ σ ⊔ labelSup fs, fun {μ} hμ => ⟨fun a b h => sup_le_sup_right
    (sup_le_sup (hmono h) h) _, fun σ => le_sup_right.trans le_sup_left, ?_⟩⟩
  intro hμC hμ0 hlab I _ _ _ hI
  exact general_65_testing_padded hW C N hμC hμ0 hlab
    (fun hI' => general_65_testing_wellOrdered hW C N hg hμC hμ0 hlab hI') hI

/-- `pushOcc` is the image under the arrow of `PresentationData.arrow`. -/
theorem PresentationData.occMap_arrow_eq_pushOcc (G : PresentationData W fs μ hμ Adm) {I J : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder J] [Nonempty J] [Fact (Adm J)]
      (slot : I ↪o J) (hI : #I = μ)
    (hJ : #J = μ)
    (arr : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ (G.pres J hJ)))
    (hspec : ∀ v x, arr.onVertex v (G.e I hI v x) = G.e J hJ v ((W.template.onOrder
      slot).onVertex v x))
    (c : Occurrence K S (W.asSystem hμ (G.pres I hI))) :
    occMap arr c = G.pushOcc slot hI hJ c := by
  obtain ⟨v, y⟩ := c
  have h := hspec v ((G.e I hI v).symm y)
  rw [Language.Equiv.apply_symm_apply] at h
  simp only [occMap, PresentationData.pushOcc]
  rw [h]

/-- Moving along `s` and then `t` is moving along `s.trans t`. -/
theorem PresentationData.pushOcc_comp (G : PresentationData W fs μ hμ Adm) {I J P : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder J] [Nonempty J] [Fact (Adm J)]
      [LinearOrder P] [Nonempty P] [Fact (Adm P)]
    (s : I ↪o J) (t : J ↪o P) (hI : #I = μ) (hJ : #J = μ) (hP : #P = μ)
    (c : Occurrence K S (W.asSystem hμ (G.pres I hI))) :
    G.pushOcc t hJ hP (G.pushOcc s hI hJ c) = G.pushOcc (s.trans t) hI hP c := by
  obtain ⟨v, y⟩ := c
  have h1 := Language.Equiv.symm_apply_apply (G.e J hJ v)
    (((W.template.onOrder s).onVertex v) ((G.e I hI v).symm y))
  have h2 := W.template.onOrder_comp s t v ((G.e I hI v).symm y)
  simp only [PresentationData.pushOcc]
  refine congrArg (Sigma.mk v) ?_
  erw [h1, h2]
  rfl

/-- **Diagram equality transports equalities of entries (`diagEq_entry_eq`).** At one level, equal
  diagrams
are carried by a structural isomorphism (`diagram_iso`), which is a map of the lists. -/
theorem diagEq_entry_eq {X Y : W.Object μ hμ} {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ X)) (ys : α → Occurrence K S (W.asSystem hμ Y))
    (hα : #α < μ) (h : W.DiagramEq (X := X) (Y := Y) xs ys) {i j : α} (hij : xs i = xs j) :
    ys i = ys j := by
  obtain ⟨θ, -, hθ⟩ := (W.diagram_iso X Y xs ys hα).1 h
  rw [hθ i, hθ j, hij]

/-- **Local diagrams with frozen data (`general_64_frozen_local`).** If `prev` in `G(K)` lifts `jl`
  in `B`
over `f : G(I) → B` along `s : I ↪o K`, then every bounded list of parameters drawn from `G(I)`
(moved by
`f`, resp. pushed along `s`) and from the frozen entries (`jl`, resp. `prev`) has the same diagram
in `B` and
in `G(K)`. -/
theorem general_64_frozen_local (G : PresentationData W fs μ hμ Adm) {I Kp : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder Kp] [Nonempty Kp] [Fact (Adm Kp)]
    (s : I ↪o Kp) (hI : #I = μ) (hK : #Kp = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B))
    {β : Type u} (hβ : #β < μ) (jl : β → Occurrence K S (W.asSystem hμ B))
    (prev : β → Occurrence K S (W.asSystem hμ (G.pres Kp hK)))
    (hlift : G.Lifts s hI hK f jl prev) (hμ0 : ℵ₀ < μ) {γ : Type u} (hγ : #γ < μ)
    (p : γ → Occurrence K S (W.asSystem hμ (G.pres I hI)) ⊕ β) :
    W.DiagramEq (X := B) (Y := G.pres Kp hK)
      (fun i => Sum.elim (fun c => occMap f c) jl (p i))
      (fun i => Sum.elim (fun c => G.pushOcc s hI hK c) prev (p i)) := by
  classical
  let δ : Type u := {q : γ × Occurrence K S (W.asSystem hμ (G.pres I hI)) // p q.1 = Sum.inl q.2}
  let c : δ → Occurrence K S (W.asSystem hμ (G.pres I hI)) := fun q => q.val.2
  have hδ : #δ < μ := by
    refine lt_of_le_of_lt (mk_le_of_injective (f := fun q : δ => q.val.1) ?_) hγ
    rintro ⟨⟨i, x⟩, hx⟩ ⟨⟨i', x'⟩, hx'⟩ (h : i = i')
    subst h
    have : x = x' := Sum.inl_injective (hx.symm.trans hx')
    subst this
    rfl
  let φ : γ → δ ⊕ β := fun i =>
    match hpi : p i with
    | Sum.inl x => Sum.inl ⟨(i, x), hpi⟩
    | Sum.inr y => Sum.inr y
  have hsum : #(δ ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le hδ hβ
  have H := diagEq_comp_map φ _ _ hsum hγ (hlift c hδ)
  have e1 : (fun i => Sum.elim (fun i => occMap f (c i)) jl (φ i)) =
      fun i => Sum.elim (fun c => occMap f c) jl (p i) := by
    funext i
    simp only [φ]
    split <;> simp_all [c]
  have e2 : (fun i => Sum.elim (fun i => G.pushOcc s hI hK (c i)) prev (φ i)) =
      fun i => Sum.elim (fun c => G.pushOcc s hI hK c) prev (p i) := by
    funext i
    simp only [φ]
    split <;> simp_all [c]
  rw [e1, e2] at H
  exact H

/-- **Lemma 6.4 with bounded frozen data (`general_64_frozen`).** Paper (aec.tex 2630): "The same
  assertion
holds with bounded frozen data, after adding its size to σ." With Lemma 12.6's retention (aec.tex
4905: "Any
specified bounded old entries of z* are retained as actual entries of z"). Here the frozen data is
a tuple
`prev` of `G(K)` lifting `jl` over `f : G(I) → B` along `s : I ↪o K`; a longer tuple `jl'`
extending `jl`
(along `ι`) is lifted by a tuple `z` of an order enlargement `J'` of `K`, retaining `prev` as
actual entries.
Proof: local placements by saturation in `G(K)` over the frozen data (`general_64_frozen_local`),
the padded
compact placement (`PlacementRel.padded_compact_placement`, no well-order on `K`) at a test size `κ
≥ g σ`
with the closure of `C.tail` (`general_tail_pad_closed`), then the testing bound for all bounded
lists. -/
theorem general_64_frozen (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ)
    {Kp : Type u} [LinearOrder Kp] [Nonempty Kp] [Fact (Adm Kp)] (hK : #Kp = μ) (s : I ↪o Kp)
    {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B) f)
    {β β' : Type u} (hβ : #β < μ) (hβ' : #β' < μ)
    (jl : β → Occurrence K S (W.asSystem hμ B)) (jl' : β' → Occurrence K S (W.asSystem hμ B))
    (ι : β → β') (hι : ∀ x, jl' (ι x) = jl x)
    (prev : β → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres Kp hK)))
    (hlift : (N.atLevel hμ).Lifts s hI hK f jl prev) :
    ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J') (_ : Fact (Adm J')) (hJ' : #J' = μ)
      (slot : Kp ↪o J') (z : β' → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ'))),
      (N.atLevel hμ).Lifts (s.trans slot) hI hJ' f jl' z ∧
        ∀ x, z (ι x) = (N.atLevel hμ).pushOcc slot hK hJ' (prev x) := by
  classical
  let G := N.atLevel hμ
  have hel : μ ∈ C.P.eligible := (hμC.2.1 ℵ₀ le_rfl hμ0).1.1
  -- the label bound `b`
  obtain ⟨b, hbμ, hb⟩ : ∃ b : Cardinal.{u}, b < μ ∧ ∀ v, #(fs.Lab v) ≤ b := by
    rcases isEmpty_or_nonempty S.Vertex with hv | hv
    · exact ⟨0, lt_trans aleph0_pos hμ0, fun v => (hv.false v).elim⟩
    · have := S.vertexFinite
      obtain ⟨v0, hv0⟩ := exists_eq_ciSup_of_finite (f := fun v => #(fs.Lab v))
      exact ⟨_, hlab v0, fun v => hv0 ▸ le_ciSup (f := fun v =>
        #(fs.Lab v)) (Set.finite_range _).bddAbove v⟩
  let σ : Cardinal.{u} := max #β' ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσμ : σ < μ := max_lt hβ' hμ0
  have hβ'σ : #β' ≤ σ := le_max_left _ _
  let bK : Cardinal.{u} := max (ls K) ℵ₀
  obtain ⟨hbK, -⟩ := general_tail_pad_closed C hμC hσ hσμ hσμ
  let κ : Cardinal.{u} := g σ + σ + b + bK
  have hgσ : g σ < μ := hclosed σ hσ hσμ
  have hκμ : κ < μ :=
    add_lt_of_lt hμ0.le (add_lt_of_lt hμ0.le (add_lt_of_lt hμ0.le hgσ hσμ) hbμ) hbK
  have hgκ : g σ ≤ κ := (le_self_add.trans le_self_add).trans le_self_add
  have hσκ : σ ≤ κ := ((le_add_self : σ ≤ g σ + σ).trans le_self_add).trans le_self_add
  have hbκ' : b ≤ κ := (le_add_self : b ≤ g σ + σ + b).trans le_self_add
  have hbKκ : bK ≤ κ := le_add_self
  have hκinf : ℵ₀ ≤ κ := hσ.trans hσκ
  have hγμ : infra69PadRecursion σ bK κ (Order.succ σ).ord < μ :=
    (general_tail_pad_closed C hμC hσ hσμ hκμ).2
  have hγκ : κ ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord :=
    infra_69_pad_recursion_ge_start σ bK κ _
  have hG : ∀ {γ : Type u}, #γ ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord → #γ < μ :=
    fun hγ => hγ.trans_lt hγμ
  have hlen : ∀ {γ : Type u}, #γ < μ → #(β' ⊕ γ) < μ := fun {γ} hγ => by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le hβ' hγ
  have hlab' : #(SigLab fs) ≤ κ := by
    have := S.vertexFinite
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) fun v => (hb v).trans hbκ').trans ?_
    rw [sum_const']
    exact (mul_le_mul' ((mk_lt_aleph0 S.Vertex).le.trans hκinf) le_rfl).trans
      (mul_eq_self hκinf).le
  -- parameters: `G(I)` and the frozen entries
  let A : Type u := Occurrence K S (W.asSystem hμ (G.pres I hI)) ⊕ β
  let val : A → Occurrence K S (W.asSystem hμ (G.pres Kp hK)) :=
    Sum.elim (fun c => G.pushOcc s hI hK c) prev
  let hv : A → Occurrence K S (W.asSystem hμ B) := Sum.elim (fun c => occMap f c) jl
  have hloc0 : ∀ {γ : Type u} (hγ : #γ < μ) (p : γ → A),
      W.DiagramEq (X := B) (Y := G.pres Kp hK) (fun i => hv (p i)) (fun i => val (p i)) :=
    fun hγ p => general_64_frozen_local G s hI hK f hβ jl prev hlift hμ0 hγ p
  choose rep hrep using N.exists_termRep hμ Kp hK
  let repA : A → SupportTerm (SigLab fs) (sigArity fs) Kp := fun a => rep (val a)
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans hμ0
  obtain ⟨θ, hθ, -⟩ := (W.diagram_iso B (N.pres hμ Kp hK) _ _ h0).1
    (W.diagram_empty B (N.pres hμ Kp hK))
  let Lp : ∀ {γ : Type u}, (γ → A) → β' ⊕ γ → Occurrence K S (W.asSystem hμ B) :=
    fun p => Sum.elim jl' (fun i => hv (p i))
  let q : ∀ {γ : Type u}, #γ ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord → (γ → A) →
      β' ⊕ γ → SupportTerm (SigLab fs) (sigArity fs) Kp :=
    fun _ p c => rep (occMap θ (Lp p c))
  have hθL : ∀ {γ : Type u} (hγ : #γ ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord) (p : γ →
    A),
      W.DiagramEq (X := B) (Y := N.pres hμ Kp hK) (Lp p) (fun c => N.occ hμ Kp hK (q hγ p c)) :=
    fun hγ p => (W.diagram_iso _ _ _ _ (hlen (hG hγ))).2 ⟨θ, hθ, fun c => hrep _⟩
  let refl : Kp ↪o Kp := (OrderIso.refl Kp).toOrderEmbedding
  have hcoh' : ∀ {γ γ' : Type u} (hγ : #γ ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord)
      (hγ' : #γ' ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord) (p : γ → A) (ι' : γ' → γ),
      N.placementRel.R (fun i => q hγ p (Sum.map id ι' i)) (q hγ' (fun b => p (ι' b))) := by
    intro γ γ' hγ hγ' p ι'
    change N.NatDiag _ _
    refine N.natDiag_of_diagramEq _ _ hμ hμ Kp Kp hK hK (hlen (hG hγ')) (hlen (hG hγ')) refl refl ?_
    simp only [refl, SupportTerm.along_refl]
    have h1 := diagEq_comp_map (Sum.map id ι') _ _ (hlen (hG hγ)) (hlen (hG hγ')) (hθL hγ p)
    have e : (fun i => Lp p (Sum.map id ι' i)) = Lp (fun b => p (ι' b)) := by
      funext i; cases i <;> rfl
    rw [e] at h1
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ h1) (hθL hγ' (fun b => p (ι' b)))
  have hloc : ∀ {γ : Type u} (hγ : #γ ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord)
    (p : γ → A),
      ∃ P : Placement (SigLab fs) (sigArity fs) Kp β',
        N.placementRel.R (P.joint (fun b => repA (p b))) (q hγ p) := by
    intro γ hγ p
    obtain ⟨zs, hzs1, hzs2⟩ := general_615_saturated_in_object hW C hμC hμ0 (N.pres hμ Kp hK) B
      (fun i => val (p i)) (fun i => hv (p i)) (Sum.elim (fun i => hv (p i)) jl') (hG hγ) hβ'
      (fun _ => rfl) (W.diagram_symm _ _ _ _ (hloc0 (hG hγ) p))
    let z0 : β' → Occurrence K S (W.asSystem hμ (N.pres hμ Kp hK)) := fun a => zs (Sum.inr a)
    have hzs : zs = Sum.elim (fun i => val (p i)) z0 := by
      funext c; rcases c with i | a
      · exact hzs1 i
      · rfl
    rw [hzs] at hzs2
    have hz0 : W.DiagramEq (X := N.pres hμ Kp hK) (Y := B) (Sum.elim z0 (fun i =>
      val (p i))) (Lp p) :=
      (diagEq_sumComm _ _ _ _).1 hzs2
    refine ⟨{ J := Kp, f := refl, z := fun a => rep (z0 a) }, ?_⟩
    change N.NatDiag _ _
    refine N.natDiag_of_diagramEq _ _ hμ hμ Kp Kp hK hK (hlen (hG hγ)) (hlen (hG hγ)) refl refl ?_
    have hj : (fun c => N.occ hμ Kp hK (SupportTerm.along refl
        (Placement.joint { J := Kp, f := refl, z := fun a => rep (z0 a) }
          (fun b => repA (p b)) c))) = Sum.elim z0 (fun i => val (p i)) := by
      funext c
      rcases c with a | i
      · change N.occ hμ Kp hK (SupportTerm.along refl (rep (z0 a))) = z0 a
        rw [SupportTerm.along_refl]; exact hrep _
      · change N.occ hμ Kp hK (SupportTerm.along refl (SupportTerm.along refl (rep (val (p i))))) =
        val (p i)
        rw [SupportTerm.along_refl, SupportTerm.along_refl]; exact hrep _
    rw [hj]
    simp only [refl, SupportTerm.along_refl]
    exact W.diagram_trans _ _ _ _ _ _ hz0 (hθL hγ p)
  obtain ⟨P, hP⟩ := N.placementRel.padded_compact_placement repA σ bK κ hσ hβ'σ (le_max_right _ _)
    hσκ hbKκ hlab' q hcoh' hloc
  obtain ⟨J', _, _, _, hJ', slot, incl, z', hslot, hz'⟩ := N.exists_adm_hull hK hμ0 P.f hβ' P.z
  -- all prescriptions through the test size `κ`
  have hmain : ∀ {γ : Type u} (hγk : #γ ≤ κ) (p : γ → A),
      W.DiagramEq (X := B) (Y := G.pres J' hJ') (Lp p)
        (Sum.elim (fun a => N.occ hμ J' hJ' (z' a)) (fun i =>
          G.pushOcc slot hK hJ' (val (p i)))) := by
    intro γ hγk p
    have hγ : #γ ≤ infra69PadRecursion σ bK κ (Order.succ σ).ord := hγk.trans hγκ
    have hPβ : N.NatDiag (P.joint (fun b => repA (p b))) (q hγ p) := hP hγk p
    let jt : β' ⊕ γ → SupportTerm (SigLab fs) (sigArity fs) J' :=
      Sum.elim z' (fun b => SupportTerm.along slot (repA (p b)))
    have hjt : P.joint (fun b => repA (p b)) = fun c => SupportTerm.along incl (jt c) := by
      funext c
      rcases c with a | b
      · exact (hz' a).symm
      · exact SupportTerm.ext_of_label_eq rfl fun k => (hslot _).symm
    have hq : q hγ p = fun c => SupportTerm.along refl (q hγ p c) := by
      funext c; exact (SupportTerm.along_refl _).symm
    rw [hjt, hq] at hPβ
    have H := N.natDiag_of_along jt (q hγ p) incl refl hPβ hμ hμ J' Kp hJ' hK (hlen (hG hγ))
      (hlen (hG hγ)) (OrderIso.refl J').toOrderEmbedding refl
    simp only [refl, SupportTerm.along_refl] at H
    have hjtocc : (fun c => (N.occ hμ J' hJ' (jt c) :
          Occurrence K S (W.asSystem hμ (G.pres J' hJ')))) =
        Sum.elim (fun a => (N.occ hμ J' hJ' (z' a) : Occurrence K S (W.asSystem hμ (G.pres J'
          hJ'))))
          (fun i => G.pushOcc slot hK hJ' (val (p i))) := by
      funext c
      rcases c with a | i
      · rfl
      · exact (G.pushOcc_term slot hK hJ' _ _).symm.trans
          (congrArg (fun o => G.pushOcc slot hK hJ' o) (hrep (val (p i))))
    rw [hjtocc] at H
    exact W.diagram_trans _ _ _ _ _ _ (hθL hγ p) (W.diagram_symm _ _ _ _ H)
  let z : β' → Occurrence K S (W.asSystem hμ (G.pres J' hJ')) := fun a => N.occ hμ J' hJ' (z' a)
  refine ⟨J', inferInstance, inferInstance, inferInstance, hJ', slot, z, ?_, ?_⟩
  · obtain ⟨arr, harr, hspec⟩ := G.arrow I J' (s.trans slot) hI hJ'
    intro γ₀ c₀ hc₀
    have H0 := (hg.2.2 hμC hμ0 hlab hI f arr hf harr hσ hgσ hβ'σ jl' z).mpr (fun {γ} c hcγ => by
      have H := hmain (hcγ.trans hgκ) (fun i => Sum.inl (c i))
      have e1 : (fun i => G.pushOcc slot hK hJ' (val (Sum.inl (c i)))) = fun i =>
        occMap arr (c i) := by
        funext i
        change G.pushOcc slot hK hJ' (G.pushOcc s hI hK (c i)) = _
        rw [PresentationData.pushOcc_comp,
          PresentationData.occMap_arrow_eq_pushOcc G (s.trans slot) hI hJ' arr hspec]
      rw [e1] at H
      exact (diagEq_sumComm _ _ _ _).1 H) c₀ hc₀
    have e2 : (fun i => occMap arr (c₀ i)) = fun i => G.pushOcc (s.trans slot) hI hJ' (c₀ i) :=
      funext fun i => PresentationData.occMap_arrow_eq_pushOcc G (s.trans slot) hI hJ' arr hspec
        (c₀ i)
    rw [e2] at H0
    exact H0
  · intro x
    have H := hmain (γ := PUnit.{u + 1}) (by rw [mk_punit]; exact one_le_aleph0.trans hκinf)
      (fun _ => Sum.inr x)
    have hlen1 : #(β' ⊕ PUnit.{u + 1}) < μ := hlen (by rw [mk_punit]; exact one_lt_aleph0.trans hμ0)
    exact diagEq_entry_eq _ _ hlen1 H (i := Sum.inl (ι x)) (j := Sum.inr PUnit.unit) (hι x)

/-- **Lemma 6.5 for a scheme (`general_lemma_6_5`), existence of the placed comparison.** Paper
(aec.tex 2634): "Suppose A → N is an arrow between same-level objects and v is a bounded tuple in
N. Its
diagrams over bounded subsets of A have a placed comparison over a well-ordered presentation of A.
This
comparison is unique as a diagram over all of A. Two such actual tuples have equal comparisons if
and
only if their diagrams agree over queries in A of size at most g(|v| + ℵ₀). The conclusion also
holds over
any natural parameter layout for which the same coherent local diagrams are given." Existence: a
bounded
tuple `d` of a same-level extension `f : G(I) → B` is realized, with the same diagrams over every
bounded
list of `G(I)`, by a tuple `z*` of `G(J*)` for an order enlargement `J*` of `I` (`G.Lifts`).
Uniqueness
and the testing clause are `TestingBound`. Proof: Lemma 6.4 with the host `B` for every parameter
list
(coherence is trivial), at `χ` above `g σ`, then Proposition 6.3 for all bounded lists. -/
theorem general_lemma_6_5 (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ) {I : Type u} [LinearOrder I] [Nonempty I]
      [Fact (Adm I)] (hI : #I = μ)
 {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B) f)
    {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) {α : Type u} (hα : #α ≤ σ)
    (d : α → Occurrence K S (W.asSystem hμ B)) :
    ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J') (_ : Fact (Adm J')) (hJ' : #J' = μ)
      (slot : I ↪o J')
      (z : α → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ'))),
        (N.atLevel hμ).Lifts slot hI hJ' f d z := by
  have hel : μ ∈ C.P.eligible := (hμC.2.1 ℵ₀ le_rfl hμ0).1.1
  have hsl := hel.1.working.strongLimit
  -- the label bound `b`
  obtain ⟨b, hbμ, hb⟩ : ∃ b : Cardinal.{u}, b < μ ∧ ∀ v, #(fs.Lab v) ≤ b := by
    rcases isEmpty_or_nonempty S.Vertex with hv | hv
    · exact ⟨0, lt_trans aleph0_pos hμ0, fun v => (hv.false v).elim⟩
    · have := S.vertexFinite
      obtain ⟨v0, hv0⟩ := exists_eq_ciSup_of_finite (f := fun v => #(fs.Lab v))
      exact ⟨_, hlab v0, fun v => hv0 ▸ le_ciSup (f := fun v =>
        #(fs.Lab v)) (Set.finite_range _).bddAbove v⟩
  let lam : Cardinal.{u} := g σ + σ + b
  have hlamμ : lam < μ := add_lt_of_lt hμ0.le (add_lt_of_lt hμ0.le (hclosed σ hσ hσμ) hσμ) hbμ
  have hσlam : σ ≤ lam := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hglam : g σ ≤ lam := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hblam : b ≤ lam := le_add_left le_rfl
  let χ : Cardinal.{u} := (2 : Cardinal.{u}) ^ lam
  have hχμ : χ < μ := hsl.isStrongPrelimit hlamμ
  have hlamχ : lam < χ := cantor lam
  have hpow : χ ^ σ = χ := by
    rw [← power_mul, mul_eq_left (hσ.trans hσlam) hσlam (ne_of_gt (aleph0_pos.trans_le hσ))]
  -- Lemma 6.4: the well-ordered case, or (aec.tex 4850) the padded clause at a test size `κ ≥ g σ`
  obtain ⟨J', _, _, _, hJ', slot, z, hz⟩ : ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J')
      (_ : Fact (Adm J')) (hJ' : #J' = μ) (slot : I ↪o J')
      (z : α → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J' hJ'))),
      ∀ {β : Type u}, #β ≤ g σ → ∀ (c : β →
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
        W.DiagramEq (X := B) (Y := (N.atLevel hμ).pres J' hJ')
          (Sum.elim d (fun b => occMap f (c b)))
          (Sum.elim z (fun b => (N.atLevel hμ).pushOcc slot hI hJ' (c b))) := by
    by_cases hwf : WellFoundedLT I
    · obtain ⟨J', i1, i2, i3, hJ', slot, z, hz⟩ :=
      general_64_wellOrdered hW C hμC hμ0 hlab N hI σ χ hσ
        (hσlam.trans_lt hlamχ) hχμ hpow (fun v => ((hb v).trans hblam).trans_lt hlamχ) hα
        (fun _ _ => B) (fun _ _ => f) (fun _ _ => hf) (fun _ _ => d)
        (fun {β β'} hβ hβ' p ι => by
          have heq : (fun i => Sum.elim d (fun b => occMap f (p b)) (Sum.map id ι i)) =
              Sum.elim d (fun b => occMap f (p (ι b))) := by
            funext i; cases i <;> rfl
          rw [heq]
          exact W.diagram_refl B _)
      exact ⟨J', i1, i2, i3, hJ', slot, z, fun hβ c => hz (hβ.trans (hglam.trans hlamχ.le)) c⟩
    · let κ : Cardinal.{u} := lam + max (ls K) ℵ₀
      obtain ⟨hbK, -⟩ := general_tail_pad_closed C hμC hσ hσμ hlamμ
      have hκμ : κ < μ := add_lt_of_lt hμ0.le hlamμ hbK
      have hcl := (general_tail_pad_closed C hμC hσ hσμ hκμ).2
      have hlamκ : lam ≤ κ := le_self_add
      obtain ⟨J', i1, i2, i3, hJ', slot, z, hz⟩ := general_64_padded hW C hμC hμ0 hlab N hI σ
        (max (ls K) ℵ₀) κ hσ (le_max_right _ _) (hσlam.trans hlamκ) (le_add_self)
        (fun v => (hb v).trans (hblam.trans hlamκ)) hcl hα
        (fun _ _ => B) (fun _ _ => f) (fun _ _ => hf) (fun _ _ => d)
        (fun {β β'} hβ hβ' p ι => by
          have heq : (fun i => Sum.elim d (fun b => occMap f (p b)) (Sum.map id ι i)) =
              Sum.elim d (fun b => occMap f (p (ι b))) := by
            funext i; cases i <;> rfl
          rw [heq]
          exact W.diagram_refl B _)
      exact ⟨J', i1, i2, i3, hJ', slot, z, fun {β} hβ c =>
        hz (hβ.trans_lt (hglam.trans_lt hlamμ)) (hβ.trans (hglam.trans hlamκ)) c⟩
  obtain ⟨arr, harr, hspec⟩ := (N.atLevel hμ).arrow I J' slot hI hJ'
  refine ⟨J', inferInstance, inferInstance, inferInstance, hJ', slot, z, fun {β} c hc => ?_⟩
  have key := (hg.2.2 hμC hμ0 hlab hI f arr hf harr hσ (hclosed σ hσ hσμ) hα d z).mpr
    (fun {β} c hcβ => (diagEq_sumComm _ _ _ _).mp (by
      have := hz hcβ c
      have e1 : (fun b => (N.atLevel hμ).pushOcc slot hI hJ' (c b)) = fun b => occMap arr (c b) :=
        funext fun b => (PresentationData.occMap_arrow_eq_pushOcc (N.atLevel hμ) slot hI hJ' arr
          hspec (c b)).symm
      rw [e1] at this
      exact this)) c hc
  have e1 : (fun b => occMap arr (c b)) = fun b => (N.atLevel hμ).pushOcc slot hI hJ' (c b) :=
    funext fun b => PresentationData.occMap_arrow_eq_pushOcc (N.atLevel hμ) slot hI hJ' arr hspec
      (c b)
  rw [e1] at key
  exact key

/-- **Theorem 6.6, necessity (`general_66_necessity`).** Paper (aec.tex 2643): an amalgam over `A`
  identifying
`v₀` and `v₁` makes "their diagrams agree on all parameter queries in A": permitted arrows preserve
diagrams
(`diagram_preserved`) and the two images coincide. -/
theorem general_66_necessity (_hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (_hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (_hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (_hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ) {I : Type u} [LinearOrder I] [Nonempty I]
      [Fact (Adm I)] (hI : #I = μ)
 {B₀ B₁ : W.Object μ hμ}
    (f₀ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₁))
    (_hf₀ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₀) f₀)
    (_hf₁ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₁) f₁) :
    ∀ {σ : Cardinal.{u}}, ℵ₀ ≤ σ → σ < μ → ∀ {α : Type u}, #α ≤ σ →
      ∀ (d₀ : α → Occurrence K S (W.asSystem hμ B₀)) (d₁ : α → Occurrence K S (W.asSystem hμ B₁)),
        (∃ (Z : W.Object μ hμ) (g₀ : SystemArrow K S (W.asSystem hμ B₀) (W.asSystem hμ Z))
            (g₁ : SystemArrow K S (W.asSystem hμ B₁) (W.asSystem hμ Z)),
            W.permitted (X := B₀) (Y := Z) g₀ ∧ W.permitted (X := B₁) (Y := Z) g₁ ∧
            (∀ v x, g₀.onVertex v (f₀.onVertex v x) = g₁.onVertex v (f₁.onVertex v x)) ∧
            ∀ i, occMap g₀ (d₀ i) = occMap g₁ (d₁ i)) →
        ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
          #β ≤ g σ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (c i)) d₀) (Sum.elim (fun i => occMap f₁ (c i)) d₁) := by
  intro σ hσ hσμ α hα d₀ d₁ hZ β c hc
  obtain ⟨Z, g₀, g₁, hg₀, hg₁, hbase, hd⟩ := hZ
  have hlen : #(β ⊕ α) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμ0.le (hc.trans_lt (hclosed σ hσ hσμ)) (hα.trans_lt hσμ)
  have h0 := W.diagram_preserved B₀ Z g₀ hg₀
    (Sum.elim (fun i => occMap f₀ (c i)) d₀) hlen hlen
  have h1 := W.diagram_preserved B₁ Z g₁ hg₁
    (Sum.elim (fun i => occMap f₁ (c i)) d₁) hlen hlen
  have heq : (fun i => (⟨(Sum.elim (fun i => occMap f₀ (c i)) d₀ i).1,
        g₀.onVertex _ (Sum.elim (fun i =>
          occMap f₀ (c i)) d₀ i).2⟩ : Occurrence K S (W.asSystem hμ Z))) =
      fun i => ⟨(Sum.elim (fun i => occMap f₁ (c i)) d₁ i).1,
        g₁.onVertex _ (Sum.elim (fun i => occMap f₁ (c i)) d₁ i).2⟩ := by
    funext i
    rcases i with i | i
    · change occMap g₀ (occMap f₀ (c i)) = occMap g₁ (occMap f₁ (c i))
      exact congrArg (fun y => (⟨(c i).1,
        y⟩ : Occurrence K S (W.asSystem hμ Z))) (hbase (c i).1 (c i).2)
    · exact hd i
  rw [heq] at h0
  exact W.diagram_trans _ _ _ _ _ _ h0 (W.diagram_symm _ _ _ _ h1)

/-- **Lemma 6.14 step (`general_615_supports`).** Paper, Lemma 12.6 proof: "Let T* be the chosen
  supporting
positions of z* in J*." "Assume also that these labels represent every element of G(J)" (Prop
6.15), i.e.
`fs.realize_surjective`: every bounded tuple of `G(J')` is a list of terms with at most
`max(#α, ℵ₀)` supporting positions. -/
theorem general_615_supports (G : PresentationData W fs μ hμ Adm) {J' : Type u} [LinearOrder J']
    [Nonempty J'] [Fact (Adm J')] (hJ' : #J' = μ) {α : Type u}
    (z : α → Occurrence K S (W.asSystem hμ (G.pres J' hJ'))) :
    ∃ (T : Set J') (t : ∀ i, SupportTerm (fs.Lab (z i).1) (fs.arity (z i).1) J'),
      #T ≤ max #α ℵ₀ ∧ (∀ i a, (t i).pos a ∈ T) ∧
      ∀ i, G.e J' hJ' (z i).1 (fs.realize (z i).1 (t i)) = (z i).2 := by
  classical
  have hsurj := fun i => fs.realize_surjective (I := J') (z i).1
    ((G.e J' hJ' (z i).1).symm (z i).2)
  choose t ht using hsurj
  refine ⟨Set.range (fun p : (Σ i, Fin (fs.arity (z i).1 (t i).label)) => (t p.1).pos p.2), t,
    ?_, fun i a => ⟨⟨i, a⟩, rfl⟩, fun i => by rw [ht i]; simp⟩
  refine mk_range_le.trans ?_
  have hinj : Function.Injective
      (fun p : (Σ i, Fin (fs.arity (z i).1 (t i).label)) => ((p.1,
        ULift.up p.2.val) : α × ULift.{u} ℕ)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hab⟩ := h
    have : a = b := Fin.ext (congrArg ULift.down hab)
    subst this
    rfl
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_prod, lift_id, lift_id, mk_uLift, mk_nat, lift_aleph0]
  exact (mul_le_max _ _).trans (by simp)

/-- **Order amalgam of bounded size (`infra_615_order_amalgam`).** Paper, Lemma 6.4 use in the
  proof of
Lemma 12.6 and in Lemma 7.5 ("amalgamate their support orders over I", aec.tex 2870): two orders
over a common
suborder `I` embed into one order by maps agreeing on `I`; keeping only the union of the two images
bounds
its cardinality by `#J₁ + #J₂`. -/
theorem infra_615_order_amalgam {I J₁ J₂ : Type u} [LinearOrder I] [LinearOrder J₁]
    [LinearOrder J₂] [Nonempty J₁] (s₁ : I ↪o J₁) (s₂ : I ↪o J₂) :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : Nonempty L) (ι₁ : J₁ ↪o L) (ι₂ : J₂ ↪o L),
      (∀ i, ι₁ (s₁ i) = ι₂ (s₂ i)) ∧ #L ≤ #J₁ + #J₂ := by
  obtain ⟨L0, linL0, F, H, hFH⟩ := exists_linearOrder_amalgam s₁ s₂
  classical
  let U : Set L0 := Set.range F ∪ Set.range H
  have hne : Nonempty ↥U := ⟨⟨F (Classical.arbitrary J₁), Or.inl ⟨_, rfl⟩⟩⟩
  refine ⟨↥U, inferInstance, hne,
    OrderEmbedding.ofStrictMono (fun x => ⟨F x, Or.inl ⟨x, rfl⟩⟩) (fun a b h => F.strictMono h),
    OrderEmbedding.ofStrictMono (fun x => ⟨H x, Or.inr ⟨x, rfl⟩⟩) (fun a b h => H.strictMono h),
    fun i => ?_, ?_⟩
  · apply Subtype.ext
    exact hFH i
  · exact (mk_union_le _ _).trans (add_le_add mk_range_le mk_range_le)

/-- **Support closure for the shift (`general_615_move_tests`).** Paper, Lemma 12.6: "By Lemma
  6.14, there is
a bounded S ⊆ J ∖ V containing the supports ... Given a list Q of at most χ positions in J ∖ V and
at most χ
positions R in S, one can move Q to a list in S, preserving all order comparisons and equalities
relative to R
and T*, as well as its side of V." Here `J*` is an amalgam order containing `Jt` (via `ι`) and the
supports
`T*`; the colour records membership in `ι(Jt)` and the side of `Vs`. The moved list stays in `Jt`
and keeps
both its side of `Vs` and its order pattern relative to `R` and `T*`. -/
theorem general_615_move_tests {Jt Js : Type u} [LinearOrder Jt] [LinearOrder Js] (ι : Jt ↪o Js)
    (Vs : Set Jt) (χ : Cardinal.{u}) (hχ : ℵ₀ ≤ χ) {τ : Type u} (Tstar : τ → Js) (hτ : #τ ≤ χ) :
    ∃ S : Set Js, #S ≤ (2 : Cardinal.{u}) ^ χ ∧ (∀ t, Tstar t ∈ S) ∧
      ∀ {κ : Type u}, #κ ≤ χ → ∀ (p : κ → Js), (∀ i, p i ∈ S) →
        ∀ {ρ : Type u}, #ρ ≤ χ → ∀ (q : ρ → Jt),
          ∃ q' : ρ → Jt, (∀ i, ι (q' i) ∈ S) ∧
            SameOrderDiagram (Sum.elim (Sum.elim p Tstar) (fun i => ι (q i)))
              (Sum.elim (Sum.elim p Tstar) (fun i => ι (q' i))) ∧
            ∀ i, ((∀ a ∈ Vs, q i < a) ↔ ∀ a ∈ Vs, q' i < a) ∧
              ((∀ a ∈ Vs, a < q i) ↔ ∀ a ∈ Vs, a < q' i) := by
  classical
  -- the colour: outside `ι(Jt)` (3), below `Vs` (0), above `Vs` (1), other (2)
  let color : Js → ℕ := fun x =>
    if h : ∃ y, ι y = x then
      (if ∀ a ∈ Vs, h.choose < a then 0 else if ∀ a ∈ Vs, a < h.choose then 1 else 2)
    else 3
  have hcol : ∀ y, color (ι y) =
      if ∀ a ∈ Vs, y < a then 0 else if ∀ a ∈ Vs, a < y then 1 else 2 := by
    intro y
    have h : ∃ y', ι y' = ι y := ⟨y, rfl⟩
    have hc : h.choose = y := ι.injective h.choose_spec
    simp only [color, dite_eq_left h, hc]
  have hcol3 : ∀ x, (∃ y, ι y = x) ↔ color x ≠ 3 := by
    intro x
    by_cases h : ∃ y, ι y = x
    · refine ⟨fun _ => ?_, fun _ => h⟩
      obtain ⟨y, rfl⟩ := h
      rw [hcol]
      split_ifs <;> decide
    · simp only [color, dite_eq_right h, ne_eq, not_true_eq_false, iff_false]
      exact h
  obtain ⟨S, -, hT, hS, hmain⟩ := lemma_6_14 color χ χ hχ le_rfl Tstar hτ (∅ : Set Js)
    (by simp)
  refine ⟨S, hS, hT, fun {κ} hκ p hp {ρ} hρ q => ?_⟩
  obtain ⟨q'', hq''S, hq''ord, hq''col⟩ := hmain hκ p hp hρ (fun i => ι (q i))
  have hex : ∀ i, ∃ y, ι y = q'' i := fun i =>
    (hcol3 _).2 (by rw [← hq''col i, hcol]; split_ifs <;> decide)
  choose q' hq' using hex
  refine ⟨q', fun i => by rw [hq']; exact hq''S i, ?_, fun i => ?_⟩
  · have e : (fun i => ι (q' i)) = q'' := funext hq'
    rw [e]; exact hq''ord
  · have h := hq''col i
    rw [← hq' i, hcol, hcol] at h
    by_cases hV : Vs.Nonempty
    · obtain ⟨a0, ha0⟩ := hV
      have hAB : ∀ y : Jt, (∀ a ∈ Vs, y < a) → ¬ ∀ a ∈ Vs, a < y := fun y h1 h2 =>
        lt_asymm (h1 a0 ha0) (h2 a0 ha0)
      have h1 := hAB (q i)
      have h2 := hAB (q' i)
      split_ifs at h <;> first | omega | tauto
    · have hV' : Vs = ∅ := Set.not_nonempty_iff_eq_empty.mp hV
      subst hV'
      simp

/-- **Realization over the support closure (`general_615_realize_over_S`).** Paper, Lemma 12.6: "The
subpresentation E(S ∪ V) is a strong submodel of E(J) and has cardinality µ. The complete list of
elements
generated by S is bounded, since the number of labels and |S| are below µ. Saturation for bounded
K-diagrams in
E(S ∪ V) therefore realizes the joint diagram of z* with this entire list, producing z. The diagram
on that
parameter list is the same in both presentations by naturalness." For `SU = S ∪ V ⊆ Jt` of size
`µ`, the bounded
tuple `z*` of `G(Js)` is realized by `z` of `G(Jt)` (through `G(SU)`) with the same joint diagram
over every
bounded family of terms with positions in `S`; moreover `z` is represented by terms with at most
`max(#α, ℵ₀)` supporting positions inside `S ∪ V` ("Choose representations of z using positions T ⊆
S ∪ V"). -/
theorem general_615_realize_over_S (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (G : PresentationData W fs μ hμ Adm) {Jt Js : Type u} [LinearOrder Jt] [Nonempty Jt]
      [Fact (Adm Jt)]
    [LinearOrder Js] [Nonempty Js] [Fact (Adm Js)] (hJt : #Jt = μ) (hJs : #Js = μ) (ι : Jt ↪o Js)
    (SU : Set Jt) (hSU : #SU = μ) [Fact (Adm ↥SU)] (Sc : Set Jt) (hS : #Sc < μ) (hSsub : Sc ⊆ SU)
    {α : Type u} (hα : #α < μ) (zs : α → Occurrence K S (W.asSystem hμ (G.pres Js hJs))) :
    ∃ z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt)),
      (∃ (T : Set Jt) (tz : ∀ i, SupportTerm (fs.Lab (z i).1) (fs.arity (z i).1) Jt),
        #T ≤ max #α ℵ₀ ∧ T ⊆ SU ∧ (∀ i a, (tz i).pos a ∈ T) ∧
        ∀ i, G.e Jt hJt (z i).1 (fs.realize (z i).1 (tz i)) = (z i).2) ∧
      ∀ {Λ : Type u}, #Λ < μ → ∀ (v : Λ → S.Vertex)
        (t : ∀ l, SupportTerm (fs.Lab (v l)) (fs.arity (v l)) Jt), (∀ l a, (t l).pos a ∈ Sc) →
        W.DiagramEq (X := G.pres Jt hJt) (Y := G.pres Js hJs)
          (Sum.elim (fun l => ⟨v l, G.e Jt hJt (v l) (fs.realize (v l) (t l))⟩) z)
          (Sum.elim (fun l => G.pushOcc ι hJt hJs
              ⟨v l, G.e Jt hJt (v l) (fs.realize (v l) (t l))⟩) zs) := by
  classical
  have hμpos : 0 < μ := aleph0_pos.trans hμ0
  have : Nonempty ↥SU := by
    rw [← Cardinal.mk_ne_zero_iff, hSU]; exact hμpos.ne'
  have hU : #↥SU = μ := hSU
  let incl : ↥SU ↪o Jt := OrderEmbedding.subtype (· ∈ SU)
  let incl2 : ↥SU ↪o Js := incl.trans ι
  let inc : ↥Sc ↪o ↥SU :=
    OrderEmbedding.ofStrictMono (fun x => ⟨x.val, hSsub x.property⟩) (fun a b h => h)
  obtain ⟨a₁, ha₁, hs₁⟩ := G.arrow ↥SU Jt incl hU hJt
  obtain ⟨a₂, ha₂, hs₂⟩ := G.arrow ↥SU Js incl2 hU hJs
  obtain ⟨b, hbμ, hb⟩ : ∃ b : Cardinal.{u}, b < μ ∧ ∀ v, #(fs.Lab v) ≤ b := by
    rcases isEmpty_or_nonempty S.Vertex with hv | hv
    · exact ⟨0, hμpos, fun v => (hv.false v).elim⟩
    · have := S.vertexFinite
      obtain ⟨v0, hv0⟩ := exists_eq_ciSup_of_finite (f := fun v => #(fs.Lab v))
      exact ⟨_, hlab v0, fun v => hv0 ▸ le_ciSup (f := fun v =>
        #(fs.Lab v)) (Set.finite_range _).bddAbove v⟩
  let Λ0 : Type u := Σ v : S.Vertex, SupportTerm (fs.Lab v) (fs.arity v) ↥Sc
  have hterm : ∀ v, #(SupportTerm (fs.Lab v) (fs.arity v) ↥Sc) ≤ b * max ℵ₀ #↥Sc := by
    intro v
    have hinj : Function.Injective
        (fun t : SupportTerm (fs.Lab v) (fs.arity v) ↥Sc =>
          ((t.label, List.ofFn t.pos) : fs.Lab v × List ↥Sc)) := by
      rintro ⟨l1, p1, m1⟩ ⟨l2, p2, m2⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := List.ofFn_injective h
      subst this
      rfl
    refine (mk_le_of_injective hinj).trans ?_
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_mul' (hb v) (mk_list_le_max _)
  have := S.vertexFinite
  have hΛ0 : #Λ0 < μ := by
    have h1 : #Λ0 ≤ #S.Vertex * (b * max ℵ₀ #↥Sc) := by
      rw [mk_sigma]
      refine (sum_le_sum _ (fun _ => b * max ℵ₀ #↥Sc) hterm).trans ?_
      rw [sum_const']
    exact h1.trans_lt (mul_lt_of_lt hμ0.le ((mk_lt_aleph0 _).trans_le hμ0.le)
      (mul_lt_of_lt hμ0.le hbμ (max_lt hμ0 hS)))
  have hsumα : ∀ {Γ : Type u}, #Γ < μ → #(Γ ⊕ α) < μ := fun {Γ} hΓ => by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le hΓ hα
  let L : Λ0 → Occurrence K S (W.asSystem hμ (G.pres ↥SU hU)) := fun l =>
    ⟨l.1, G.e ↥SU hU l.1 (fs.realize l.1 ⟨l.2.label, fun a => inc (l.2.pos a),
      inc.strictMono.comp l.2.increasing⟩)⟩
  have hbase := W.diagram_preserved (G.pres ↥SU hU) (G.pres Js hJs) a₂ ha₂ L hΛ0 hΛ0
  obtain ⟨zs', hzs'1, hzs'2⟩ := general_615_saturated_in_object hW C hμC hμ0
    (G.pres ↥SU hU) (G.pres Js hJs) L (fun l => occMap a₂ (L l))
    (Sum.elim (fun l => occMap a₂ (L l)) zs) hΛ0 hα (fun _ => rfl) hbase
  obtain ⟨TU, tU, hTUc, hTUpos, hTUreal⟩ := general_615_supports G hU (fun i => zs' (Sum.inr i))
  refine ⟨fun i => occMap a₁ (zs' (Sum.inr i)), ⟨incl '' TU,
    fun i => ⟨(tU i).label, fun a => incl ((tU i).pos a), incl.strictMono.comp (tU i).increasing⟩,
    mk_image_le.trans hTUc, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.property
  · intro i a; exact ⟨_, hTUpos i a, rfl⟩
  · intro i
    change _ = a₁.onVertex _ (zs' (Sum.inr i)).2
    rw [← hTUreal i, hs₁, fs.realize_map]
    rfl
  intro Λ hΛ v t ht
  let φ0 : Λ → Λ0 := fun l =>
    ⟨v l, ⟨(t l).label, fun a => ⟨(t l).pos a, ht l a⟩, fun a b h => (t l).increasing h⟩⟩
  let φ : Λ ⊕ α → Λ0 ⊕ α := Sum.map φ0 id
  have h1 := W.diagram_preserved (G.pres ↥SU hU) (G.pres Jt hJt) a₁ ha₁ zs'
    (hsumα hΛ0) (hsumα hΛ0)
  have h2 : W.DiagramEq (X := G.pres Jt hJt) (Y := G.pres Js hJs)
      (fun i => occMap a₁ (zs' i)) (Sum.elim (fun l => occMap a₂ (L l)) zs) :=
    W.diagram_trans (G.pres Jt hJt) (G.pres ↥SU hU) (G.pres Js hJs) _ _ _
      (W.diagram_symm _ _ _ _ h1) hzs'2
  have h3 := diagEq_comp_map φ _ _ (hsumα hΛ0) (hsumα hΛ) h2
  have hL1 : ∀ l, occMap a₁ (L (φ0 l)) =
      ⟨v l, G.e Jt hJt (v l) (fs.realize (v l) (t l))⟩ := by
    intro l
    rw [PresentationData.occMap_arrow_eq_pushOcc G incl hU hJt a₁ hs₁,
      PresentationData.pushOcc_term]
    rfl
  have hL2 : ∀ l, occMap a₂ (L (φ0 l)) = G.pushOcc ι hJt hJs
      ⟨v l, G.e Jt hJt (v l) (fs.realize (v l) (t l))⟩ := by
    intro l
    rw [PresentationData.occMap_arrow_eq_pushOcc G incl2 hU hJs a₂ hs₂,
      PresentationData.pushOcc_term,
      PresentationData.pushOcc_term]
    rfl
  have e1 : (fun x => occMap a₁ (zs' (φ x))) =
      Sum.elim (fun l => (⟨v l, G.e Jt hJt (v l) (fs.realize (v l) (t l))⟩ :
        Occurrence K S (W.asSystem hμ (G.pres Jt hJt)))) (fun i =>
          occMap a₁ (zs' (Sum.inr i))) := by
    funext x
    cases x with
    | inl l => change occMap a₁ (zs' (Sum.inl (φ0 l))) = _; rw [hzs'1]; exact hL1 l
    | inr i => rfl
  have e2 : (fun x => Sum.elim (fun l => occMap a₂ (L l)) zs (φ x)) =
      Sum.elim (fun l => G.pushOcc ι hJt hJs
        ⟨v l, G.e Jt hJt (v l) (fs.realize (v l) (t l))⟩) zs := by
    funext x
    cases x with
    | inl l => exact hL2 l
    | inr i => rfl
  rw [e1, e2] at h3
  exact h3

/-- A list with the same order/equality diagram as another is carried to it by an order embedding
  of its
range. -/
theorem orderEmb_of_same {ι A B : Type u} [LinearOrder A] [LinearOrder B] (xs : ι → A) (ys : ι → B)
    (h : SameOrderDiagram xs ys) :
    ∃ ρ : ↥(Set.range xs) ↪o B, ∀ k, ρ ⟨xs k, k, rfl⟩ = ys k := by
  classical
  let rep : ↥(Set.range xs) → ι := fun x => x.property.choose
  have hrep : ∀ x : ↥(Set.range xs), xs (rep x) = x.val := fun x => x.property.choose_spec
  refine ⟨OrderEmbedding.ofStrictMono (fun x => ys (rep x)) (fun x y hxy => ?_), fun k => ?_⟩
  · exact (h.2 (rep x) (rep y)).1 (by rw [hrep, hrep]; exact hxy)
  · exact (h.1 _ _).1 (hrep ⟨xs k, k, rfl⟩)

/-- Naturality of diagrams (Definition 5.2(3)) for a family of terms moved along an order embedding
  of the
positions used, with the target terms given by their labels and positions. -/
theorem PresentationData.natural_swap (G : PresentationData W fs μ hμ Adm) {J J' : Type u}
    [LinearOrder J] [LinearOrder J'] [Nonempty J] [Fact (Adm J)] [Nonempty J'] [Fact (Adm J')]
      (hJ : #J = μ) (hJ' : #J' = μ)
    {Γ : Type u} (hΓ : #Γ < μ) (v : Γ → S.Vertex)
    (t : ∀ k, SupportTerm (fs.Lab (v k)) (fs.arity (v k)) J)
    (t' : ∀ k, SupportTerm (fs.Lab (v k)) (fs.arity (v k)) J') (U : Set J)
    (hU : ∀ k a, (t k).pos a ∈ U) (ρ : ↥U ↪o J')
    (hl : ∀ k, (t k).label = (t' k).label)
    (hρ : ∀ k (a : Fin (fs.arity (v k) (t k).label)),
      ρ ⟨(t k).pos a, hU k a⟩ = (t' k).pos (Fin.cast (congrArg (fs.arity (v k)) (hl k)) a)) :
    W.DiagramEq (X := G.pres J hJ) (Y := G.pres J' hJ')
      (fun k => ⟨v k, G.e J hJ (v k) (fs.realize (v k) (t k))⟩)
      (fun k => ⟨v k, G.e J' hJ' (v k) (fs.realize (v k) (t' k))⟩) := by
  have h := G.natural J J' hJ hJ' hΓ v t U hU ρ
  have ht : ∀ k, (⟨(t k).label, fun a => ρ ⟨(t k).pos a, hU k a⟩,
      ρ.strictMono.comp ((t k).increasing.codRestrict (fun a => hU k a))⟩ :
        SupportTerm (fs.Lab (v k)) (fs.arity (v k)) J') = t' k :=
    fun k => SupportTerm.ext_of_label_eq (hl k) (fun a => hρ k a)
  simp only [ht] at h
  exact h

/-- **The realization step of Lemma 12.6 at one test size (`general_615_shift_to_star`).** Paper,
  Lemma 12.6,
final paragraph: "Choose representations of z using positions T ⊆ S ∪ V. Let q be a test of at most
χ
parameters from B, with its chosen supports Q ⊆ J ∖ V. Apply support closure with R = T ∩ S; this
set has size
at most χ. It gives a moved parameter list q' whose terms use only S. The joint order pattern of
the supports
of (z, q) agrees with that of (z, q'): comparisons to T ∩ S are retained, and comparisons to T ∩ V
are forced by
the retained side of the convex strip. The pattern of (z*, q) likewise agrees with that of (z*,
q'), because
comparisons with T* were retained. Naturality and the diagram chosen in E(S ∪ V) give D(z, q) =
D(z, q') =
D(z*, q') = D(z*, q). This proves equality on tests of size at most χ." Here `Js ⊇ Jt` is the
amalgam of the
enlargement `J*` and the target `Jt`, and the conclusion compares `z ∈ G(Jt)` with `z* ∈ G(Js)`
over every
list `c` of at most `χ` entries of `G(I)`. -/
theorem general_615_shift_to_star (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (G : PresentationData W fs μ hμ Adm) {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
      (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)] (hJt : #Jt = μ) (slot : I ↪o Jt)
    (Vs : Set Jt) (hVs : #Vs = μ) (hVadm : Adm ↥Vs)
    (hside : ∀ i, (∀ a ∈ Vs, slot i < a) ∨ (∀ a ∈ Vs, a < slot i))
    {Js : Type u} [LinearOrder Js] [Nonempty Js] [Fact (Adm Js)] (hJs : #Js = μ) (ι : Jt ↪o Js)
    (χ : Cardinal.{u}) (hχ : ℵ₀ ≤ χ) (hχμ : (2 : Cardinal.{u}) ^ χ < μ)
    {α : Type u} (hα : #α ≤ χ) (zs : α → Occurrence K S (W.asSystem hμ (G.pres Js hJs))) :
    ∃ z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt)),
      ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β ≤ χ →
        W.DiagramEq (X := G.pres Jt hJt) (Y := G.pres Js hJs)
          (Sum.elim (fun i => G.pushOcc slot hI hJt (c i)) z)
          (Sum.elim (fun i => G.pushOcc (slot.trans ι) hI hJs (c i)) zs) := by
  classical
  have hμpos : 0 < μ := aleph0_pos.trans hμ0; have hχμ' : χ < μ := (cantor χ).trans hχμ
  have hmaxχ : max #α ℵ₀ ≤ χ := max_le hα hχ
  -- the supports `T*` of `z*`
  obtain ⟨Tst, tst, hTst, hTstpos, hTstreal⟩ := general_615_supports G hJs zs
  -- support closure
  obtain ⟨S₀, hS₀c, hS₀T, hmain⟩ := general_615_move_tests ι Vs χ hχ (τ := ↥Tst)
    (fun x => x.val) (hTst.trans hmaxχ)
  let Sc : Set Jt := ι ⁻¹' S₀
  have hScS : #Sc ≤ #S₀ := mk_le_of_injective (f := fun x : Sc => (⟨ι x.val, x.property⟩ : S₀))
    (fun a b h => Subtype.ext (ι.injective (congrArg Subtype.val h)))
  have hSc : #Sc < μ := hScS.trans_lt (hS₀c.trans_lt hχμ); let SU : Set Jt := Sc ∪ Vs
  have hSU : #SU = μ := by
    refine le_antisymm ?_ (hVs ▸ mk_le_mk_of_subset Set.subset_union_right)
    refine (mk_union_le _ _).trans ?_
    rw [hVs]; exact (add_eq_right hμ0.le hSc.le).le
  -- `G(S ∪ V)` is an object (aec.tex 4828): `S ∪ V` contains `V` and has its cardinality
  have : Fact (Adm ↥SU) := ⟨G.adm_mono ↥Vs ↥SU hVadm
    (OrderEmbedding.ofStrictMono (fun x => ⟨x.val, Set.subset_union_right x.property⟩)
      (fun _ _ h => h))
    (hSU.trans hVs.symm)⟩
  obtain ⟨z, ⟨T, tz, hTc, hTSU, hTpos, hTreal⟩, hz⟩ := general_615_realize_over_S hW C hμC hμ0
    hlab G hJt hJs ι SU hSU Sc hSc Set.subset_union_left (α := α) (hα.trans_lt hχμ') zs
  refine ⟨z, fun {β} c hβ => ?_⟩; have hsum : #(β ⊕ α) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le (hβ.trans_lt hχμ') (hα.trans_lt hχμ')
  -- supports of the test `c`
  obtain ⟨Q, tc, hQc, hQpos, hQreal⟩ := general_615_supports G hI c
  have hQχ : #↥Q ≤ χ := hQc.trans (max_le hβ hχ); let q : ↥Q → Jt := fun x => slot x.val
  let R : Set Jt := T ∩ Sc; let p : ↥R → Js := fun x => ι x.val
  have hRχ : #↥R ≤ χ :=
    (mk_le_mk_of_subset Set.inter_subset_left).trans (hTc.trans hmaxχ)
  obtain ⟨q', hq'S, hq'ord, hq'side⟩ := hmain hRχ p (fun x => x.property.2) hQχ q
  -- the order pattern of `(T, Q)` agrees with that of `(T, Q')` in `Jt`
  have hTQ : ∀ x ∈ T, ∀ i : ↥Q, (x = slot i.val ↔ x = q' i) ∧ (x < slot i.val ↔ x < q' i) ∧
      (slot i.val < x ↔ q' i < x) := by
    intro x hx i
    rcases hTSU hx with hxSc | hxV
    · have hxR : x ∈ R := ⟨hx, hxSc⟩
      have e1 := hq'ord.1 (Sum.inl (Sum.inl ⟨x, hxR⟩)) (Sum.inr i)
      have e2 := hq'ord.2 (Sum.inl (Sum.inl ⟨x, hxR⟩)) (Sum.inr i)
      have e3 := hq'ord.2 (Sum.inr i) (Sum.inl (Sum.inl ⟨x, hxR⟩))
      simp only [Sum.elim_inl, Sum.elim_inr, p, q, ι.injective.eq_iff, ι.lt_iff_lt] at e1 e2 e3
      exact ⟨e1, e2, e3⟩
    · obtain ⟨hs1, hs2⟩ := hq'side i
      rcases hside i.val with h | h
      · have h' := hs1.1 h
        refine ⟨?_, ?_, ?_⟩
        · exact ⟨fun e => absurd (h x hxV) (by rw [← e]; exact lt_irrefl _),
            fun e => absurd (h' x hxV) (by rw [← e]; exact lt_irrefl _)⟩
        · exact ⟨fun e => absurd e (lt_asymm (h x hxV)), fun e => absurd e (lt_asymm (h' x hxV))⟩
        · exact ⟨fun _ => h' x hxV, fun _ => h x hxV⟩
      · have h' := hs2.1 h
        refine ⟨?_, ?_, ?_⟩
        · exact ⟨fun e => absurd (h x hxV) (by rw [← e]; exact lt_irrefl _),
            fun e => absurd (h' x hxV) (by rw [← e]; exact lt_irrefl _)⟩
        · exact ⟨fun _ => h' x hxV, fun _ => h x hxV⟩
        · exact ⟨fun e => absurd e (lt_asymm (h x hxV)), fun e => absurd e (lt_asymm (h' x hxV))⟩
  have hQQ : ∀ i j : ↥Q, (slot i.val = slot j.val ↔ q' i = q' j) ∧ (slot i.val < slot j.val ↔
    q' i < q' j) := by
    intro i j
    have e1 := hq'ord.1 (Sum.inr i) (Sum.inr j); have e2 := hq'ord.2 (Sum.inr i) (Sum.inr j)
    simp only [Sum.elim_inr, q, ι.injective.eq_iff, ι.lt_iff_lt] at e1 e2
    exact ⟨e1, e2⟩
  -- the moved terms of `c`
  have hmono : ∀ i (a b : Fin (fs.arity (c i).1 (tc i).label)), a < b →
      q' ⟨(tc i).pos a, hQpos i a⟩ < q' ⟨(tc i).pos b, hQpos i b⟩ := fun i a b hab =>
    (hQQ _ _).2.mp (slot.strictMono ((tc i).increasing hab))
  let tc' : ∀ i, SupportTerm (fs.Lab (c i).1) (fs.arity (c i).1) Jt := fun i =>
    ⟨(tc i).label, fun a => q' ⟨(tc i).pos a, hQpos i a⟩, fun a b hab => hmono i a b hab⟩
  have hc : ∀ i, c i = ⟨(c i).1, G.e I hI (c i).1 (fs.realize (c i).1 (tc i))⟩ := fun i =>
    Sigma.ext rfl (heq_of_eq (hQreal i).symm)
  have hzo : ∀ i, z i = ⟨(z i).1, G.e Jt hJt (z i).1 (fs.realize (z i).1 (tz i))⟩ := fun i =>
    Sigma.ext rfl (heq_of_eq (hTreal i).symm)
  have hzso : ∀ i, zs i = ⟨(zs i).1, G.e Js hJs (zs i).1 (fs.realize (zs i).1 (tst i))⟩ := fun i =>
    Sigma.ext rfl (heq_of_eq (hTstreal i).symm)
  -- (a) `D(z, q) = D(z, q')` in `G(Jt)`, by naturality
  have stepA : W.DiagramEq (X := G.pres Jt hJt) (Y := G.pres Jt hJt)
      (Sum.elim (fun i => G.pushOcc slot hI hJt (c i)) z)
      (Sum.elim (fun i => (⟨(c i).1, G.e Jt hJt (c i).1 (fs.realize (c i).1 (tc' i))⟩ :
          Occurrence K S (W.asSystem hμ (G.pres Jt hJt)))) z) := by
    let v : β ⊕ α → S.Vertex := Sum.elim (fun i => (c i).1) (fun i => (z i).1)
    let t : ∀ k, SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Jt := fun k =>
      Sum.rec (motive := fun k => SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Jt)
        (fun i => ⟨(tc i).label, fun a => slot ((tc i).pos a),
          slot.strictMono.comp (tc i).increasing⟩) (fun i => tz i) k
    let t' : ∀ k, SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Jt := fun k =>
      Sum.rec (motive := fun k => SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Jt)
        (fun i => tc' i) (fun i => tz i) k
    let A : ↥T ⊕ ↥Q → Jt := Sum.elim (fun x => x.val) q
    let B : ↥T ⊕ ↥Q → Jt := Sum.elim (fun x => x.val) q'
    have hAB : SameOrderDiagram A B := by
      refine ⟨?_, ?_⟩
      · rintro (x | i) (y | j)
        · exact Iff.rfl
        · exact (hTQ x.val x.property j).1
        · exact eq_comm.trans ((hTQ y.val y.property i).1.trans eq_comm)
        · exact (hQQ i j).1
      · rintro (x | i) (y | j)
        · exact Iff.rfl
        · exact (hTQ x.val x.property j).2.1
        · exact (hTQ y.val y.property i).2.2
        · exact (hQQ i j).2
    obtain ⟨ρ, hρ⟩ := orderEmb_of_same A B hAB
    have hU : ∀ k a, (t k).pos a ∈ Set.range A := by
      intro k a
      cases k with
      | inl i => exact ⟨Sum.inr ⟨(tc i).pos a, hQpos i a⟩, rfl⟩
      | inr i => exact ⟨Sum.inl ⟨(tz i).pos a, hTpos i a⟩, rfl⟩
    have key := G.natural_swap hJt hJt hsum v t t' (Set.range A) hU ρ
      (fun k => by cases k <;> rfl) (fun k a => by
        cases k with
        | inl i => exact hρ (Sum.inr ⟨(tc i).pos a, hQpos i a⟩)
        | inr i => exact hρ (Sum.inl ⟨(tz i).pos a, hTpos i a⟩))
    have e1 : (fun k => (⟨v k, G.e Jt hJt (v k) (fs.realize (v k) (t k))⟩ :
        Occurrence K S (W.asSystem hμ (G.pres Jt hJt)))) =
        Sum.elim (fun i => G.pushOcc slot hI hJt (c i)) z := by
      funext k
      cases k with
      | inl i =>
          have h := G.pushOcc_term slot hI hJt (c i).1 (tc i)
          rw [← hc i] at h; exact h.symm
      | inr i => exact (hzo i).symm
    have e2 : (fun k => (⟨v k, G.e Jt hJt (v k) (fs.realize (v k) (t' k))⟩ :
        Occurrence K S (W.asSystem hμ (G.pres Jt hJt)))) =
        Sum.elim (fun i => (⟨(c i).1, G.e Jt hJt (c i).1 (fs.realize (c i).1 (tc' i))⟩ :
          Occurrence K S (W.asSystem hμ (G.pres Jt hJt)))) z := by
      funext k
      cases k with
      | inl i => rfl
      | inr i => exact (hzo i).symm
    rw [e1, e2] at key; exact key
  -- (b) the diagram chosen in `E(S ∪ V)`
  have stepB := hz (Λ := β) (hβ.trans_lt hχμ') (fun i => (c i).1) tc' (fun i a => hq'S _)
  -- (c) `D(z*, q') = D(z*, q)` in `G(Js)`, by naturality
  have stepC : W.DiagramEq (X := G.pres Js hJs) (Y := G.pres Js hJs)
      (Sum.elim (fun l => G.pushOcc ι hJt hJs
        ⟨(c l).1, G.e Jt hJt (c l).1 (fs.realize (c l).1 (tc' l))⟩) zs)
      (Sum.elim (fun i => G.pushOcc (slot.trans ι) hI hJs (c i)) zs) := by
    let v : β ⊕ α → S.Vertex := Sum.elim (fun i => (c i).1) (fun i => (zs i).1)
    let t : ∀ k, SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Js := fun k =>
      Sum.rec (motive := fun k => SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Js)
        (fun i => ⟨(tc i).label, fun a => ι (slot ((tc i).pos a)),
          ι.strictMono.comp (slot.strictMono.comp (tc i).increasing)⟩) (fun i => tst i) k
    let t' : ∀ k, SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Js := fun k =>
      Sum.rec (motive := fun k => SupportTerm (fs.Lab (v k)) (fs.arity (v k)) Js)
        (fun i => ⟨(tc i).label, fun a => ι (q' ⟨(tc i).pos a, hQpos i a⟩),
          ι.strictMono.comp (fun a b hab => hmono i a b hab)⟩) (fun i => tst i) k
    let A : ↥Tst ⊕ ↥Q → Js := Sum.elim (fun x => x.val) (fun x => ι (slot x.val))
    let B : ↥Tst ⊕ ↥Q → Js := Sum.elim (fun x => x.val) (fun x => ι (q' x))
    have hAB : SameOrderDiagram A B := by
      refine ⟨?_, ?_⟩
      · rintro (x | i) (y | j)
        · exact hq'ord.1 (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inr y))
        · exact hq'ord.1 (Sum.inl (Sum.inr x)) (Sum.inr j)
        · exact hq'ord.1 (Sum.inr i) (Sum.inl (Sum.inr y))
        · exact hq'ord.1 (Sum.inr i) (Sum.inr j)
      · rintro (x | i) (y | j)
        · exact hq'ord.2 (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inr y))
        · exact hq'ord.2 (Sum.inl (Sum.inr x)) (Sum.inr j)
        · exact hq'ord.2 (Sum.inr i) (Sum.inl (Sum.inr y))
        · exact hq'ord.2 (Sum.inr i) (Sum.inr j)
    obtain ⟨ρ, hρ⟩ := orderEmb_of_same A B hAB
    have hU : ∀ k a, (t k).pos a ∈ Set.range A := by
      intro k a
      cases k with
      | inl i => exact ⟨Sum.inr ⟨(tc i).pos a, hQpos i a⟩, rfl⟩
      | inr i => exact ⟨Sum.inl ⟨(tst i).pos a, hTstpos i a⟩, rfl⟩
    have key := G.natural_swap hJs hJs hsum v t t' (Set.range A) hU ρ
      (fun k => by cases k <;> rfl) (fun k a => by
        cases k with
        | inl i => exact hρ (Sum.inr ⟨(tc i).pos a, hQpos i a⟩)
        | inr i => exact hρ (Sum.inl ⟨(tst i).pos a, hTstpos i a⟩))
    have e1 : (fun k => (⟨v k, G.e Js hJs (v k) (fs.realize (v k) (t k))⟩ :
        Occurrence K S (W.asSystem hμ (G.pres Js hJs)))) =
        Sum.elim (fun i => G.pushOcc (slot.trans ι) hI hJs (c i)) zs := by
      funext k
      cases k with
      | inl i =>
          have h := G.pushOcc_term (slot.trans ι) hI hJs (c i).1 (tc i)
          rw [← hc i] at h
          exact h.symm
      | inr i => exact (hzso i).symm
    have e2 : (fun k => (⟨v k, G.e Js hJs (v k) (fs.realize (v k) (t' k))⟩ :
        Occurrence K S (W.asSystem hμ (G.pres Js hJs)))) =
        Sum.elim (fun l => G.pushOcc ι hJt hJs
          ⟨(c l).1, G.e Jt hJt (c l).1 (fs.realize (c l).1 (tc' l))⟩) zs := by
      funext k
      cases k with
      | inl i => exact (G.pushOcc_term ι hJt hJs (c i).1 (tc' i)).symm
      | inr i => exact (hzso i).symm
    rw [e1, e2] at key
    exact W.diagram_symm _ _ _ _ key
  exact W.diagram_trans (G.pres Jt hJt) (G.pres Js hJs) (G.pres Js hJs) _ _ _
    (W.diagram_trans (G.pres Jt hJt) (G.pres Jt hJt) (G.pres Js hJs) _ _ _ stepA stepB) stepC

/-- **Step 1b (`general_615_shift_to_substrip`): the analog of Lemma 12.6.** Paper, Lemma 12.6:
  "Suppose a
bounded tuple z* in a presentation E(J*), where J ⊆ J*, has a placed comparison over B. Then a
tuple z of
E(J) has the same comparison over every bounded list from B." Proof, sentence by sentence: "Shrink
J* to J
together with supports for z*" (`general_615_supports`); "Choose a bounded test cardinal χ < µ at
least the
tuple length and the testing bound" (`TestingBound`); "By Lemma 6.14, there is a bounded S ⊆ J ∖ V
containing the supports ... one can move Q to a list in S, preserving all order comparisons and
equalities
relative to R and T*, as well as its side of V" (`lemma_6_14`, color = side of `Vs`); "Saturation
for bounded
K-diagrams in E(S ∪ V) therefore realizes the joint diagram of z* with this entire list, producing
z. The
diagram on that parameter list is the same in both presentations by naturalness"
(`general_615_saturated_in_object`, `PresentationData.natural`); "Naturality and the diagram chosen
in
E(S ∪ V) give D(z, q) = D(z, q') = D(z*, q') = D(z*, q)"; "Both tuples have placed comparisons over
the
original permitted layout, so its testing bound gives equality on every bounded test"
(`TestingBound`).
Here `Jt ⊇ slot(I)` carries the substrip `Vs` of size `µ` and `J*` is any enlargement of `I`. -/
theorem general_615_shift_to_substrip (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (G : PresentationData W fs μ hμ Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g G) (hclosed : ∀ σ, ℵ₀ ≤ σ →
      σ < μ → g σ < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)] (hJt : #Jt = μ) (slot : I ↪o Jt)
    (Vs : Set Jt) (hVs : #Vs = μ) (hVadm : Adm ↥Vs)
    (hside : ∀ i, (∀ a ∈ Vs, slot i < a) ∨ (∀ a ∈ Vs, a < slot i))
    {J' : Type u} [LinearOrder J'] [Nonempty J'] [Fact (Adm J')] (hJ' : #J' = μ) (slot' : I ↪o J')
    {α : Type u} (hα : #α < μ) (z' : α → Occurrence K S (W.asSystem hμ (G.pres J' hJ'))) :
    ∃ z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt)),
      G.Same slot' slot hI hJ' hJt z' z := by
  classical
  have hσ : ℵ₀ ≤ max #α ℵ₀ := le_max_right _ _; have hσμ : max #α ℵ₀ < μ := max_lt hα hμ0
  have hgσ : g (max #α ℵ₀) < μ := hclosed _ hσ hσμ
  have hgle : max #α ℵ₀ ≤ g (max #α ℵ₀) := hg.2.1 _
  have hχ : ℵ₀ ≤ g (max #α ℵ₀) := hσ.trans hgle
  have hel : μ ∈ C.P.eligible := (hμC.2.1 ℵ₀ le_rfl hμ0).1.1
  have hsl := hel.1.working.strongLimit
  have h2χ : (2 : Cardinal.{u}) ^ g (max #α ℵ₀) < μ := hsl.isStrongPrelimit hgσ
  -- the amalgam `Js` of `Jt` and `J'` over `I` (aec.tex 2870)
  obtain ⟨Js, _, _, ι, ι2, hagree, hcard⟩ := infra_615_order_amalgam slot slot'
  have hJs : #Js = μ := by
    refine le_antisymm (hcard.trans ?_) (hJt ▸ mk_le_of_injective ι.injective)
    rw [hJt, hJ']; exact (add_eq_self hμ0.le).le
  have : Fact (Adm Js) := ⟨G.adm_mono Jt Js Fact.out ι (hJs.trans hJt.symm)⟩
  obtain ⟨arr', harr', hspec'⟩ := G.arrow I J' slot' hI hJ'
  obtain ⟨arr, harr, hspec⟩ := G.arrow I Jt slot hI hJt
  obtain ⟨arr2, harr2, hspec2⟩ := G.arrow J' Js ι2 hJ' hJs
  let zs : α → Occurrence K S (W.asSystem hμ (G.pres Js hJs)) := fun i =>
    G.pushOcc ι2 hJ' hJs (z' i)
  obtain ⟨z, hz⟩ := general_615_shift_to_star hW C hμC hμ0 hlab G hI hJt slot Vs hVs hVadm hside
    hJs ι
    (g (max #α ℵ₀)) hχ h2χ (α := α) ((le_max_left _ _).trans hgle) zs
  refine ⟨z, fun {β} c hc => ?_⟩
  have hcomp : slot'.trans ι2 = slot.trans ι := by
    ext i; exact (hagree i).symm
  have key := (hg.2.2 hμC hμ0 hlab hI arr' arr harr' harr hσ hgσ (le_max_left _ _) z' z).mpr
    (fun {β} c hcβ => by
      have hsum : #(β ⊕ α) < μ := by
        rw [mk_sum, lift_id, lift_id]
        exact add_lt_of_lt hμ0.le (hcβ.trans_lt hgσ) hα
      -- `D_{J'→Js}`: the list `(c, z')` has the same diagram as its image under `ι2`
      have hA := W.diagram_preserved (G.pres J' hJ') (G.pres Js hJs) arr2 harr2
        (Sum.elim (fun i => occMap arr' (c i)) z') hsum hsum
      have e1 : (fun k => occMap arr2 (Sum.elim (fun i => occMap arr' (c i)) z' k)) =
          Sum.elim (fun i => G.pushOcc (slot.trans ι) hI hJs (c i)) zs := by
        funext k
        cases k with
        | inl i =>
          change occMap arr2 (occMap arr' (c i)) = _
          rw [← hcomp, PresentationData.occMap_arrow_eq_pushOcc G slot' hI hJ' arr' hspec',
            PresentationData.occMap_arrow_eq_pushOcc G ι2 hJ' hJs arr2 hspec2,
            PresentationData.pushOcc_comp]
          rfl
        | inr i =>
          exact PresentationData.occMap_arrow_eq_pushOcc G ι2 hJ' hJs arr2 hspec2 (z' i)
      have hB := hz c hcβ
      have e2 : (fun i => occMap arr (c i)) = fun i => G.pushOcc slot hI hJt (c i) :=
        funext fun i => PresentationData.occMap_arrow_eq_pushOcc G slot hI hJt arr hspec (c i)
      rw [e2]
      exact W.diagram_trans (G.pres J' hJ') (G.pres Js hJs) (G.pres Jt hJt) _ _ _
        (e1 ▸ hA) (W.diagram_symm _ _ _ _ hB)) c hc
  have e3 : (fun i => occMap arr' (c i)) = fun i => G.pushOcc slot' hI hJ' (c i) :=
    funext fun i => PresentationData.occMap_arrow_eq_pushOcc G slot' hI hJ' arr' hspec' (c i)
  have e4 : (fun i => occMap arr (c i)) = fun i => G.pushOcc slot hI hJt (c i) :=
    funext fun i => PresentationData.occMap_arrow_eq_pushOcc G slot hI hJt arr hspec (c i)
  rw [e3, e4] at key
  exact key

/-- **Step 1 of Proposition 6.15 for `G` (`general_615_realize_in_substrip`).** Assembly: the placed
comparison `z*` of `d` in an enlargement `J*` (`general_lemma_6_5`) is moved into `G(Jt)`
(`general_615_shift_to_substrip`), and the diagrams compose (`diagram_trans`). -/
theorem general_615_realize_in_substrip (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
      (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)] (hJt : #Jt = μ) (slot : I ↪o Jt)
    (Vs : Set Jt) (hVs : #Vs = μ) (hVadm : Adm ↥Vs)
    (hside : ∀ i, (∀ a ∈ Vs, slot i < a) ∨ (∀ a ∈ Vs, a < slot i))
    {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B) f)
    {α : Type u} (d : α → Occurrence K S (W.asSystem hμ B)) (hα : #α < μ) :
    ∃ z : α → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres Jt hJt)),
      (N.atLevel hμ).Lifts slot hI hJt f d z := by
  obtain ⟨J', _, _, _, hJ', slot', z', hz'⟩ := general_lemma_6_5 hW C hμC hμ0 hlab N hg hclosed hI
    f hf (σ := max #α ℵ₀) (le_max_right _ _) (max_lt hα hμ0) (le_max_left _ _) d
  obtain ⟨z, hz⟩ := general_615_shift_to_substrip hW C hμC hμ0 hlab (N.atLevel hμ) hg hclosed hI
    hJt slot Vs
    hVs hVadm hside hJ' slot' hα z'
  exact ⟨z, fun {β} c hc => W.diagram_trans _ _ _ _ _ _ (hz' c hc) (hz c hc)⟩

section Tower

variable {Γ : Type u} [LinearOrder Γ] [Nonempty Γ] [Fact (Adm Γ)] {J : Type u} [LinearOrder J]
    [Nonempty J] [Fact (Adm J)]

omit [Nonempty Γ] [Fact (Adm Γ)] in
/-- **Step 2 (`general_615_tower_step`).** One stage of the `ω`-tower: a lift `prev` of the bounded
  list
`jl` into `G(X n)` extends, along a bounded enlargement `jl' ∘ ι = jl`, to a lift into
`G(X (n+1))` compatible with the stage inclusion (analog of `infra_615_tower_step`). -/
theorem general_615_tower_step (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
      (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f)
    {n : ℕ} {β β' : Type u} (hβ : #β < μ) (hβ' : #β' < μ)
    (jl : β → Occurrence K S (W.asSystem hμ B))
    (jl' : β' → Occurrence K S (W.asSystem hμ B))
    (ι : β → β') (hι : ∀ x, jl' (ι x) = jl x)
    (prev : β → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X n) (T.card n))))
    (hlift : (N.atLevel hμ).Lifts (T.bse n) T.card_base (T.card n) f jl prev) :
    ∃ step : β' → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X (n + 1))
      (T.card (n + 1)))),
      (N.atLevel hμ).Lifts (T.bse (n + 1)) T.card_base (T.card (n + 1)) f jl' step ∧
      ∀ x, step (ι x) = (N.atLevel hμ).pushOcc (T.inc n) (T.card n) (T.card (n + 1)) (prev x) := by
  classical
  let G := N.atLevel hμ
  -- Lemma 6.4 with the frozen data `prev` (aec.tex 2630), retaining it
  obtain ⟨J', _, _, _, hJ', slot', z', hz', hret⟩ :=
    general_64_frozen hW C hμC hμ0 hlab N hg hclosed
    T.card_base (T.card n) (T.bse n) f hf hβ hβ' jl jl' ι hι prev hlift
  -- the fresh substrip is admissible
  have hVadm : Adm ↥(T.fresh n) := by
    let e : ↥(T.X (n + 1) \ T.X n) ↪o ↥(T.fresh n) :=
      OrderEmbedding.ofStrictMono (fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩) (fun _ _ h => h)
    exact G.adm_mono _ _ (hfresh n) e ((T.fresh_card n).trans (T.fresh_cardX n).symm)
  -- Lemma 12.6: move `z'` into the fresh substrip of stage `n + 1` (aec.tex 4905)
  obtain ⟨z, hz⟩ := general_615_shift_to_substrip hW C hμC hμ0 hlab G hg hclosed (T.card n)
    (T.card (n + 1)) (T.inc n) (T.fresh n) (T.fresh_card n) hVadm
    (T.fresh_side n) hJ' slot' hβ' z'
  refine ⟨z, fun {γ} c hc => ?_, fun x => ?_⟩
  · have h1 := hz' c hc
    have h2 := hz (fun i => G.pushOcc (T.bse n) T.card_base (T.card n) (c i)) hc
    have e1 : (fun i => G.pushOcc slot' (T.card n) hJ'
        (G.pushOcc (T.bse n) T.card_base (T.card n) (c i))) =
        fun i => G.pushOcc ((T.bse n).trans slot') T.card_base hJ' (c i) :=
      funext fun i => PresentationData.pushOcc_comp G _ _ _ _ _ _
    have e2 : (fun i => G.pushOcc (T.inc n) (T.card n) (T.card (n + 1))
        (G.pushOcc (T.bse n) T.card_base (T.card n) (c i))) =
        fun i => G.pushOcc (T.bse (n + 1)) T.card_base (T.card (n + 1)) (c i) := by
      funext i
      rw [PresentationData.pushOcc_comp, T.bse_inc n]
    rw [e1, e2] at h2
    exact W.diagram_trans _ _ _ _ _ _ h1 h2
  · have h3 := hz prev hβ
    have hlen : #(β ⊕ β') < μ := by
      rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le hβ hβ'
    exact (diagEq_entry_eq _ _ hlen h3 (i := Sum.inl x) (j := Sum.inr (ι x)) (hret x).symm).symm

/-- **`infra_615_scheme_vertex_tower`.** Vertexwise countable strong towers of `B`, combined into an
increasing `ℕ`-chain of occurrence lists of size `< μ` that exhaust every occurrence of `B`.

At a closure-tail level `μ ∈ C.tail` (so `μ` is a working level of `C.P`: countable cofinality,
`ls K < μ`), apply `exists_strong_tower` at each vertex of the finite shape `S`, then take the
sigma of stage carriers. Supplies the covering lists for `infra_615_scheme_stage_lifts` /
`SatisfiesExhaustion`. Exposes the underlying towers `(M, j)` for vertexwise gluing. -/
theorem infra_615_scheme_vertex_tower {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) {B : W.Object μ hμ}
    {δ : Type u} (d : δ → Occurrence K S (W.asSystem hμ B)) (hδ : #δ < μ) :
    ∃ (M : S.Vertex → ℕ → Model K.τ)
      (j : ∀ v n, Language.Embedding K.τ (M v n).carrier ((W.asSystem hμ B).obj v).carrier)
      (ι : ∀ v n, (M v n).carrier → (M v (n + 1)).carrier),
      (∀ v n, K.Strong (j v n)) ∧ (∀ v n, Model.card (M v n) < μ) ∧
      (∀ v n x, j v (n + 1) (ι v n x) = j v n x) ∧
      (∀ v b, ∃ n x, j v n x = b) ∧
      (∀ i, ∃ p : Σ v : S.Vertex, (M v 0).carrier,
        (⟨p.1, j p.1 0 p.2⟩ : Occurrence K S (W.asSystem hμ B)) = d i) ∧
      ∀ n, #(Σ v : S.Vertex, (M v n).carrier) < μ := by
  classical
  have hel : μ ∈ C.P.eligible := (hμC.2.1 ℵ₀ le_rfl hμ0).1.1
  have hμinf : ℵ₀ ≤ μ := C.P.aleph0_le hel
  have hcof : Ordinal.cof μ.ord = ℵ₀ := hel.1.working.countableCof
  have hls : ls K < μ := C.P.ls_lt hel
  have := S.vertexFinite
  -- Start each vertex tower with precisely the part of the prescribed tuple at that vertex.
  let atV (v : S.Vertex) (i : {i : δ // (d i).1 = v}) :
      ((W.asSystem hμ B).obj v).carrier := i.property ▸ (d i.val).2
  have htw : ∀ v : S.Vertex,
      ∃ (M : ℕ → Model K.τ) (j : ∀ n, Language.Embedding K.τ (M n).carrier
          ((W.asSystem hμ B).obj v).carrier),
        (∀ n, K.Strong (j n)) ∧ (∀ n, Model.card (M n) < μ) ∧
        (∀ n x, ∃ y, j (n + 1) y = j n x) ∧
        (∀ b, ∃ n x, j n x = b) ∧
        ∀ i, ∃ x, j 0 x = atV v i := fun v =>
    exists_strong_tower ((W.asSystem hμ B).inK v) hμinf hcof hls (W.vertex_card hμ B v)
      (atV v) ((mk_le_of_injective Subtype.val_injective).trans_lt hδ)
  choose M j hj hMc hmono hcov h0 using htw
  choose ι hι using hmono
  refine ⟨M, j, ι, hj, hMc, hι, hcov, fun i => ?_, fun n => ?_⟩
  · obtain ⟨x, hx⟩ := h0 (d i).1 ⟨i, rfl⟩
    exact ⟨⟨(d i).1, x⟩, congrArg (Sigma.mk (d i).1) hx⟩
  · -- joint stage cardinality < μ: finite sum of cards < μ
    let κ : Cardinal.{u} := ⨆ v : S.Vertex, #(M v n).carrier
    have hsup : κ < μ := by
      rcases isEmpty_or_nonempty S.Vertex with hv | hv
      · simpa [κ, iSup_of_empty, hv] using (aleph0_pos.trans hμ0)
      · obtain ⟨v0, hv0⟩ := exists_eq_ciSup_of_finite (f := fun v : S.Vertex => #(M v n).carrier)
        exact (show κ = #(M v0 n).carrier from hv0.symm) ▸ hMc v0 n
    have hsum : #(Σ v : S.Vertex, (M v n).carrier) ≤ #S.Vertex * κ := by
      rw [mk_sigma]
      refine (sum_le_sum (fun v : S.Vertex => #(M v n).carrier) (fun _ => κ)
          (fun v => le_ciSup (f := fun w : S.Vertex => #(M w n).carrier)
            (Set.finite_range _).bddAbove v)).trans ?_
      exact (sum_const' (ι := S.Vertex) κ).le
    exact hsum.trans_lt (mul_lt_of_lt hμinf ((mk_lt_aleph0 _).trans_le hμinf) hsup)

omit [Nonempty Γ] [Fact (Adm Γ)] in
/-- **`infra_615_scheme_stage_lifts`.** Covering lists from `infra_615_scheme_vertex_tower`,
  realized
stagewise into `G(T.X (n+1))` by `general_615_tower_step`, starting with a prescribed lift
in `G(T.X 0)` and retaining it along stage inclusions. Supplies the `Lifts` /
DiagramEq matches for the ℕ-chain exhaustion criterion, and exposes `(M, j)` for gluing. -/
theorem infra_615_scheme_stage_lifts (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f)
    {δ : Type u} (d : δ → Occurrence K S (W.asSystem hμ B)) (hδ : #δ < μ)
    (z : δ → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X 0) (T.card 0))))
    (hz : (N.atLevel hμ).Lifts (T.bse 0) T.card_base (T.card 0) f d z) :
    ∃ (M : S.Vertex → ℕ → Model K.τ)
      (j : ∀ v n, Language.Embedding K.τ (M v n).carrier ((W.asSystem hμ B).obj v).carrier)
      (ι : ∀ v n, (M v n).carrier → (M v (n + 1)).carrier)
      (zs : ∀ n, (Σ v : S.Vertex, (M v n).carrier) → Occurrence K S
        (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X (n + 1)) (T.card (n + 1))))),
      (∀ v n, K.Strong (j v n)) ∧ (∀ v n, Model.card (M v n) < μ) ∧
      (∀ v n x, j v (n + 1) (ι v n x) = j v n x) ∧
      (∀ v b, ∃ n x, j v n x = b) ∧
      (∀ n, #(Σ v : S.Vertex, (M v n).carrier) < μ) ∧
      (∀ n p, zs (n + 1) ⟨p.1, ι p.1 n p.2⟩ =
        (N.atLevel hμ).pushOcc (T.inc (n + 1)) (T.card (n + 1)) (T.card (n + 2)) (zs n p)) ∧
      (∀ i, ∃ p : Σ v : S.Vertex, (M v 0).carrier,
        (⟨p.1, j p.1 0 p.2⟩ : Occurrence K S (W.asSystem hμ B)) = d i ∧
        zs 0 p = (N.atLevel hμ).pushOcc (T.inc 0) (T.card 0) (T.card 1) (z i)) ∧
      ∀ n, (N.atLevel hμ).Lifts (T.bse (n + 1)) T.card_base (T.card (n + 1)) f
        (fun p => ⟨p.1, j p.1 n p.2⟩) (zs n) := by
  classical
  let G := N.atLevel hμ
  obtain ⟨M, j, ι, hj, hMc, hι, hcov, hstart, hα⟩ :=
    infra_615_scheme_vertex_tower (C := C) hμC hμ0 d hδ
  let xs : ∀ n, (Σ v : S.Vertex, (M v n).carrier) → Occurrence K S (W.asSystem hμ B) :=
    fun n p => ⟨p.1, j p.1 n p.2⟩
  let e : ∀ n, (Σ v : S.Vertex, (M v n).carrier) → (Σ v : S.Vertex, (M v (n + 1)).carrier) :=
    fun n p => ⟨p.1, ι p.1 n p.2⟩
  have hexs : ∀ n p, xs (n + 1) (e n p) = xs n p := fun n p =>
    congrArg (fun x => (⟨p.1, x⟩ : Occurrence K S (W.asSystem hμ B))) (hι p.1 n p.2)
  choose pos hpos using hstart
  obtain ⟨z0, hz0, hmark⟩ := general_615_tower_step hW C hμC hμ0 hlab N hg hclosed
    T hfresh f hf hδ (hα 0) d (xs 0) pos hpos z hz
  -- one tower step from stage `n` to `n + 1`
  have hstep : ∀ n
      (prev : (Σ v : S.Vertex, (M v n).carrier) → Occurrence K S
        (W.asSystem hμ (G.pres ↥(T.X (n + 1)) (T.card (n + 1))))),
      G.Lifts (T.bse (n + 1)) T.card_base (T.card (n + 1)) f (xs n) prev →
      ∃ step : (Σ v : S.Vertex, (M v (n + 1)).carrier) → Occurrence K S
          (W.asSystem hμ (G.pres ↥(T.X (n + 2)) (T.card (n + 2)))),
        G.Lifts (T.bse (n + 2)) T.card_base (T.card (n + 2)) f (xs (n + 1)) step ∧
        ∀ i, step (e n i) =
          G.pushOcc (T.inc (n + 1)) (T.card (n + 1)) (T.card (n + 2)) (prev i) :=
    fun n prev hl => general_615_tower_step hW C hμC hμ0 hlab N hg hclosed T hfresh f hf
      (hα n) (hα (n + 1)) (xs n) (xs (n + 1)) (e n) (hexs n) prev hl
  let S : ∀ n, {z : (Σ v : S.Vertex, (M v n).carrier) → Occurrence K S
      (W.asSystem hμ (G.pres ↥(T.X (n + 1)) (T.card (n + 1)))) //
      G.Lifts (T.bse (n + 1)) T.card_base (T.card (n + 1)) f (xs n) z} :=
    fun n => Nat.rec
      (motive := fun n => {z : (Σ v : S.Vertex, (M v n).carrier) → Occurrence K S
          (W.asSystem hμ (G.pres ↥(T.X (n + 1)) (T.card (n + 1)))) //
          G.Lifts (T.bse (n + 1)) T.card_base (T.card (n + 1)) f (xs n) z})
      ⟨z0, hz0⟩
      (fun n P =>
        let st := hstep n P.val P.property
        ⟨Classical.choose st, (Classical.choose_spec st).1⟩) n
  refine ⟨M, j, ι, fun n => (S n).val, hj, hMc, hι, hcov, hα, fun n p =>
    (Classical.choose_spec (hstep n (S n).val (S n).property)).2 p,
    fun i => ⟨pos i, hpos i, hmark i⟩, fun n => (S n).property⟩

/-- Diagram equality of a lift with its list, by restricting `Lifts` to the empty parameter list. -/
theorem lifts_diagramEq (G : PresentationData W fs μ hμ Adm) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)]
    (slot : I ↪o Jt) (hI : #I = μ) (hJt : #Jt = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B))
    {α : Type u} (d : α → Occurrence K S (W.asSystem hμ B))
    (z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt)))
    (hlift : G.Lifts slot hI hJt f d z) (hμ0 : ℵ₀ < μ) :
    W.DiagramEq (X := B) (Y := G.pres Jt hJt) d z := by
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans hμ0
  have h := hlift (β := PEmpty.{u + 1}) (fun i => i.elim) h0
  have eL : (Sum.elim (fun i : PEmpty.{u + 1} => occMap f (i.elim)) d) =
      Sum.elim (fun i : PEmpty.{u + 1} => (i.elim : Occurrence K S (W.asSystem hμ B))) d := by
    funext x; cases x with
    | inl e => exact e.elim
    | inr _ => rfl
  have eR : (Sum.elim (fun i : PEmpty.{u + 1} => G.pushOcc slot hI hJt (i.elim)) z) =
      Sum.elim (fun i : PEmpty.{u + 1} =>
        (i.elim : Occurrence K S (W.asSystem hμ (G.pres Jt hJt)))) z := by
    funext x; cases x with
    | inl e => exact e.elim
    | inr _ => rfl
  rw [eL, eR] at h
  exact (W.diagram_restrict B (G.pres Jt hJt)
    (fun i : PEmpty.{u + 1} => (i.elim : Occurrence _ _ _))
    (fun i : PEmpty.{u + 1} => (i.elim : Occurrence _ _ _)) d z h).2

/-- **`infra_615_scheme_strong_of_lifts`.** Def 5.2(4): the image of a nested enumeration of a
strong submodel under a diagram match enumerates a strong submodel of the target. At one level
the match is an isomorphism of the containing objects; restrict to the strong submodel
(scheme form of `exists_strong_of_liftsTuple`). -/
theorem infra_615_scheme_strong_of_lifts (_hW : IsWorkingPackageCore W)
    {B Y : W.Object μ hμ} {M : S.Vertex → Model K.τ}
    (j : ∀ v, Language.Embedding K.τ (M v).carrier ((W.asSystem hμ B).obj v).carrier)
    (hj : ∀ v, K.Strong (j v))
    (hα : #(Σ v : S.Vertex, (M v).carrier) < μ)
    (zs : (Σ v : S.Vertex, (M v).carrier) → Occurrence K S (W.asSystem hμ Y))
    (hdiag : W.DiagramEq (X := B) (Y := Y)
      (fun p : Σ v : S.Vertex, (M v).carrier => ⟨p.1, j p.1 p.2⟩) zs) :
    ∃ s : ∀ v, Language.Embedding K.τ (M v).carrier ((W.asSystem hμ Y).obj v).carrier,
      (∀ v, K.Strong (s v)) ∧ ∀ v x, zs ⟨v, x⟩ = ⟨v, s v x⟩ := by
  -- Def 5.2(4) / 5.2(3): DiagramEq at one level ⇔ structural iso matching the lists
  let xs : (Σ v : S.Vertex, (M v).carrier) → Occurrence K S (W.asSystem hμ B) :=
    fun p => ⟨p.1, j p.1 p.2⟩
  obtain ⟨θ, _hθiso, hθz⟩ := (W.diagram_iso B Y xs zs hα).1 hdiag
  refine ⟨fun v => (θ.onVertex v).comp (j v), fun v =>
    K.strong_trans (j v) (θ.onVertex v) (hj v) (θ.onVertex_strong v), fun v x => ?_⟩
  -- hθz: zs p = ⟨(xs p).1, θ.onVertex (xs p).1 (xs p).2⟩ = ⟨v, θ.onVertex v (j v x)⟩
  simpa [xs] using hθz ⟨v, x⟩

omit [Nonempty Γ] [Fact (Adm Γ)] in
/-- **`infra_615_scheme_stage_strong`.** Def 5.2(4) compatible increasing strong images: from
`infra_615_scheme_stage_lifts` and `infra_615_scheme_strong_of_lifts`, build retained stage maps
`Sₙ : Mₙ → G(X(n+1))` with `Sₙ₊₁(ι x) = arrIncₙ(Sₙ x)` (FreshStripAbstract `S` / `hS`). -/
theorem infra_615_scheme_stage_strong (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f)
    {δ : Type u} (d : δ → Occurrence K S (W.asSystem hμ B)) (hδ : #δ < μ)
    (z : δ → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X 0) (T.card 0))))
    (hz : (N.atLevel hμ).Lifts (T.bse 0) T.card_base (T.card 0) f d z) :
    ∃ (M : S.Vertex → ℕ → Model K.τ)
      (j : ∀ v n, Language.Embedding K.τ (M v n).carrier ((W.asSystem hμ B).obj v).carrier)
      (ι : ∀ v n, (M v n).carrier → (M v (n + 1)).carrier)
      (Sm : ∀ v n, Language.Embedding K.τ (M v n).carrier
        ((W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X (n + 1)) (T.card (n + 1)))).obj v).carrier)
      (arrInc : ∀ n, SystemArrow K S
        (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X (n + 1)) (T.card (n + 1))))
        (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X (n + 2)) (T.card (n + 2)))))
      (zs : ∀ n, (Σ v : S.Vertex, (M v n).carrier) → Occurrence K S
        (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X (n + 1)) (T.card (n + 1))))),
      (∀ v n, K.Strong (j v n)) ∧ (∀ v n, Model.card (M v n) < μ) ∧
      (∀ v n x, j v (n + 1) (ι v n x) = j v n x) ∧
      (∀ v b, ∃ n x, j v n x = b) ∧
      (∀ n, #(Σ v : S.Vertex, (M v n).carrier) < μ) ∧
      (∀ v n, K.Strong (Sm v n)) ∧
      (∀ n, W.permitted
        (X := (N.atLevel hμ).pres ↥(T.X (n + 1)) (T.card (n + 1)))
        (Y := (N.atLevel hμ).pres ↥(T.X (n + 2)) (T.card (n + 2))) (arrInc n)) ∧
      (∀ n v x, (arrInc n).onVertex v
        ((N.atLevel hμ).e ↥(T.X (n + 1)) (T.card (n + 1)) v x) =
          (N.atLevel hμ).e ↥(T.X (n + 2)) (T.card (n + 2)) v
            ((W.template.onOrder (T.inc (n + 1))).onVertex v x)) ∧
      (∀ v n x, Sm v (n + 1) (ι v n x) = (arrInc n).onVertex v (Sm v n x)) ∧
      (∀ n p, zs n p = ⟨p.1, Sm p.1 n p.2⟩) ∧
      (∀ i, ∃ p : Σ v : S.Vertex, (M v 0).carrier,
        (⟨p.1, j p.1 0 p.2⟩ : Occurrence K S (W.asSystem hμ B)) = d i ∧
        zs 0 p = (N.atLevel hμ).pushOcc (T.inc 0) (T.card 0) (T.card 1) (z i)) ∧
      ∀ n, (N.atLevel hμ).Lifts (T.bse (n + 1)) T.card_base (T.card (n + 1)) f
        (fun p => ⟨p.1, j p.1 n p.2⟩) (zs n) := by
  classical
  let G := N.atLevel hμ
  obtain ⟨M, j, ι, zs, hj, hMc, hι, hcov, hα, hret, hmark, hlift⟩ :=
    infra_615_scheme_stage_lifts hW C hμC hμ0 hlab N hg hclosed T hfresh f hf d hδ z hz
  -- stage inclusion arrows (presentation `arrow` along `inc`)
  choose arrInc harrInc hspecInc using fun n =>
    G.arrow ↥(T.X (n + 1)) ↥(T.X (n + 2)) (T.inc (n + 1)) (T.card (n + 1)) (T.card (n + 2))
  -- strong images of each stage enumeration (Def 5.2(4) / strong_of_lifts)
  have hdiag : ∀ n, W.DiagramEq (X := B) (Y := G.pres ↥(T.X (n + 1)) (T.card (n + 1)))
      (fun p : Σ v : S.Vertex, (M v n).carrier => ⟨p.1, j p.1 n p.2⟩) (zs n) :=
    fun n => lifts_diagramEq G (T.bse (n + 1)) T.card_base (T.card (n + 1)) f _ _ (hlift n) hμ0
  choose Sm0 hSm0 using fun n =>
    infra_615_scheme_strong_of_lifts hW (j := fun v => j v n) (hj := fun v => hj v n)
      (hα n) (zs n) (hdiag n)
  let Sm : ∀ v n, Language.Embedding K.τ (M v n).carrier
      ((W.asSystem hμ (G.pres ↥(T.X (n + 1)) (T.card (n + 1)))).obj v).carrier :=
    fun v n => Sm0 n v
  have hSm : ∀ v n, K.Strong (Sm v n) := fun v n => (hSm0 n).1 v
  have hSz : ∀ n p, zs n p = ⟨p.1, Sm p.1 n p.2⟩ := fun n p => (hSm0 n).2 p.1 p.2
  -- retention: pushOcc(inc) on zs + occMap_arrow_eq_pushOcc
  have hSret : ∀ v n x, Sm v (n + 1) (ι v n x) = (arrInc n).onVertex v (Sm v n x) := by
    intro v n x
    have hEq : (⟨v, Sm v (n + 1) (ι v n x)⟩ : Occurrence K S
        (W.asSystem hμ (G.pres ↥(T.X (n + 2)) (T.card (n + 2))))) =
        ⟨v, (arrInc n).onVertex v (Sm v n x)⟩ := by
      calc
        ⟨v, Sm v (n + 1) (ι v n x)⟩ = zs (n + 1) ⟨v, ι v n x⟩ := (hSz (n + 1) ⟨v, ι v n x⟩).symm
        _ = G.pushOcc (T.inc (n + 1)) (T.card (n + 1)) (T.card (n + 2)) (zs n ⟨v, x⟩) :=
              hret n ⟨v, x⟩
        _ = G.pushOcc (T.inc (n + 1)) (T.card (n + 1)) (T.card (n + 2)) ⟨v, Sm v n x⟩ := by
              rw [hSz n ⟨v, x⟩]
        _ = occMap (arrInc n) ⟨v, Sm v n x⟩ :=
              (PresentationData.occMap_arrow_eq_pushOcc G (T.inc (n + 1)) (T.card (n + 1))
                (T.card (n + 2)) (arrInc n) (hspecInc n) ⟨v, Sm v n x⟩).symm
        _ = ⟨v, (arrInc n).onVertex v (Sm v n x)⟩ := rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
  refine ⟨M, j, ι, Sm, arrInc, zs, hj, hMc, hι, hcov, hα, hSm, harrInc, hspecInc, hSret, hSz,
    hmark, hlift⟩

/-- **`infra_615_scheme_arrow_glue`.** Def 5.2(4) close: postcompose retained stage strong maps into
`G(Γ)` (`ycl` / `push_step`), glue by `exists_strong_of_nat_exhaustion`, assemble `SystemArrow`
(edge naturality), discharge `permitted` by `SatisfiesExhaustion`, and prove base commutation
(`push_base`). -/
theorem infra_615_scheme_arrow_glue (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) (hΓ : #Γ = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f)
    {δ : Type u} (d : δ → Occurrence K S (W.asSystem hμ B)) (hδ : #δ < μ)
    (z : δ → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X 0) (T.card 0))))
    (hz : (N.atLevel hμ).Lifts (T.bse 0) T.card_base (T.card 0) f d z) :
    ∃ g : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ ((N.atLevel hμ).pres Γ hΓ)),
      W.permitted (X := B) (Y := (N.atLevel hμ).pres Γ hΓ) g ∧
      (∀ v x, g.onVertex v (f.onVertex v ((N.atLevel hμ).e J T.card_base v x)) =
        (N.atLevel hμ).e Γ hΓ v ((W.template.onOrder T.emb).onVertex v x)) ∧
      ∀ i, occMap g (d i) = (N.atLevel hμ).pushOcc (T.ycl 0) (T.card 0) hΓ (z i) := by
  classical
  let G := N.atLevel hμ
  obtain ⟨M, j, ι, Sm, arrInc, zs, hj, hMc, hι, hcov, hα, hSm, harrInc, hspecInc, hSret, hSz,
      hmark, hlift⟩ :=
    infra_615_scheme_stage_strong hW C hμC hμ0 hlab N hg hclosed T hfresh f hf d hδ z hz
  -- presentation arrows along stage inclusions into Γ
  choose arrY harrY hspecY using fun n =>
    G.arrow ↥(T.X (n + 1)) Γ (T.ycl (n + 1)) (T.card (n + 1)) hΓ
  -- postcompose stage strong maps into G(Γ)
  let hMap : ∀ v n, Language.Embedding K.τ (M v n).carrier
      ((W.asSystem hμ (G.pres Γ hΓ)).obj v).carrier :=
    fun v n => (arrY n).onVertex v |>.comp (Sm v n)
  have hh : ∀ v n, K.Strong (hMap v n) := fun v n =>
    K.strong_trans _ _ (hSm v n) ((arrY n).onVertex_strong v)
  -- `arrY (n+1) ∘ arrInc n = arrY n` on carriers (e is bijective; specs + `inc_ycl`)
  have harr_comp : ∀ n v z,
      (arrY (n + 1)).onVertex v ((arrInc n).onVertex v z) = (arrY n).onVertex v z := by
    intro n v z
    let e1 := G.e ↥(T.X (n + 1)) (T.card (n + 1)) v
    let x := e1.symm z
    have hz : e1 x = z := e1.apply_symm_apply z
    rw [← hz, hspecInc n v x]
    have h2 := hspecY (n + 1) v ((W.template.onOrder (T.inc (n + 1))).onVertex v x)
    rw [h2, ← W.template.onOrder_comp (T.inc (n + 1)) (T.ycl (n + 2)) v x, T.inc_ycl (n + 1)]
    exact (hspecY n v x).symm
  -- Coherence from stage retention + `harr_comp` (`StripTower.push_step`)
  have hcoh : ∀ v n x y, j v (n + 1) y = j v n x → hMap v (n + 1) y = hMap v n x := by
    intro v n x y hxy
    have hy : y = ι v n x := (j v (n + 1)).injective (hxy.trans (hι v n x).symm)
    subst hy
    change (arrY (n + 1)).onVertex v (Sm v (n + 1) (ι v n x)) =
      (arrY n).onVertex v (Sm v n x)
    rw [hSret v n x]
    exact harr_comp n v (Sm v n x)
  have hglue : ∀ v, ∃ F : Language.Embedding K.τ ((W.asSystem hμ B).obj v).carrier
      ((W.asSystem hμ (G.pres Γ hΓ)).obj v).carrier,
      K.Strong F ∧ ∀ n x, F (j v n x) = hMap v n x := fun v =>
    exists_strong_of_nat_exhaustion ((W.asSystem hμ B).inK v)
      ((W.asSystem hμ (G.pres Γ hΓ)).inK v) (M v) (j v) (hj v)
      (fun n x => ⟨ι v n x, hι v n x⟩) (hcov v) (hMap v) (hh v) (hcoh v)
  choose Fv hFv hFvj using hglue
  -- recover the stage structural isos (same as in strong_of_lifts) for edge `comm`
  have hdiag : ∀ n, W.DiagramEq (X := B) (Y := G.pres ↥(T.X (n + 1)) (T.card (n + 1)))
      (fun p : Σ v : S.Vertex, (M v n).carrier => ⟨p.1, j p.1 n p.2⟩) (zs n) :=
    fun n => lifts_diagramEq G (T.bse (n + 1)) T.card_base (T.card (n + 1)) f _ _ (hlift n) hμ0
  choose θ hθiso hθz using fun n =>
    (W.diagram_iso B (G.pres ↥(T.X (n + 1)) (T.card (n + 1)))
      (fun p : Σ v : S.Vertex, (M v n).carrier => ⟨p.1, j p.1 n p.2⟩) (zs n) (hα n)).1 (hdiag n)
  have hθSm : ∀ v n x, (θ n).onVertex v (j v n x) = Sm v n x := by
    intro v n x
    have h1 := hθz n ⟨v, x⟩
    have h2 := hSz n ⟨v, x⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h1.symm.trans h2)).2
  -- climb along `ι`, preserving `hMap` values
  have climb : ∀ v n k (x : (M v n).carrier),
      ∃ y : (M v (n + k)).carrier, j v (n + k) y = j v n x ∧
        hMap v (n + k) y = hMap v n x := by
    intro v n k x
    induction k with
    | zero => exact ⟨x, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨y, hy, hm⟩ := ih
      refine ⟨ι v (n + k) y, (hι v (n + k) y).trans hy, ?_⟩
      change hMap v (n + k + 1) (ι v (n + k) y) = hMap v n x
      exact (hcoh v (n + k) y (ι v (n + k) y) (hι v (n + k) y)).trans hm
  have j_cast : ∀ v {n m : ℕ} (e : n = m) (x : (M v n).carrier),
      j v m (e ▸ x) = j v n x := by
    intro v n m e x; cases e; rfl
  have hMap_cast : ∀ v {n m : ℕ} (e : n = m) (x : (M v n).carrier),
      hMap v m (e ▸ x) = hMap v n x := by
    intro v n m e x; cases e; rfl
  let gArr : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ (G.pres Γ hΓ)) :=
    { onVertex := Fv
      onVertex_strong := hFv
      comm := by
        intro i j0 hij
        ext x
        obtain ⟨n1, y1, hy1⟩ := hcov i x
        obtain ⟨n2, y2, hy2⟩ := hcov j0 ((W.asSystem hμ B).edge hij x)
        -- `exists_eq_add_of_le` gives `max = nᵢ + kᵢ`
        obtain ⟨k1, hk1⟩ := Nat.exists_eq_add_of_le (le_max_left n1 n2)
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_add_of_le (le_max_right n1 n2)
        have hk2' : n2 + k2 = n1 + k1 := hk2.symm.trans hk1
        obtain ⟨y1', hy1j, -⟩ := climb i n1 k1 y1
        obtain ⟨y2₀, hy2j0, -⟩ := climb j0 n2 k2 y2
        have hxF : Fv i x = hMap i (n1 + k1) y1' := by
          rw [← hy1j.trans hy1, hFvj]
        have heF : Fv j0 ((W.asSystem hμ B).edge hij x) =
            hMap j0 (n1 + k1) (hk2' ▸ y2₀) := by
          rw [← (hy2j0.trans hy2), hFvj, ← hMap_cast j0 hk2' y2₀]
        change (Fv j0) (((W.asSystem hμ B).edge hij) x) =
          ((W.asSystem hμ (G.pres Γ hΓ)).edge hij) (Fv i x)
        rw [hxF, heF]
        simp only [hMap, Language.Embedding.comp_apply]
        rw [← hθSm i (n1 + k1) y1', ← hθSm j0 (n1 + k1) (hk2' ▸ y2₀)]
        rw [hy1j.trans hy1, j_cast j0 hk2' y2₀, hy2j0.trans hy2]
        have hθc := DFunLike.congr_fun ((θ (n1 + k1)).comm hij) x
        have hac := DFunLike.congr_fun ((arrY (n1 + k1)).comm hij) ((θ (n1 + k1)).onVertex i x)
        simp only [Language.Embedding.comp_apply] at hθc hac ⊢
        rw [hθc, hac] }
  refine ⟨gArr, ?_, ?_, ?_⟩
  · let α : ℕ → Type u := fun n => Σ v : S.Vertex, (M v n).carrier
    let xs : ∀ n, α n → Occurrence K S (W.asSystem hμ B) :=
      fun n p => ⟨p.1, j p.1 n p.2⟩
    refine hW.2.2.2.exhaustion (X := B) (Y := G.pres Γ hΓ) gArr (α := α) xs hα
      (fun n => ⟨fun p => ⟨p.1, ι p.1 n p.2⟩, fun p =>
        congrArg (fun x => (⟨p.1, x⟩ : Occurrence _ _ _)) (hι p.1 n p.2)⟩)
      (fun o => by
        obtain ⟨n, x, hx⟩ := hcov o.1 o.2
        exact ⟨n, ⟨o.1, x⟩, congrArg (fun x => (⟨o.1, x⟩ : Occurrence _ _ _)) hx⟩)
      (fun n => by
        have hd1 := hdiag n
        have hd2 := W.diagram_preserved (G.pres ↥(T.X (n + 1)) (T.card (n + 1)))
          (G.pres Γ hΓ) (arrY n) (harrY n) (zs n) (hα n) (hα n)
        have himg :
            (fun i : α n => (⟨(zs n i).1,
              (arrY n).onVertex (zs n i).1 (zs n i).2⟩ :
                Occurrence K S (W.asSystem hμ (G.pres Γ hΓ)))) =
              fun i => ⟨(xs n i).1, Fv (xs n i).1 (xs n i).2⟩ := by
          funext i
          rw [hSz n i]
          change (⟨i.1, (arrY n).onVertex i.1 (Sm i.1 n i.2)⟩ :
              Occurrence K S (W.asSystem hμ (G.pres Γ hΓ))) =
            ⟨i.1, Fv i.1 (j i.1 n i.2)⟩
          rw [hFvj]
          rfl
        exact himg ▸
          W.diagram_trans B (G.pres ↥(T.X (n + 1)) (T.card (n + 1)))
            (G.pres Γ hΓ) (xs n) (zs n) _ hd1 hd2)
  · intro v x
    -- Base commutation: cover `f(e x)`, match via Lifts/PUnit, then `bse_ycl`
    obtain ⟨n, y, hy⟩ := hcov v (f.onVertex v (G.e J T.card_base v x))
    have hFv' : Fv v (f.onVertex v (G.e J T.card_base v x)) = hMap v n y := by
      rw [← hy, hFvj]
    rw [hFv']
    have hP : #PUnit.{u + 1} < μ := by rw [mk_punit]; exact one_lt_aleph0.trans hμ0
    have H := hlift n (β := PUnit.{u + 1})
      (fun _ => (⟨v, G.e J T.card_base v x⟩ : Occurrence K S
        (W.asSystem hμ (G.pres J T.card_base)))) hP
    have hBside :
        (occMap f ⟨v, G.e J T.card_base v x⟩ : Occurrence K S (W.asSystem hμ B)) =
          (⟨v, j v n y⟩ : Occurrence K S (W.asSystem hμ B)) :=
      congrArg (fun z => (⟨v, z⟩ : Occurrence K S (W.asSystem hμ B))) hy.symm
    have hlen : #(PUnit.{u + 1} ⊕ (Σ w : S.Vertex, (M w n).carrier)) < μ := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hμ0.le hP (hα n)
    have hEqG :
        G.pushOcc (T.bse (n + 1)) T.card_base (T.card (n + 1))
            ⟨v, G.e J T.card_base v x⟩ =
          zs n ⟨v, y⟩ := by
      let left := Sum.elim
        (fun _ : PUnit.{u + 1} => occMap f ⟨v, G.e J T.card_base v x⟩)
        (fun p : Σ w : S.Vertex, (M w n).carrier =>
          (⟨p.1, j p.1 n p.2⟩ : Occurrence K S (W.asSystem hμ B)))
      have hxs : left (Sum.inl PUnit.unit) = left (Sum.inr ⟨v, y⟩) := by
        simp only [left, Sum.elim_inl, Sum.elim_inr, hBside]
      exact diagEq_entry_eq left _ hlen H hxs
    have hpush :
        G.pushOcc (T.bse (n + 1)) T.card_base (T.card (n + 1))
            ⟨v, G.e J T.card_base v x⟩ =
          (⟨v, G.e ↥(T.X (n + 1)) (T.card (n + 1)) v
            ((W.template.onOrder (T.bse (n + 1))).onVertex v x)⟩ :
            Occurrence K S (W.asSystem hμ (G.pres ↥(T.X (n + 1)) (T.card (n + 1))))) := by
      simp only [PresentationData.pushOcc, Language.Equiv.symm_apply_apply]
    have hSm' : Sm v n y =
        G.e ↥(T.X (n + 1)) (T.card (n + 1)) v
          ((W.template.onOrder (T.bse (n + 1))).onVertex v x) := by
      have := (hSz n ⟨v, y⟩).symm.trans hEqG.symm
      rw [hpush] at this
      exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
    change (arrY n).onVertex v (Sm v n y) =
      G.e Γ hΓ v ((W.template.onOrder T.emb).onVertex v x)
    rw [hSm', hspecY n v ((W.template.onOrder (T.bse (n + 1))).onVertex v x),
      ← W.template.onOrder_comp (T.bse (n + 1)) (T.ycl (n + 1)) v x, T.bse_ycl (n + 1)]
  · intro i
    obtain ⟨p, hp, hpz⟩ := hmark i
    calc
      occMap gArr (d i) = occMap (arrY 0) (zs 0 p) := by
        rw [← hp, hSz 0 p]
        exact congrArg (Sigma.mk p.1) (hFvj p.1 0 p.2)
      _ = G.pushOcc (T.ycl 1) (T.card 1) hΓ (zs 0 p) :=
        PresentationData.occMap_arrow_eq_pushOcc G _ _ _ _ (hspecY 0) _
      _ = G.pushOcc (T.ycl 0) (T.card 0) hΓ (z i) := by
        rw [hpz, PresentationData.pushOcc_comp, T.inc_ycl]

omit [Nonempty Γ] [Fact (Adm Γ)] in
/-- Realize a bounded tuple in the first fresh substrip, leaving the rest of the
tower available for a prescribed-image exhaustion. -/
theorem general_615_first_lift (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f)
    {δ : Type u} (d : δ → Occurrence K S (W.asSystem hμ B)) (hδ : #δ < μ) :
    ∃ z, (N.atLevel hμ).Lifts (T.bse 1) T.card_base (T.card 1) f d z := by
  have hV : Adm ↥(T.fresh 0) := by
    let e : ↥(T.X 1 \ T.X 0) ↪o ↥(T.fresh 0) :=
      OrderEmbedding.ofStrictMono (fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩) (fun _ _ h => h)
    exact (N.atLevel hμ).adm_mono _ _ (hfresh 0) e ((T.fresh_card 0).trans (T.fresh_cardX 0).symm)
  exact general_615_realize_in_substrip hW C hμC hμ0 hlab N hg hclosed
    T.card_base (T.card 1) (T.bse 1) (T.fresh 0) (T.fresh_card 0) hV
    (fun j => by simpa [← T.bse_inc 0] using T.fresh_side 0 (T.bse 0 j)) f hf d hδ

/-- Exhaust the extension while retaining an already chosen lift in the first substrip. -/
theorem general_615_tower_exhaust_prescribed (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) (hΓ : #Γ = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f)
    {δ : Type u} (d : δ → Occurrence K S (W.asSystem hμ B)) (hδ : #δ < μ)
    (z : δ → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X 1) (T.card 1))))
    (hz : (N.atLevel hμ).Lifts (T.bse 1) T.card_base (T.card 1) f d z) :
    ∃ a : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ ((N.atLevel hμ).pres Γ hΓ)),
      W.permitted (X := B) (Y := (N.atLevel hμ).pres Γ hΓ) a ∧
      (∀ v x, a.onVertex v (f.onVertex v ((N.atLevel hμ).e J T.card_base v x)) =
        (N.atLevel hμ).e Γ hΓ v ((W.template.onOrder T.emb).onVertex v x)) ∧
      ∀ i, occMap a (d i) = (N.atLevel hμ).pushOcc (T.ycl 1) (T.card 1) hΓ (z i) := by
  let U : StripTower Γ J μ :=
    { X := fun n => T.X (n + 1), emb := T.emb, mono := fun n => T.mono (n + 1),
      base := T.baseMem 1, card_base := T.card_base, card := fun n => T.card (n + 1),
      fresh_cardX := fun n => T.fresh_cardX (n + 1), side := fun n => T.side (n + 1) }
  let _ : ∀ n, Fact (Adm ↥(U.X n)) := fun n => (inferInstance : Fact (Adm ↥(T.X (n + 1))))
  exact infra_615_scheme_arrow_glue hW C hμC hμ0 hlab N hg hclosed U
    (fun n => hfresh (n + 1)) hΓ f hf d hδ z hz

/-- **Step 3 (`general_615_tower_exhaust`), with edge naturality.** -/
theorem general_615_tower_exhaust (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
      (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) (hΓ : #Γ = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ ((N.atLevel hμ).pres Γ hΓ)),
      W.permitted (X := B) (Y := (N.atLevel hμ).pres Γ hΓ) g ∧
      ∀ v x, g.onVertex v (f.onVertex v ((N.atLevel hμ).e J T.card_base v x)) =
        (N.atLevel hμ).e Γ hΓ v ((W.template.onOrder T.emb).onVertex v x) := by
  let d : PEmpty.{u + 1} → Occurrence K S (W.asSystem hμ B) := PEmpty.elim
  have hδ : #PEmpty.{u + 1} < μ := by rw [mk_pempty]; exact aleph0_pos.trans hμ0
  obtain ⟨z, hz⟩ := general_615_first_lift hW C hμC hμ0 hlab N hg hclosed T hfresh f hf d hδ
  obtain ⟨a, ha, hc, -⟩ := general_615_tower_exhaust_prescribed hW C hμC hμ0 hlab N hg hclosed
    T hfresh hΓ f hf d hδ z hz
  exact ⟨a, ha, hc⟩


end Tower

/-- A common admissible fresh-strip tower for both clauses of Theorem 6.6. -/
private theorem exists_admissible_strip_tower (N : NaturalPresentation W fs Adm) (hμ0 : ℵ₀ ≤ μ)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ)
    (hμ : μ ∈ W.eligible) :
    ∃ (Γ : Type u) (_ : LinearOrder Γ) (_ : Nonempty Γ) (_ : Fact (Adm Γ))
      (T : StripTower Γ I μ), #Γ = μ ∧ (∀ n, Fact (Adm ↥(T.X n))) ∧
      ∀ n, Adm ↥(T.X (n + 1) \ T.X n) := by
  classical
  let G := N.atLevel hμ
  let H : Type u := ℕ ×ₗ lvlOrder μ
  have : Nonempty H := ⟨toLex (0, Classical.arbitrary (lvlOrder μ))⟩
  have hH : #H = μ := freshOrder_card hμ0
  let Jplus : Type u := FreshOrder I μ
  have : Nonempty Jplus := ⟨Sum.inlₗ (Classical.arbitrary I)⟩
  let emb : I ↪o Jplus := sumLexEmbedLeftIncl I H
  let ιH : H ↪o Jplus :=
    OrderEmbedding.ofStrictMono (fun h => Sum.inrₗ h) (fun _ _ h => (Sum.Lex.inr_lt_inr_iff).mpr h)
  let strip : Set Jplus := Set.range ιH
  let V : ℕ → Set Jplus := fun n => freshFiber (J := I) μ n
  have hJplus : #Jplus = μ := by
    apply le_antisymm
    · change #(I ⊕ H) ≤ μ
      rw [mk_sum, lift_id, lift_id, hI, hH, add_eq_self hμ0]
    · exact hH.symm.trans_le (mk_le_of_injective ιH.injective)
  have hstrip : IsConvexRegion strip := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ c hac hcb
    rcases h : ofLex c with x | y
    · have hc : c = Sum.inlₗ x := eq_inlₗ h
      subst hc
      exact absurd hac (not_le.mpr (Sum.Lex.inl_lt_inr _ _))
    · have hc : c = Sum.inrₗ y := eq_inrₗ h
      subst hc
      exact ⟨y, rfl⟩
  have hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip := fun n =>
    ⟨freshFiber_convex μ n, freshFiber_card hμ0 n, fun x hx => by
      obtain ⟨a, rfl⟩ := hx; exact ⟨toLex (n, a), rfl⟩⟩
  have hcover : Set.range emb ∪ strip = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases h : ofLex x with l | y
    · exact Or.inl ⟨l, by rw [eq_inlₗ h]; rfl⟩
    · exact Or.inr ⟨y, (eq_inrₗ h).symm⟩
  have hdisj : Disjoint (Set.range emb) strip := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨h, hh⟩
    exact (Sum.Lex.inl_lt_inr _ _).ne' hh
  obtain ⟨Tw, -, hfr⟩ := infra_615_stripTower_of_strip (μ := μ) I hI Jplus emb strip V
    hJplus hstrip (by rw [mk_range_eq _ ιH.injective, hH]) hV (freshFiber_disjoint μ) hcover hdisj
  have hpad : IsPadded (lvlOrder μ) :=
    ⟨⟨Set.univ, by rw [Cardinal.mk_univ, mk_lvlOrder hμ0],
      subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩
  have : Fact (Adm Jplus) :=
    ⟨G.adm_mono I Jplus Fact.out emb (hJplus.trans hI.symm)⟩
  have : ∀ n, Fact (Adm ↥(Tw.X n)) := fun n =>
    ⟨G.adm_mono I _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
  have hfresh : ∀ n, Adm ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
    rw [hfr n]
    let e : lvlOrder μ ↪o ↥(V n) :=
      OrderEmbedding.ofStrictMono (fun a => ⟨Sum.inrₗ (toLex (n, a)), ⟨a, rfl⟩⟩)
        (fun a b hab =>
          Subtype.mk_lt_mk.mpr ((Sum.Lex.inr_lt_inr_iff).mpr
            ((Prod.Lex.toLex_lt_toLex).mpr (Or.inr ⟨rfl, hab⟩))))
    exact G.adm_mono (lvlOrder μ) _ (N.adm_padded _ hpad) e
      ((freshFiber_card hμ0 n).trans (mk_lvlOrder hμ0).symm)
  exact ⟨Jplus, inferInstance, inferInstance, inferInstance, Tw, hJplus, inferInstance, hfresh⟩

/-- **Theorem 6.6, amalgamation (`general_66_amalgamation`).** Paper (aec.tex 2643): "At
  sufficiently closed
levels, C has amalgamation." Both extensions embed into a fresh-strip `A⁺ = G(I ⊕ₗ (ℕ ×ₗ lvlOrder
μ))`
over `A = G(I)` by `general_615_tower_exhaust`. -/
theorem general_66_amalgamation (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ) {I : Type u} [LinearOrder I] [Nonempty I]
      [Fact (Adm I)] (hI : #I = μ)
 {B₀ B₁ : W.Object μ hμ}
    (f₀ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₁))
    (hf₀ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₀) f₀)
    (hf₁ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₁) f₁) :
    (∃ (Z : W.Object μ hμ) (g₀ : SystemArrow K S (W.asSystem hμ B₀) (W.asSystem hμ Z))
        (g₁ : SystemArrow K S (W.asSystem hμ B₁) (W.asSystem hμ Z)),
        W.permitted (X := B₀) (Y := Z) g₀ ∧ W.permitted (X := B₁) (Y := Z) g₁ ∧
        ∀ v x, g₀.onVertex v (f₀.onVertex v x) = g₁.onVertex v (f₁.onVertex v x)) := by
  let G := N.atLevel hμ
  obtain ⟨Jplus, _, _, _, Tw, hJplus, _, hfresh⟩ :=
    exists_admissible_strip_tower N hμ0.le hI hμ
  obtain ⟨g₀, hg₀, hcomm₀⟩ :=
    general_615_tower_exhaust hW.core C hμC hμ0 hlab N hg hclosed Tw hfresh hJplus f₀ hf₀
  obtain ⟨g₁, hg₁, hcomm₁⟩ :=
    general_615_tower_exhaust hW.core C hμC hμ0 hlab N hg hclosed Tw hfresh hJplus f₁ hf₁
  refine ⟨G.pres Jplus hJplus, g₀, g₁, hg₀, hg₁, fun v x => ?_⟩
  -- Both embeddings fix G(I) by the tower base map `G(Tw.emb)`.
  have hx₀ := hcomm₀ v ((G.e I Tw.card_base v).symm x)
  have hx₁ := hcomm₁ v ((G.e I Tw.card_base v).symm x)
  rw [(G.e I Tw.card_base v).apply_symm_apply x] at hx₀ hx₁
  exact hx₀.trans hx₁.symm

/-- **Theorem 6.6, sufficiency (`general_66_sufficiency`).** Paper (aec.tex 2643): if the diagrams
  of `v₀`, `v₁`
"agree on all parameter queries in A of size at most g(|v_i| + ℵ₀)", an amalgam over `A`
identifying them
exists. -/
theorem general_66_sufficiency (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ) {I : Type u} [LinearOrder I] [Nonempty I]
      [Fact (Adm I)] (hI : #I = μ)
 {B₀ B₁ : W.Object μ hμ}
    (f₀ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₁))
    (hf₀ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₀) f₀)
    (hf₁ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₁) f₁) :
    ∀ {σ : Cardinal.{u}}, ℵ₀ ≤ σ → σ < μ → ∀ {α : Type u}, #α ≤ σ →
      ∀ (d₀ : α → Occurrence K S (W.asSystem hμ B₀)) (d₁ : α → Occurrence K S (W.asSystem hμ B₁)),
        (∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
          #β ≤ g σ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (c i)) d₀) (Sum.elim (fun i => occMap f₁ (c i)) d₁)) →
        (∃ (Z : W.Object μ hμ) (g₀ : SystemArrow K S (W.asSystem hμ B₀) (W.asSystem hμ Z))
            (g₁ : SystemArrow K S (W.asSystem hμ B₁) (W.asSystem hμ Z)),
            W.permitted (X := B₀) (Y := Z) g₀ ∧ W.permitted (X := B₁) (Y := Z) g₁ ∧
            (∀ v x, g₀.onVertex v (f₀.onVertex v x) = g₁.onVertex v (f₁.onVertex v x)) ∧
            ∀ i, occMap g₀ (d₀ i) = occMap g₁ (d₁ i)) := by
  intro σ hσ hσμ α hα d₀ d₁ htest
  let G := N.atLevel hμ
  obtain ⟨Γ, _, _, _, T, hΓ, _, hfresh⟩ := exists_admissible_strip_tower N hμ0.le hI hμ
  have hδ := hα.trans_lt hσμ
  obtain ⟨z, hz₀⟩ := general_615_first_lift hW.core C hμC hμ0 hlab N hg hclosed T hfresh f₀ hf₀
    d₀ hδ
  -- The testing bound makes this *same* z a lift of the second tuple.
  have hz₁ : G.Lifts (T.bse 1) hI (T.card 1) f₁ d₁ z := by
    intro β c hc
    have hfull := (hg.2.2 hμC hμ0 hlab hI f₀ f₁ hf₀ hf₁ hσ (hclosed σ hσ hσμ) hα d₀ d₁).2 htest c hc
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hfull) (hz₀ c hc)
  obtain ⟨a₀, ha₀, hbase₀, hmark₀⟩ := general_615_tower_exhaust_prescribed
    hW.core C hμC hμ0 hlab N hg hclosed T hfresh hΓ f₀ hf₀ d₀ hδ z hz₀
  obtain ⟨a₁, ha₁, hbase₁, hmark₁⟩ := general_615_tower_exhaust_prescribed
    hW.core C hμC hμ0 hlab N hg hclosed T hfresh hΓ f₁ hf₁ d₁ hδ z hz₁
  refine ⟨G.pres Γ hΓ, a₀, a₁, ha₀, ha₁, fun v x => ?_, fun i => (hmark₀ i).trans (hmark₁ i).symm⟩
  obtain ⟨y, rfl⟩ := (G.e I hI v).surjective x
  exact (hbase₀ v y).trans (hbase₁ v y).symm

/-- **Theorem 6.6 for a scheme (`general_theorem_6_6`).** Paper (aec.tex 2643): "At sufficiently
  closed
levels, C has amalgamation. If A → B₀, B₁ are arrows and v_i are equally indexed bounded tuples in
B_i,
then an amalgam over A identifying v₀ and v₁ exists if and only if their diagrams agree on all
parameter
queries in A of size at most g(|v_i| + ℵ₀)." Here `A = G(I)`, padded; the amalgam is an object `Z`
with
permitted arrows from `B₀`, `B₁`, commuting over `A`. -/
theorem general_theorem_6_6 (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) (hlab : ∀ v, #(fs.Lab v) < μ)
    (N : NaturalPresentation W fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAt W fs C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ) {I : Type u} [LinearOrder I] [Nonempty I]
      [Fact (Adm I)] (hI : #I = μ)
 {B₀ B₁ : W.Object μ hμ}
    (f₀ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B₁))
    (hf₀ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₀) f₀)
    (hf₁ : W.permitted (X := (N.atLevel hμ).pres I hI) (Y := B₁) f₁) :
    (∃ (Z : W.Object μ hμ) (g₀ : SystemArrow K S (W.asSystem hμ B₀) (W.asSystem hμ Z))
        (g₁ : SystemArrow K S (W.asSystem hμ B₁) (W.asSystem hμ Z)),
        W.permitted (X := B₀) (Y := Z) g₀ ∧ W.permitted (X := B₁) (Y := Z) g₁ ∧
        ∀ v x, g₀.onVertex v (f₀.onVertex v x) = g₁.onVertex v (f₁.onVertex v x)) ∧
    ∀ {σ : Cardinal.{u}}, ℵ₀ ≤ σ → σ < μ → ∀ {α : Type u}, #α ≤ σ →
      ∀ (d₀ : α → Occurrence K S (W.asSystem hμ B₀)) (d₁ : α → Occurrence K S (W.asSystem hμ B₁)),
        (∃ (Z : W.Object μ hμ) (g₀ : SystemArrow K S (W.asSystem hμ B₀) (W.asSystem hμ Z))
            (g₁ : SystemArrow K S (W.asSystem hμ B₁) (W.asSystem hμ Z)),
            W.permitted (X := B₀) (Y := Z) g₀ ∧ W.permitted (X := B₁) (Y := Z) g₁ ∧
            (∀ v x, g₀.onVertex v (f₀.onVertex v x) = g₁.onVertex v (f₁.onVertex v x)) ∧
            ∀ i, occMap g₀ (d₀ i) = occMap g₁ (d₁ i)) ↔
        ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))),
          #β ≤ g σ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (c i)) d₀) (Sum.elim (fun i => occMap f₁ (c i)) d₁) := by
  refine ⟨general_66_amalgamation hW C hμC hμ0 hlab N hg hclosed hI f₀ f₁ hf₀ hf₁,
    fun {σ} hσ hσμ {α} hα d₀ d₁ => ⟨general_66_necessity hW C hμC hμ0 hlab N hg hclosed hI f₀ f₁
      hf₀ hf₁ hσ hσμ hα d₀ d₁,
      general_66_sufficiency hW C hμC hμ0 hlab N hg hclosed hI f₀ f₁ hf₀ hf₁ hσ hσμ hα d₀ d₁⟩⟩


end

end AEC.General
