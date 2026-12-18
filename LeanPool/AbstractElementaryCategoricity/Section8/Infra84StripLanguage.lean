/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Tail
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartsT
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralDesignatedTesting

/-! # Infra84 strip language -/

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

namespace Lemma83Data

variable (D : Lemma83Data W P) (fs : D.template.FiniteSupport)

/-- A term label tagged by the template vertex at which it is realized. -/
abbrev StripLabel := Σ v, fs.Lab v
/-- The support arity of a vertex-tagged term label. -/
abbrev stripArity (l : D.StripLabel fs) := fs.arity l.1 l.2

/-- Evaluate both sorts in the *same* upper object. An X label is read across
the specified inclusion; it is not an unrelated choice of a Y representative. -/
def stripOcc {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
    Occurrence K S (W.asSystem (D.val I hI).hμ (D.val I hI).Y) := by
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    exact (D.val I hI).incl.mapOcc ⟨v, D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩
  | inr v => exact ⟨v, D.eY I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩

theorem stripOcc_surjective {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) : Function.Surjective (D.stripOcc fs hI) := by
  rintro ⟨v, x⟩
  obtain ⟨t, ht⟩ := fs.realize_surjective (Sum.inr v) ((D.eY I hI v).symm x)
  refine ⟨⟨⟨Sum.inr v, t.label⟩, t.pos, t.increasing⟩, ?_⟩
  exact Sigma.ext rfl (heq_of_eq ((congrArg (D.eY I hI v) ht).trans
    ((D.eY I hI v).apply_symm_apply x)))

/-- Reading a strip term commutes with the marked-pair arrow induced by an
order embedding, including X labels read through the inclusion. -/
theorem stripOcc_along {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    (f : I ↪o J) (a : MarkedArrow K S W P (D.val I hI) (D.val J hJ))
    (hX : ∀ v x, a.onX.onVertex v (D.eX I hI v x) =
      D.eX J hJ v ((D.template.onOrder f).onVertex (Sum.inl v) x))
    (hY : ∀ v x, a.onY.onVertex v (D.eY I hI v x) =
      D.eY J hJ v ((D.template.onOrder f).onVertex (Sum.inr v) x))
    (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
    a.onY.mapOcc (D.stripOcc fs hI t) =
      D.stripOcc fs hJ (SupportTerm.along f t) := by
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    change (SystemArrow.comp (D.val I hI).incl a.onY).mapOcc
        ⟨v, D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)⟩ = _
    rw [a.comm]
    change (D.val J hJ).incl.mapOcc
        ⟨v, a.onX.onVertex v (D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩))⟩ =
      (D.val J hJ).incl.mapOcc
        ⟨v, D.eX J hJ v (fs.realize _ ⟨l, f ∘ pos, f.strictMono.comp inc⟩)⟩
    apply congrArg (D.val J hJ).incl.mapOcc
    apply congrArg (fun x => (⟨v, x⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).X)))
    rw [hX]
    exact congrArg (D.eX J hJ v) (fs.realize_map f (Sum.inl v) ⟨l, pos, inc⟩)
  | inr v =>
    change (⟨v, a.onY.onVertex v (D.eY I hI v (fs.realize _ ⟨l, pos, inc⟩))⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).Y)) =
      ⟨v, D.eY J hJ v (fs.realize _ ⟨l, f ∘ pos, f.strictMono.comp inc⟩)⟩
    apply congrArg (fun x => (⟨v, x⟩ :
      Occurrence K S (W.asSystem (D.val J hJ).hμ (D.val J hJ).Y)))
    rw [hY]
    exact congrArg (D.eY J hJ v) (fs.realize_map f (Sum.inr v) ⟨l, pos, inc⟩)

/-- A bounded joint list is preserved when all its positions move along an
order embedding between eligible well-orders. -/
theorem stripDiagram_along {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    (f : I ↪o J) {γ : Type u} (t : γ → SupportTerm (D.StripLabel fs) (D.stripArity fs) I)
    (hγI : #γ < #I) (hγJ : #γ < #J) :
    W.DiagramEq (X := (D.val I hI).Y) (Y := (D.val J hJ).Y)
      (D.stripOcc fs hI ∘ t) (D.stripOcc fs hJ ∘ fun i => SupportTerm.along f (t i)) := by
  obtain ⟨a, hX, hY⟩ := D.arrows I J f hI hJ
  have h := W.diagram_preserved (D.val I hI).Y (D.val J hJ).Y a.onY a.onY_arrow
    (D.stripOcc fs hI ∘ t) (by simpa [(D.values I hI).1] using hγI)
    (by simpa [(D.values J hJ).1] using hγJ)
  convert h using 1
  funext i
  exact (D.stripOcc_along fs hI hJ f a hX hY (t i)).symm

/-- Y labels use only the old segment. X labels may use all of `H'`,
since the second parameter object is the entire `A_{H'}`. -/
def stripParts : Set (Set (D.StripLabel fs) × Set (Fin 2)) :=
  {({l | l.1.isRight}, {0}), ({l | l.1.isLeft}, Set.univ)}

/-- The reusable Lemma 8.3 certificate. It mentions neither a layout nor a candidate:
bounded lists of doubled-template terms compute actual upper-object diagrams. -/
structure StripLanguage (D : Lemma83Data W P) where
  /-- The finite-support term presentation of the marked-pair template. -/
  fs : D.template.FiniteSupport
  /-- The natural relation on tagged terms used for the strip comparison. -/
  rel : NatRel (D.StripLabel fs) (D.stripArity fs)
  diagram : ∀ {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I ∈ D.T) (hJ : #J ∈ D.T)
    {γ : Type u} (t : γ → SupportTerm _ (D.stripArity fs) I)
    (s : γ → SupportTerm _ (D.stripArity fs) J), #γ < #I → #γ < #J →
      (rel.R t s ↔ W.DiagramEq (X := (D.val I hI).Y) (Y := (D.val J hJ).Y)
        (D.stripOcc fs hI ∘ t) (D.stripOcc fs hJ ∘ s))

end Lemma83Data

/-- Each half of the doubled template uses its chart's finite-stage labels.
For an edge crossing the two halves, compare the two placements of the joint
finite support using the commuting square of the template arrow. -/
private theorem fbT_positiveFiniteSupport {R : Set Cardinal.{u}} {SL : SampleLang83G W P R}
    (Hc : Hulls83G SL) :
    ∃ fs : (Charts83G.FbT Hc).FiniteSupport, ∀ v l, 0 < fs.arity v l := by
  classical
  let F := Charts83G.FbT Hc
  let kind : S.doubled.Vertex → Fin 3 := Sum.elim (fun _ => 0) (fun _ => 1)
  let vertex : S.doubled.Vertex → S.Vertex := Sum.elim id id
  let Lab (v : S.doubled.Vertex) := Charts83G.ChPullLabelT Hc (kind v) SL.fs (vertex v)
  let ar (v) (l : Lab v) := l.stage + 1
  let read {I : Type u} [LinearOrder I] [Nonempty I] (v : S.doubled.Vertex) :
      SupportTerm (Lab v) (ar v) I → ((F.present I).obj v).carrier := by
    cases v with
    | inl v => exact Charts83G.chPullRealizeT Hc 0 SL.fs v
    | inr v => exact Charts83G.chPullRealizeT Hc 1 SL.fs v
  have move {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
      (f : I ↪o J) (v) (t : SupportTerm (Lab v) (ar v) I) :
      (F.onOrder f).onVertex v (read v t) = read v (SupportTerm.along f t) := by
    cases v with
    | inl v => exact Charts83G.chPullRealize_mapT Hc 0 SL.fs f v t
    | inr v => exact Charts83G.chPullRealize_mapT Hc 1 SL.fs f v t
  refine ⟨{
    Lab := Lab, arity := ar, realize := read
    realize_surjective := ?_, realize_map := move
    pattern_vertex := ?_, pattern_edge := ?_
  }, fun _ _ => Nat.succ_pos _⟩
  · intro I _ _ v
    cases v with
    | inl v => exact Charts83G.chPullRealize_surjectiveT Hc 0 SL.fs v
    | inr v => exact Charts83G.chPullRealize_surjectiveT Hc 1 SL.fs v
  · intro I _ _ v
    cases v with
    | inl v => exact (Charts83G.chPullFST Hc 0 SL.fs).pattern_vertex (I := I) v
    | inr v => exact (Charts83G.chPullFST Hc 1 SL.fs).pattern_vertex (I := I) v
  · intro I _ _ i j h a b p p' q q' hp hp' hq hq' hpat
    let xs := Sum.elim p q
    let ys := Sum.elim p' q'
    have heq : ∀ z w, xs z = xs w ↔ ys z = ys w := by
      rintro (k | k) (l | l)
      · exact hp.injective.eq_iff.trans hp'.injective.eq_iff.symm
      · exact (hpat k l).1
      · exact eq_comm.trans ((hpat l k).1.trans eq_comm)
      · exact hq.injective.eq_iff.trans hq'.injective.eq_iff.symm
    have hlt : ∀ z w, xs z < xs w ↔ ys z < ys w := by
      rintro (k | k) (l | l)
      · exact hp.lt_iff_lt.trans hp'.lt_iff_lt.symm
      · exact (hpat k l).2.1
      · exact (hpat l k).2.2
      · exact hq.lt_iff_lt.trans hq'.lt_iff_lt.symm
    obtain ⟨e, he⟩ := Charts83G.finiteConfig_orderIso xs ys heq hlt
    let U := Finset.univ.image xs
    let coord (z) : ↥U := ⟨xs z, Finset.mem_image_of_mem xs (Finset.mem_univ z)⟩
    let : Nonempty ↥U := ⟨coord (.inl 0)⟩
    let ta : SupportTerm (Lab i) (ar i) ↥U := ⟨a, fun k => coord (.inl k), fun _ _ hk => hp hk⟩
    let tb : SupportTerm (Lab j) (ar j) ↥U := ⟨b, fun k => coord (.inr k), fun _ _ hk => hq hk⟩
    have placed (f : ↥U ↪o I) :
        (F.present I).edge h (read i (SupportTerm.along f ta)) = read j (SupportTerm.along f tb) ↔
          (F.present ↥U).edge h (read i ta) = read j tb := by
      rw [← move f i ta, ← move f j tb]
      have hc := DFunLike.congr_fun ((F.onOrder f).comm h) (read i ta)
      simp only [Language.Embedding.comp_apply] at hc
      rw [← hc]
      exact ((F.onOrder f).onVertex j).injective.eq_iff
    let g := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ Finset.univ.image ys))
    have ha : SupportTerm.along g ta = ⟨a, p', hp'⟩ :=
      SupportTerm.ext_of_label_eq rfl fun k => congrArg Subtype.val (he (.inl k))
    have hb : SupportTerm.along g tb = ⟨b, q', hq'⟩ :=
      SupportTerm.ext_of_label_eq rfl fun k => congrArg Subtype.val (he (.inr k))
    have hg := placed g
    rw [ha, hb] at hg
    exact (placed (OrderEmbedding.subtype (· ∈ U))).trans hg.symm

/-- The retained template is the doubled chart construction, so its
positive-arity finite support is available on arbitrary linear orders. -/
theorem infra_84_source_strip_finite_support
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    ∃ fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport,
      ∀ v l, 0 < fs.arity v l := by
  change ∃ fs : source.source.data.F.FiniteSupport, ∀ v l, 0 < fs.arity v l
  rw [source.chart.template_eq]
  exact fbT_positiveFiniteSupport source.source.hulls

/-- The Y chart's natural presentation, restricted to the source tail. -/
noncomputable def infra84SourceStripYPresentation {DD : DistinguishedData W}
    (source : Infra84TailData W P DD) :=
  (Charts83G.chPullNaturalPresentationT source.source.hulls 1 source.source.samples.fs
    source.source.samples.pres source.source.data.T source.source.data.hT
    (fun μ hμ => (source.source.data.hTL μ hμ).2.1)).toNaturalPresentation

/-- Translate doubled-template labels to Y-chart terms, naturally in the
horizontal order. The X case must include the template's X-to-Y edge. -/
structure Infra84StripTranslation (D : Lemma83Data W P) (fs : D.template.FiniteSupport)
    {Tm : TermTemplate K S} (ys : Tm.FiniteSupport) where
  /-- Translate a term of the original chart into a strip term. -/
  term : ∀ {I : Type u} [LinearOrder I],
    SupportTerm (D.StripLabel fs) (D.stripArity fs) I →
      SupportTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys) I
  along : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] (f : I ↪o J)
    (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I),
    term (SupportTerm.along f t) = SupportTerm.along f (term t)

/-- Pull a natural relation back along a natural translation of individual terms. -/
def Infra84StripTranslation.pullRel {D : Lemma83Data W P} {fs : D.template.FiniteSupport}
    {Tm : TermTemplate K S} {ys : Tm.FiniteSupport} (tr : Infra84StripTranslation D fs ys)
    (rel : NatRel (General.SigLab (W := W.withTemplate Tm) ys)
      (General.sigArity (W := W.withTemplate Tm) ys)) :
    NatRel (D.StripLabel fs) (D.stripArity fs) where
  R t s := rel.R (fun i => tr.term (t i)) (fun i => tr.term (s i))
  of_along t s e e' h := by
    apply rel.of_along (fun i => tr.term (t i)) (fun i => tr.term (s i)) e e'
    simpa only [tr.along] using h
  along t s e e' h := by
    have h' := rel.along (fun i => tr.term (t i)) (fun i => tr.term (s i)) e e' h
    simpa only [tr.along] using h'
  reindex t s ι h := rel.reindex (fun i => tr.term (t i)) (fun i => tr.term (s i)) ι h

/-- Every well-order is padded by its entire underlying set. -/
theorem infra_84_wellOrder_padded (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    IsPadded I :=
  ⟨⟨Set.univ, Cardinal.mk_univ, subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩

/-- On each eligible well-order the translation is realized by a permitted
arrow from the actual upper object to the Y-chart presentation. -/
def Infra84StripRealizes
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs)) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T),
    let D := source.toLemma83Data hpack harr hiso
    let N := infra84SourceStripYPresentation source
    letI : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
    ∃ a : SystemArrow K S (W.asSystem (D.val I hI).hμ (D.val I hI).Y)
        (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)),
      W.permitted (X := (D.val I hI).Y) (Y := N.pres hI I rfl) a ∧
      ∀ t, a.mapOcc (D.stripOcc fs hI t) = N.occ hI I rfl (tr.term t)

/-- Choose Y-chart representatives on each label's finite input order, then
substitute positions. The retained upper-chart identification gives naturality
and realizes the translation by a permitted arrow on eligible well-orders. -/
theorem infra_84_source_strip_translation
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (hpositive : ∀ v l, 0 < fs.arity v l) :
    ∃ tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs),
      Infra84StripRealizes source hpack harr hiso fs tr := by
  classical
  let D := source.toLemma83Data hpack harr hiso
  let Tm := Charts83G.chPullTemplateT source.source.hulls 1
  let ys := Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs
  obtain ⟨chart⟩ := source.chart.upperTerms
  let read : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
      SupportTerm (D.StripLabel fs) (D.stripArity fs) I →
        Occurrence K S (Tm.present I) := by
    intro I _ _
    rintro ⟨⟨v, l⟩, pos, inc⟩
    cases v with
    | inl v =>
      exact ⟨v, chart.upperTerm I v ((D.template.present I).edge
        (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl)
        (fs.realize _ ⟨l, pos, inc⟩))⟩
    | inr v => exact ⟨v, chart.upperTerm I v (fs.realize _ ⟨l, pos, inc⟩)⟩
  have read_along {I J : Type u} [LinearOrder I] [Nonempty I]
      [LinearOrder J] [Nonempty J] (f : I ↪o J)
      (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
      read (SupportTerm.along f t) = (Tm.onOrder f).mapOcc (read t) := by
    obtain ⟨⟨v, l⟩, pos, inc⟩ := t
    cases v with
    | inl v =>
      have hc := DFunLike.congr_fun ((D.template.onOrder f).comm
        (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl))
        (fs.realize _ ⟨l, pos, inc⟩)
      simp only [Language.Embedding.comp_apply] at hc
      apply congrArg (fun x => (⟨v, x⟩ : Occurrence K S (Tm.present J)))
      exact ((congrArg (fun x => chart.upperTerm J v ((D.template.present J).edge
          (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x))
        (fs.realize_map f (Sum.inl v) ⟨l, pos, inc⟩).symm).trans
        (congrArg (chart.upperTerm J v) hc.symm)).trans
        (chart.upperTerm_natural I J f v _)
    | inr v =>
      apply congrArg (fun x => (⟨v, x⟩ : Occurrence K S (Tm.present J)))
      exact (congrArg (chart.upperTerm J v)
        (fs.realize_map f (Sum.inr v) ⟨l, pos, inc⟩).symm).trans
        (chart.upperTerm_natural I J f v _)
  let eval : ∀ {I : Type u} [LinearOrder I] [Nonempty I],
      SupportTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys) I →
        Occurrence K S (Tm.present I) :=
    fun t => ⟨t.label.1, ys.realize t.label.1 (General.sigTerm t)⟩
  have eval_along {I J : Type u} [LinearOrder I] [Nonempty I]
      [LinearOrder J] [Nonempty J] (f : I ↪o J)
      (t : SupportTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys) I) :
      eval (SupportTerm.along f t) = (Tm.onOrder f).mapOcc (eval t) := by
    exact congrArg (fun x => (⟨t.label.1, x⟩ : Occurrence K S (Tm.present J)))
      (ys.realize_map f t.label.1 (General.sigTerm t)).symm
  let seed (l : D.StripLabel fs) :
      SupportTerm (D.StripLabel fs) (D.stripArity fs)
        (ULift.{u} (Fin (D.stripArity fs l))) :=
    ⟨l, ULift.up, fun _ _ h => h⟩
  let (l : D.StripLabel fs) : Nonempty (ULift.{u} (Fin (D.stripArity fs l))) :=
    ⟨⟨⟨0, hpositive l.1 l.2⟩⟩⟩
  have hrep (l : D.StripLabel fs) :
      ∃ s : SupportTerm (General.SigLab (W := W.withTemplate Tm) ys)
        (General.sigArity (W := W.withTemplate Tm) ys)
        (ULift.{u} (Fin (D.stripArity fs l))), eval s = read (seed l) := by
    obtain ⟨s, hs⟩ := ys.realize_surjective (read (seed l)).1 (read (seed l)).2
    refine ⟨⟨⟨(read (seed l)).1, s.label⟩, s.pos, s.increasing⟩, ?_⟩
    exact congrArg (fun x => (⟨(read (seed l)).1, x⟩ :
      Occurrence K S (Tm.present (ULift.{u} (Fin (D.stripArity fs l)))))) hs
  choose rep hrep using hrep
  let posMap {I : Type u} [LinearOrder I]
      (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
      ULift.{u} (Fin (D.stripArity fs t.label)) ↪o I :=
    OrderEmbedding.ofStrictMono (fun a => t.pos a.down) (fun _ _ h => t.increasing h)
  let tr : Infra84StripTranslation D fs ys := {
    term := fun t => SupportTerm.along (posMap t) (rep t.label)
    along := fun f t => rfl }
  have hterm {I : Type u} [LinearOrder I] [Nonempty I]
      (t : SupportTerm (D.StripLabel fs) (D.stripArity fs) I) :
      eval (tr.term t) = read t := by
    change eval (SupportTerm.along (posMap t) (rep t.label)) = _
    exact (eval_along (posMap t) (rep t.label)).trans
      ((congrArg (Tm.onOrder (posMap t)).mapOcc (hrep t.label)).trans
        (read_along (posMap t) (seed t.label)).symm)
  refine ⟨tr, ?_⟩
  intro I _ _ _ hI
  let : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  let N := infra84SourceStripYPresentation source
  obtain ⟨a, ha, he⟩ := chart.upperTerm_realizes I hI
  refine ⟨a, ha, ?_⟩
  intro t
  let embed (x : Occurrence K S (Tm.present I)) :
      Occurrence K S (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)) :=
    ⟨x.1, N.e hI I rfl x.1 x.2⟩
  have ht := congrArg embed (hterm t)
  change N.occ hI I rfl (tr.term t) = embed (read t) at ht
  refine Eq.trans ?_ ht.symm
  obtain ⟨⟨v, l⟩, pos, inc⟩ := t
  cases v with
  | inl v =>
    change (⟨v, a.onVertex v ((D.val I hI).incl.onVertex v
      (D.eX I hI v (fs.realize _ ⟨l, pos, inc⟩)))⟩ : Occurrence K S
      (W.asSystem (D.hT.1 hI) (N.pres hI I rfl))) = _
    rw [(D.values I hI).2.1]
    exact congrArg (fun x => (⟨v, x⟩ : Occurrence K S
      (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)))) (he v _)
  | inr v =>
    exact congrArg (fun x => (⟨v, x⟩ : Occurrence K S
      (W.asSystem (D.hT.1 hI) (N.pres hI I rfl)))) (he v _)

/-- Calibrate a bounded joint list in the actual upper object against the
translated list in the concrete Y-chart presentation. This is a joint diagram
statement, including X terms read through the inclusion. -/
theorem infra_84_source_strip_reading
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs))
    (htr : Infra84StripRealizes source hpack harr hiso fs tr)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T)
    {γ : Type u} (t : γ → SupportTerm _ ((source.toLemma83Data hpack harr hiso).stripArity fs) I)
    (hγ : #γ < #I) :
    let D := source.toLemma83Data hpack harr hiso
    let N := infra84SourceStripYPresentation source
    letI : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
    W.DiagramEq (X := (D.val I hI).Y) (Y := N.pres hI I rfl)
      (D.stripOcc fs hI ∘ t) (fun i => N.occ hI I rfl (tr.term (t i))) := by
  let _ : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  obtain ⟨a, ha, hterm⟩ := htr I hI
  have hd := W.diagram_preserved _ _ a ha
    ((source.toLemma83Data hpack harr hiso).stripOcc fs hI ∘ t)
    (by simpa [((source.toLemma83Data hpack harr hiso).values I hI).1] using hγ) hγ
  have heq : (fun i => a.mapOcc ((source.toLemma83Data hpack harr hiso).stripOcc fs hI (t i))) =
      (fun i => (infra84SourceStripYPresentation source).occ hI I rfl (tr.term (t i))) :=
    funext fun i => hterm (t i)
  change W.DiagramEq _ _ _ (fun i => a.mapOcc
    ((source.toLemma83Data hpack harr hiso).stripOcc fs hI (t i))) at hd
  rw [heq] at hd
  exact hd

/-- Calibration may be performed after moving the whole joint list along an
order embedding, without changing its diagram in the actual upper object. -/
theorem infra_84_source_strip_reading_along [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (fs : (source.toLemma83Data hpack harr hiso).template.FiniteSupport)
    (tr : Infra84StripTranslation (source.toLemma83Data hpack harr hiso) fs
      (Charts83G.chPullFST source.source.hulls 1 source.source.samples.fs))
    (htr : Infra84StripRealizes source hpack harr hiso fs tr)
    {I J : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (hI : #I ∈ (source.toLemma83Data hpack harr hiso).T)
    (hJ : #J ∈ (source.toLemma83Data hpack harr hiso).T) (f : I ↪o J)
    {γ : Type u} (t : γ → SupportTerm _ ((source.toLemma83Data hpack harr hiso).stripArity fs) I)
    (hγI : #γ < #I) (hγJ : #γ < #J) :
    let D := source.toLemma83Data hpack harr hiso
    let N := infra84SourceStripYPresentation source
    letI : Fact (IsPadded J) := ⟨infra_84_wellOrder_padded J⟩
    W.DiagramEq (X := (D.val I hI).Y) (Y := N.pres hJ J rfl)
      (D.stripOcc fs hI ∘ t)
      (fun i => N.occ hJ J rfl (SupportTerm.along f (tr.term (t i)))) := by
  have hmove := (source.toLemma83Data hpack harr hiso).stripDiagram_along fs hI hJ f t hγI hγJ
  have hread := infra_84_source_strip_reading source hpack harr hiso fs tr htr hJ
    (fun i => SupportTerm.along f (t i)) hγJ
  simp only [tr.along] at hread
  exact W.diagram_trans _ _ _ _ _ _ hmove hread

/-- Assemble the strip language from the source's finite support, natural
translation into the Y chart, and bounded joint-diagram calibration. -/
theorem infra_84_source_strip_language [CategoricalUnbounded K]
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    Nonempty (source.toLemma83Data hpack harr hiso).StripLanguage := by
  obtain ⟨fs, hpositive⟩ := infra_84_source_strip_finite_support source hpack harr hiso
  obtain ⟨tr, htr⟩ := infra_84_source_strip_translation source hpack harr hiso fs hpositive
  let D := source.toLemma83Data hpack harr hiso
  let N := infra84SourceStripYPresentation source
  refine ⟨⟨fs, tr.pullRel N.natRel, ?_⟩⟩
  intro I J _ _ _ _ _ _ hI hJ γ t s hγI hγJ
  let _ : Fact (IsPadded I) := ⟨infra_84_wellOrder_padded I⟩
  let _ : Fact (IsPadded J) := ⟨infra_84_wellOrder_padded J⟩
  have hreadI := infra_84_source_strip_reading_along source hpack harr hiso fs tr htr
    hI hI (OrderIso.refl I).toOrderEmbedding t hγI hγI
  have hreadJ := infra_84_source_strip_reading_along source hpack harr hiso fs tr htr
    hJ hJ (OrderIso.refl J).toOrderEmbedding s hγJ hγJ
  simp only [SupportTerm.along_refl] at hreadI hreadJ
  change N.NatDiag (fun i => tr.term (t i)) (fun i => tr.term (s i)) ↔ _
  constructor
  · intro hn
    have hn' := hn hI hJ I J rfl rfl hγI hγJ
      (OrderIso.refl I).toOrderEmbedding (OrderIso.refl J).toOrderEmbedding
    simp only [SupportTerm.along_refl] at hn'
    exact W.diagram_trans _ _ _ _ _ _ hreadI
      (W.diagram_trans _ _ _ _ _ _ hn' (W.diagram_symm _ _ _ _ hreadJ))
  · intro hd
    have hn' := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hreadI)
      (W.diagram_trans _ _ _ _ _ _ hd hreadJ)
    apply N.natDiag_of_diagramEq (fun i => tr.term (t i)) (fun i => tr.term (s i))
      hI hJ I J rfl rfl hγI hγJ
      (OrderIso.refl I).toOrderEmbedding (OrderIso.refl J).toOrderEmbedding
    simp only [SupportTerm.along_refl]
    change W.DiagramEq (X := N.pres hI I rfl) (Y := N.pres hJ J rfl)
      (fun i => N.occ hI I rfl (tr.term (t i)))
      (fun i => N.occ hJ J rfl (tr.term (s i)))
    exact hn'

end AEC
