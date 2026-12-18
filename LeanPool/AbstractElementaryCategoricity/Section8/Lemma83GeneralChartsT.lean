/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.NaturalPresentationT
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ChartsSizeGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralCharts

/-!
# Lemma 8.3, any scheme: the pulled-back template and natural presentation for every chart kind

`Lemma83GeneralCharts.lean` and `Lemma83GeneralChartPresentation.lean` pull the base template
`W.template` back along the chart-colimit order `Ch Hc 0` (the `X`/`J` side). This file repeats the
construction for an arbitrary chart kind `kd : Fin 3`, with horizontal terms over the order `I`
(`ChPullLabelT`, `chPullTemplateT`, `chPullFST`, `chPullNaturalPresentationT`). For `kd = 1` this is
the natural presentation of `Y_I = F(Z_I)` with horizontal finite-support terms, which Lemma 8.4's
designated-part testing needs (layout (8): `U_H ∪ A_{H'}` inside `U_{H'}`).
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u v


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (kd : Fin 3)

/-- A pulled-back label stores a finite-stage term and its stage. The input positions select the
finite support on which that term is placed in the chart colimit. -/
structure ChPullLabelT (fs : W.template.FiniteSupport) (v : S.Vertex) where
  /-- The finite stage representing the label for the selected chart kind. -/
  stage : ℕ
  /-- The term supported at that finite chart stage. -/
  term : SupportTerm (fs.Lab v) (fs.arity v) (G Hc kd stage)

/-- The base template after substituting the chart-colimit order. -/
noncomputable def chPullTemplateT : TermTemplate K S where
  present I := W.template.present (Ch Hc kd I)
  onOrder f := W.template.onOrder (chMap Hc kd f)
  onOrder_id v x := by
    have hfun := infra_83_colMap_functor (hG Hc kd) (hG_id Hc kd) (hG_comp Hc kd)
    calc
      _ = (W.template.onOrder (OrderIso.refl _).toOrderEmbedding).onVertex v x :=
        congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.1 _)
      _ = x := W.template.onOrder_id v x
  onOrder_comp f g v x := by
    have hfun := infra_83_colMap_functor (hG Hc kd) (hG_id Hc kd) (hG_comp Hc kd)
    calc
      _ = (W.template.onOrder ((chMap Hc kd f).trans (chMap Hc kd g))).onVertex v x :=
        congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.2 _ _ _ f g)
      _ = (W.template.onOrder (chMap Hc kd g)).onVertex v
          ((W.template.onOrder (chMap Hc kd f)).onVertex v x) :=
        W.template.onOrder_comp _ _ v x

/-- Realize a finite-stage term at the chart points selected by an increasing input list. -/
noncomputable def chPullRealizeT (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (t : SupportTerm (ChPullLabelT Hc kd fs v) (fun a => a.stage + 1) I) :
    ((chPullTemplateT Hc kd).present I).obj v |>.carrier :=
  (W.template.onOrder (chPointMap Hc kd t.label.stage t.pos t.increasing)).onVertex v
    (fs.realize v t.label.term)

/-- The original template term obtained from a pulled-back label. -/
noncomputable def chPullTermT (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I]
    (t : SupportTerm (ChPullLabelT Hc kd fs v) (fun a => a.stage + 1) I) :
    SupportTerm (fs.Lab v) (fs.arity v) (Ch Hc kd I) :=
  ⟨t.label.term.label,
    fun a => chPointMap Hc kd t.label.stage t.pos t.increasing (t.label.term.pos a),
    (chPointMap Hc kd t.label.stage t.pos t.increasing).strictMono.comp
      t.label.term.increasing⟩

/-- Pulled-back realization is the original realization of the induced chart-order term. -/
theorem chPullRealize_eqT (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (t : SupportTerm (ChPullLabelT Hc kd fs v) (fun a => a.stage + 1) I) :
    chPullRealizeT Hc kd fs v t = fs.realize v (chPullTermT Hc kd fs v t) := by
  change (W.template.onOrder (chPointMap Hc kd t.label.stage t.pos t.increasing)).onVertex v
      (fs.realize v t.label.term) = _
  rw [fs.realize_map]
  rfl

/-- Every value of the pulled-back template has a finite-stage realization. -/
theorem chPullRealize_surjectiveT (fs : W.template.FiniteSupport)
    {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex) :
    Function.Surjective (chPullRealizeT Hc kd fs v (I := I)) := by
  intro x
  obtain ⟨t, rfl⟩ := fs.realize_surjective v x
  obtain ⟨U, y, hy⟩ := OCol83.exists_common
    (OCol83.phiH (hG Hc kd) I)
    (OCol83.phiH_comp (hG Hc kd) (hG_comp Hc kd) I)
    (OCol83.phiH_id (hG Hc kd) (hG_id Hc kd) I) t.pos
  let k := U.1.card.pred
  have hcard : U.1.card = k + 1 := chCardSuccPred U
  let q := U.1.orderEmbOfFin hcard
  have hq : StrictMono q := q.strictMono
  have hmono : StrictMono y := by
    intro a b hab
    exact (OCol83.iota (OCol83.phiH (hG Hc kd) I)
      (OCol83.phiH_comp (hG Hc kd) (hG_comp Hc kd) I)
      (OCol83.phiH_id (hG Hc kd) (hG_id Hc kd) I) U).lt_iff_lt.mp
        (by rw [hy a, hy b]; exact t.increasing hab)
  let label : ChPullLabelT Hc kd fs v := ⟨k, ⟨t.label, y, hmono⟩⟩
  let pulled : SupportTerm (ChPullLabelT Hc kd fs v) (fun a => a.stage + 1) I :=
    ⟨label, q, hq⟩
  refine ⟨pulled, ?_⟩
  change (W.template.onOrder (chPointMap Hc kd k q hq)).onVertex v
      (fs.realize v label.term) =
    fs.realize v t
  rw [fs.realize_map]
  congr 1
  dsimp [label]
  apply SupportTerm.ext_of_label_eq (by rfl)
  intro a
  change chPoint Hc kd U.1.card.pred (y a)
    (U.1.orderEmbOfFin (chCardSuccPred U))
    (U.1.orderEmbOfFin (chCardSuccPred U)).strictMono = t.pos a
  rw [chPoint_orderEmb Hc kd U (y a), hy a]

/-- Substitution in the pulled-back realization is induced by `chMap`. -/
theorem chPullRealize_mapT (fs : W.template.FiniteSupport)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (f : I ↪o J) (v : S.Vertex)
    (t : SupportTerm (ChPullLabelT Hc kd fs v) (fun a => a.stage + 1) I) :
    ((chPullTemplateT Hc kd).onOrder f).onVertex v (chPullRealizeT Hc kd fs v t) =
      chPullRealizeT Hc kd fs v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩ := by
  change (W.template.onOrder (chMap Hc kd f)).onVertex v
      ((W.template.onOrder (chPointMap Hc kd t.label.stage t.pos t.increasing)).onVertex v
        (fs.realize v t.label.term)) =
    (W.template.onOrder
      (chPointMap Hc kd t.label.stage (f ∘ t.pos) (f.strictMono.comp t.increasing))).onVertex v
      (fs.realize v t.label.term)
  rw [← W.template.onOrder_comp]
  exact congrArg (fun e => (W.template.onOrder e).onVertex v (fs.realize v t.label.term))
    (chPointMap_comp Hc kd f t.label.stage t.pos t.increasing)


/-- Relative order of finite-stage points in the chart colimit depends only on the joint order
pattern of the finite support lists. -/
theorem chPointMap_patternT {α : Type v} {I J : Type u} [Finite α] [Nonempty α]
    [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (k : α → ℕ)
    (p : ∀ a, G Hc kd (k a))
    (q : ∀ a, Fin (k a + 1) → I) (r : ∀ a, Fin (k a + 1) → J)
    (hq : ∀ a, StrictMono (q a)) (hr : ∀ a, StrictMono (r a))
    (heq : ∀ a b i j, q a i = q b j ↔ r a i = r b j)
    (hlt : ∀ a b i j, q a i < q b j ↔ r a i < r b j) :
    (∀ a b, chPointMap Hc kd (k a) (q a) (hq a) (p a) =
        chPointMap Hc kd (k b) (q b) (hq b) (p b) ↔
      chPointMap Hc kd (k a) (r a) (hr a) (p a) =
        chPointMap Hc kd (k b) (r b) (hr b) (p b)) ∧
    (∀ a b, chPointMap Hc kd (k a) (q a) (hq a) (p a) <
        chPointMap Hc kd (k b) (q b) (hq b) (p b) ↔
      chPointMap Hc kd (k a) (r a) (hr a) (p a) <
        chPointMap Hc kd (k b) (r b) (hr b) (p b)) :=
  chPointMap_patternKind Hc k kd p q r hq hr heq hlt

/-- Map a supporting position into the colimit of the selected chart kind. -/
noncomputable def chPullPointT (fs : W.template.FiniteSupport) (v : S.Vertex)
    {I : Type u} [LinearOrder I]
    (a : ChPullLabelT Hc kd fs v) (q : Fin (a.stage + 1) → I)
    (hq : StrictMono q) (x : Fin (fs.arity v a.term.label)) : Ch Hc kd I :=
  chPointMap Hc kd a.stage q hq (a.term.pos x)

theorem chPointMap_pair_patternT (fs : W.template.FiniteSupport) (v : S.Vertex)
    {a a' b b' : ChPullLabelT Hc kd fs v} (ha : a = a') (hb : b = b')
    {I : Type u} [LinearOrder I] [Nonempty I]
    (q₀ : Fin (a.stage + 1) → I) (r₀ : Fin (a'.stage + 1) → I)
    (q₁ : Fin (b.stage + 1) → I) (r₁ : Fin (b'.stage + 1) → I)
    (hq₀ : StrictMono q₀) (hr₀ : StrictMono r₀)
    (hq₁ : StrictMono q₁) (hr₁ : StrictMono r₁)
    (heq : ∀ x y, q₀ x = q₁ y ↔
      r₀ (Fin.cast (congrArg (fun l : ChPullLabelT Hc kd fs v => l.stage + 1) ha) x) =
        r₁ (Fin.cast (congrArg (fun l : ChPullLabelT Hc kd fs v => l.stage + 1) hb) y))
    (hlt : ∀ x y, q₀ x < q₁ y ↔
      r₀ (Fin.cast (congrArg (fun l : ChPullLabelT Hc kd fs v => l.stage + 1) ha) x) <
        r₁ (Fin.cast (congrArg (fun l : ChPullLabelT Hc kd fs v => l.stage + 1) hb) y))
    (hltRev : ∀ x y, q₁ y < q₀ x ↔
      r₁ (Fin.cast (congrArg (fun l : ChPullLabelT Hc kd fs v => l.stage + 1) hb) y) <
        r₀ (Fin.cast (congrArg (fun l : ChPullLabelT Hc kd fs v => l.stage + 1) ha) x))
    (x : Fin (fs.arity v a.term.label)) (y : Fin (fs.arity v b.term.label)) :
    (chPullPointT Hc kd fs v a q₀ hq₀ x = chPullPointT Hc kd fs v b q₁ hq₁ y ↔
      chPullPointT Hc kd fs v a' r₀ hr₀
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) ha)) x) =
       chPullPointT Hc kd fs v b' r₁ hr₁
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) hb)) y)) ∧
    (chPullPointT Hc kd fs v a q₀ hq₀ x < chPullPointT Hc kd fs v b q₁ hq₁ y ↔
      chPullPointT Hc kd fs v a' r₀ hr₀
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) ha)) x) <
       chPullPointT Hc kd fs v b' r₁ hr₁
        (Fin.cast (congrArg (fs.arity v)
          (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) hb)) y)) := by
  cases ha
  cases hb
  let stage : Bool → ℕ
    | false => a.stage
    | true => b.stage
  let point : ∀ z : Bool, G Hc kd (stage z)
    | false => a.term.pos x
    | true => b.term.pos y
  let q : ∀ z : Bool, Fin (stage z + 1) → I
    | false => q₀
    | true => q₁
  let r : ∀ z : Bool, Fin (stage z + 1) → I
    | false => r₀
    | true => r₁
  have hq : ∀ z, StrictMono (q z) := by intro z; cases z <;> assumption
  have hr : ∀ z, StrictMono (r z) := by intro z; cases z <;> assumption
  have heq' : ∀ z z' i j, q z i = q z' j ↔ r z i = r z' j := by
    intro z z' i j
    cases z <;> cases z'
    · constructor
      · intro h
        have hij := hq₀.injective h
        subst j
        rfl
      · intro h
        have hij := hr₀.injective h
        subst j
        rfl
    · exact heq i j
    · constructor
      · intro h
        exact ((heq j i).mp h.symm).symm
      · intro h
        exact ((heq j i).mpr h.symm).symm
    · constructor
      · intro h
        have hij := hq₁.injective h
        subst j
        rfl
      · intro h
        have hij := hr₁.injective h
        subst j
        rfl
  have hlt' : ∀ z z' i j, q z i < q z' j ↔ r z i < r z' j := by
    intro z z' i j
    cases z <;> cases z'
    · exact hq₀.lt_iff_lt.trans hr₀.lt_iff_lt.symm
    · exact hlt i j
    · exact hltRev j i
    · exact hq₁.lt_iff_lt.trans hr₁.lt_iff_lt.symm
  have hpat := chPointMap_patternT (Hc := Hc) (kd := kd) (α := Bool) (I := I)
    stage point q r hq hr heq' hlt'
  exact ⟨hpat.1 false true, hpat.2 false true⟩

/-- The pulled-back template inherits finite support from the original template. -/
noncomputable def chPullFST (fs : W.template.FiniteSupport) :
      (chPullTemplateT Hc kd).FiniteSupport where
    Lab v := ChPullLabelT Hc kd fs v
    arity _ a := a.stage + 1
    realize := fun {I} _ _ v t => chPullRealizeT Hc kd fs v t
    realize_surjective := chPullRealize_surjectiveT Hc kd fs
    realize_map := chPullRealize_mapT Hc kd fs
    pattern_vertex := by
      intro I _ _ v n t s hlabel hpos hlt
      classical
      have pairPattern (i j : Fin n)
          (a : Fin (fs.arity v ((t i).label.term.label)))
          (b : Fin (fs.arity v ((t j).label.term.label))) :
          ((chPullTermT Hc kd fs v (t i)).pos a = (chPullTermT Hc kd fs v (t j)).pos b ↔
            (chPullTermT Hc kd fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel i))) a) =
            (chPullTermT Hc kd fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel j))) b)) ∧
          ((chPullTermT Hc kd fs v (t i)).pos a < (chPullTermT Hc kd fs v (t j)).pos b ↔
            (chPullTermT Hc kd fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel i))) a) <
            (chPullTermT Hc kd fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel j))) b)) := by
        exact chPointMap_pair_patternT Hc kd fs v (hlabel i) (hlabel j)
          (t i).pos (s i).pos (t j).pos (s j).pos
          (t i).increasing (s i).increasing (t j).increasing (s j).increasing
          (fun x y => hpos i j x y) (fun x y => hlt i j x y)
          (fun x y => hlt j i y x) a b
      have hpos' : ∀ i j (a : Fin (fs.arity v ((t i).label.term.label)))
          (b : Fin (fs.arity v ((t j).label.term.label))),
          (chPullTermT Hc kd fs v (t i)).pos a = (chPullTermT Hc kd fs v (t j)).pos b ↔
            (chPullTermT Hc kd fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel i))) a) =
            (chPullTermT Hc kd fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel j))) b) := by
        intro i j a b
        exact (pairPattern i j a b).1
      have hlt' : ∀ i j (a : Fin (fs.arity v ((t i).label.term.label)))
          (b : Fin (fs.arity v ((t j).label.term.label))),
          (chPullTermT Hc kd fs v (t i)).pos a < (chPullTermT Hc kd fs v (t j)).pos b ↔
            (chPullTermT Hc kd fs v (s i)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel i))) a) <
            (chPullTermT Hc kd fs v (s j)).pos
              (Fin.cast (congrArg (fs.arity v)
                (congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel j))) b) := by
        intro i j a b
        exact (pairPattern i j a b).2
      have hlabel' : ∀ i, (chPullTermT Hc kd fs v (t i)).label =
          (chPullTermT Hc kd fs v (s i)).label :=
        fun i => congrArg (fun l : ChPullLabelT Hc kd fs v => l.term.label) (hlabel i)
      have hresult := fs.pattern_vertex (I := Ch Hc kd I) v
        (fun i => chPullTermT Hc kd fs v (t i)) (fun i => chPullTermT Hc kd fs v (s i))
        hlabel' hpos' hlt'
      simp only [chPullRealize_eqT]
      exact hresult
    pattern_edge := by
      intro I _ _ i j h a b p p' q q' hp hp' hq hq' hpat
      classical
      let stage : Bool → ℕ
        | false => a.stage
        | true => b.stage
      let qpos : ∀ z : Bool, Fin (stage z + 1) → I
        | false => p
        | true => q
      let rpos : ∀ z : Bool, Fin (stage z + 1) → I
        | false => p'
        | true => q'
      have hqpos : ∀ z, StrictMono (qpos z) := by
        intro z
        cases z with
        | false => exact hp
        | true => exact hq
      have hrpos : ∀ z, StrictMono (rpos z) := by
        intro z
        cases z with
        | false => exact hp'
        | true => exact hq'
      have hEq : ∀ x y k l, qpos x k = qpos y l ↔ rpos x k = rpos y l := by
        intro x y k l
        cases x with
        | false =>
          cases y with
          | false =>
            constructor
            · intro hxy
              have hkl := hp.injective hxy
              subst l
              rfl
            · intro hxy
              have hkl := hp'.injective hxy
              subst l
              rfl
          | true => exact hpat k l |>.1
        | true =>
          cases y with
          | false =>
            constructor
            · intro hxy
              exact ((hpat l k).1.mp hxy.symm).symm
            · intro hxy
              exact ((hpat l k).1.mpr hxy.symm).symm
          | true =>
            constructor
            · intro hxy
              have hkl := hq.injective hxy
              subst l
              rfl
            · intro hxy
              have hkl := hq'.injective hxy
              subst l
              rfl
      have hLt : ∀ x y k l, qpos x k < qpos y l ↔ rpos x k < rpos y l := by
        intro x y k l
        cases x with
        | false =>
          cases y with
          | false =>
            change p k < p l ↔ p' k < p' l
            exact hp.lt_iff_lt.trans hp'.lt_iff_lt.symm
          | true => exact hpat k l |>.2.1
        | true =>
          cases y with
          | false => exact hpat l k |>.2.2
          | true =>
            change q k < q l ↔ q' k < q' l
            exact hq.lt_iff_lt.trans hq'.lt_iff_lt.symm
      let ta : SupportTerm (ChPullLabelT Hc kd fs i) (fun x => x.stage + 1) I :=
        ⟨a, p, hp⟩
      let ta' : SupportTerm (ChPullLabelT Hc kd fs i) (fun x => x.stage + 1) I :=
        ⟨a, p', hp'⟩
      let tb : SupportTerm (ChPullLabelT Hc kd fs j) (fun x => x.stage + 1) I :=
        ⟨b, q, hq⟩
      let tb' : SupportTerm (ChPullLabelT Hc kd fs j) (fun x => x.stage + 1) I :=
        ⟨b, q', hq'⟩
      have hposPattern : ∀ x y,
          ((chPullTermT Hc kd fs i ta).pos x = (chPullTermT Hc kd fs j tb).pos y ↔
            (chPullTermT Hc kd fs i ta').pos x = (chPullTermT Hc kd fs j tb').pos y) ∧
          ((chPullTermT Hc kd fs i ta).pos x < (chPullTermT Hc kd fs j tb).pos y ↔
            (chPullTermT Hc kd fs i ta').pos x < (chPullTermT Hc kd fs j tb').pos y) ∧
          ((chPullTermT Hc kd fs j tb).pos y < (chPullTermT Hc kd fs i ta).pos x ↔
            (chPullTermT Hc kd fs j tb').pos y < (chPullTermT Hc kd fs i ta').pos x) := by
        intro x y
        have hpointPattern := chPointMap_patternT (Hc := Hc) (kd := kd) (α := Bool) (I := I)
          stage (fun
            | false => a.term.pos x
            | true => b.term.pos y)
          qpos rpos hqpos hrpos hEq hLt
        exact ⟨hpointPattern.1 false true, hpointPattern.2 false true,
          hpointPattern.2 true false⟩
      have hresult := fs.pattern_edge (I := Ch Hc kd I) h
        a.term.label b.term.label (chPullTermT Hc kd fs i ta).pos
        (chPullTermT Hc kd fs i ta').pos (chPullTermT Hc kd fs j tb).pos
        (chPullTermT Hc kd fs j tb').pos
        (chPullTermT Hc kd fs i ta).increasing (chPullTermT Hc kd fs i ta').increasing
        (chPullTermT Hc kd fs j tb).increasing (chPullTermT Hc kd fs j tb').increasing
        hposPattern
      change
        (((W.template.present (Ch Hc kd I)).edge h)
          (chPullRealizeT Hc kd fs i ta) = chPullRealizeT Hc kd fs j tb ↔
          ((W.template.present (Ch Hc kd I)).edge h)
            (chPullRealizeT Hc kd fs i ta') = chPullRealizeT Hc kd fs j tb')
      simp only [chPullRealize_eqT]
      exact hresult

theorem chPullPointPatternT {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} {kd : Fin 3}
    (fs : W.template.FiniteSupport) {I J : Type u} [LinearOrder I] [LinearOrder J]
    [Nonempty I] [Nonempty J] {α : Type u}
    (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (ChPullLabelT Hc kd fs (v i))
      (fun a => a.stage + 1) I)
    (U : Set I) (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J)
    {i j : α}
    (a : Fin (fs.arity (v i) (t i).label.term.label))
    (b : Fin (fs.arity (v j) (t j).label.term.label)) :
    (chPointMap Hc kd (t i).label.stage (t i).pos (t i).increasing
      ((t i).label.term.pos a) =
      chPointMap Hc kd (t j).label.stage (t j).pos (t j).increasing
        ((t j).label.term.pos b) ↔
      chPointMap Hc kd (t i).label.stage
        (fun k => ρ ⟨(t i).pos k, hU i k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t i).increasing h)))
        ((t i).label.term.pos a) =
      chPointMap Hc kd (t j).label.stage
        (fun k => ρ ⟨(t j).pos k, hU j k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t j).increasing h)))
        ((t j).label.term.pos b)) ∧
    (chPointMap Hc kd (t i).label.stage (t i).pos (t i).increasing
      ((t i).label.term.pos a) <
      chPointMap Hc kd (t j).label.stage (t j).pos (t j).increasing
        ((t j).label.term.pos b) ↔
      chPointMap Hc kd (t i).label.stage
        (fun k => ρ ⟨(t i).pos k, hU i k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t i).increasing h)))
        ((t i).label.term.pos a) <
      chPointMap Hc kd (t j).label.stage
        (fun k => ρ ⟨(t j).pos k, hU j k⟩)
        (ρ.strictMono.comp (by
          intro k l h
          exact Subtype.mk_lt_mk.mpr ((t j).increasing h)))
        ((t j).label.term.pos b)) := by
  let stage : Bool → ℕ
    | false => (t i).label.stage
    | true => (t j).label.stage
  let point : ∀ z : Bool, G Hc kd (stage z)
    | false => (t i).label.term.pos a
    | true => (t j).label.term.pos b
  let q : ∀ z : Bool, Fin (stage z + 1) → I
    | false => (t i).pos
    | true => (t j).pos
  let qU : ∀ z : Bool, Fin (stage z + 1) → ↥U
    | false => fun k => ⟨(t i).pos k, hU i k⟩
    | true => fun k => ⟨(t j).pos k, hU j k⟩
  let r : ∀ z : Bool, Fin (stage z + 1) → J
    | false => ρ ∘ qU false
    | true => ρ ∘ qU true
  have hq : ∀ z, StrictMono (q z) := by
    intro z
    cases z
    · exact (t i).increasing
    · exact (t j).increasing
  have hr : ∀ z, StrictMono (r z) := by
    intro z
    cases z
    · exact ρ.strictMono.comp (by
        intro k l h
        exact (t i).increasing h)
    · exact ρ.strictMono.comp (by
        intro k l h
        exact (t j).increasing h)
  have heq : ∀ z z' k l, q z k = q z' l ↔ r z k = r z' l := by
    intro z z' k l
    cases z <;> cases z'
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
    · exact ⟨fun h => congrArg ρ (Subtype.ext h), fun h =>
        congrArg Subtype.val (ρ.injective h)⟩
  have hlt : ∀ z z' k l, q z k < q z' l ↔ r z k < r z' l := by
    intro z z' k l
    cases z <;> cases z'
    · simp [q, r, qU, Function.comp_apply]
    · simp [q, r, qU, Function.comp_apply]
    · simp [q, r, qU, Function.comp_apply]
    · simp [q, r, qU, Function.comp_apply]
  have hpat := chPointMap_patternT (Hc := Hc) (kd := kd) (α := Bool) (I := I)
    stage point q r hq hr heq hlt
  exact ⟨hpat.1 false true, hpat.2 false true⟩

/-- Choose the size and padding witnesses for the colimit of the selected chart kind. -/
noncomputable def chPullChartDataT
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (kd : Fin 3)
    {I : Type u} [LinearOrder I]
    (hI : IsPadded I) (h0 : ℵ₀ ≤ #I) (hL : SL.L.card ≤ #I) :
    {_h : #(Charts83G.Ch Hc kd I) = #I // IsPadded (Charts83G.Ch Hc kd I)} := by
  obtain ⟨hcard, hpadded⟩ := infra_83_charts_size_padded Hc I hI h0 hL kd
  exact ⟨hcard, hpadded⟩

/-- The scheme object presented by the order of the selected chart colimit. -/
noncomputable def chPullPresentationObjectT
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (kd : Fin 3)
    (fs : W.template.FiniteSupport)
    (N : General.NaturalPresentation W fs (fun I _ => IsPadded I))
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hLang : ∀ μ, μ ∈ T → SL.L.card < μ)
    {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [Nonempty I] [Fact (IsPadded I)] (hI : #I = μ) :
    (W.restrictEligible T hT.1 hT.2).Object μ hμ := by
  have h0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
  have hL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
  let d := chPullChartDataT Hc kd Fact.out h0 hL
  let CI := Charts83G.Ch Hc kd I
  haveI : Nonempty CI := ⟨(charts83_coord_emb Hc kd I).some (Classical.choice inferInstance)⟩
  haveI : Fact (IsPadded CI) := ⟨d.property⟩
  exact N.pres (hT.1 hμ) CI (d.val.trans hI)

/-- Identify the selected chart colimit presentation with its scheme object at each vertex. -/
noncomputable def chPullPresentationEquivT
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (kd : Fin 3)
    (fs : W.template.FiniteSupport)
    (N : General.NaturalPresentation W fs (fun I _ => IsPadded I))
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hLang : ∀ μ, μ ∈ T → SL.L.card < μ)
    {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [Nonempty I] [Fact (IsPadded I)] (hI : #I = μ)
    (v : S.Vertex) :
    ((chPullTemplateT Hc kd).present I).obj v |>.carrier ≃[K.τ]
      (((W.restrictEligible T hT.1 hT.2).asSystem hμ
        (chPullPresentationObjectT Hc kd fs N T hT hLang hμ I hI)).obj v).carrier := by
  have h0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
  have hL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
  let d := chPullChartDataT Hc kd Fact.out h0 hL
  let CI := Charts83G.Ch Hc kd I
  haveI : Nonempty CI := ⟨(charts83_coord_emb Hc kd I).some (Classical.choice inferInstance)⟩
  haveI : Fact (IsPadded CI) := ⟨d.property⟩
  exact N.e (hT.1 hμ) CI (d.val.trans hI) v

/-- Pull back a natural presentation through the chart-colimit order on an unbounded tail where
the chart language is smaller than every level. -/
noncomputable def chPullNaturalPresentationT
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (kd : Fin 3)
    (fs : W.template.FiniteSupport)
    (N : General.NaturalPresentation W fs (fun I _ => IsPadded I))
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hLang : ∀ μ, μ ∈ T → SL.L.card < μ) :
    General.NaturalPresentationT (W.restrictEligible T hT.1 hT.2)
      (chPullTemplateT Hc kd) (chPullFST Hc kd fs) (fun I _ => IsPadded I) := by
  classical
  let W' := W.restrictEligible T hT.1 hT.2
  refine
    { adm_mono := ?_
      adm_padded := fun _ _ hI => hI
      pres := ?_
      e := ?_
      e_edge := ?_
      arrow := ?_
      natural := ?_ }
  · intro I J _ _ hI f hcard
    exact General.isPadded_of_embedding hI f hcard
  · intro μ hμ I _ _ _ hI
    exact chPullPresentationObjectT Hc kd fs N T hT hLang hμ I hI
  · intro μ hμ I _ _ _ hI v
    exact chPullPresentationEquivT Hc kd fs N T hT hLang hμ I hI v
  · intro μ hμ I _ _ _ hI i j h x
    have h0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
    have hL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
    let d := chPullChartDataT Hc kd Fact.out h0 hL
    let CI := Charts83G.Ch Hc kd I
    have : Nonempty CI := ⟨(charts83_coord_emb Hc kd I).some (Classical.choice inferInstance)⟩
    have : Fact (IsPadded CI) := ⟨d.property⟩
    exact N.e_edge (hT.1 hμ) CI (d.val.trans hI) h x
  · intro μ ν hμ hν I J _ _ _ _ hIadm hJadm f hI hJ
    have hI0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
    have hJ0 : ℵ₀ ≤ #J := by rw [hJ]; exact W.eligible_infinite ν (hT.1 hν)
    have hIL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
    have hJL : SL.L.card ≤ #J := by rw [hJ]; exact (hLang ν hν).le
    obtain ⟨hIC, hIp⟩ := infra_83_charts_size_padded Hc I Fact.out hI0 hIL kd
    obtain ⟨hJC, hJp⟩ := infra_83_charts_size_padded Hc J Fact.out hJ0 hJL kd
    let CI := Charts83G.Ch Hc kd I
    let CJ := Charts83G.Ch Hc kd J
    have : Nonempty CI := ⟨(charts83_coord_emb Hc kd I).some (Classical.choice inferInstance)⟩
    have : Nonempty CJ := ⟨(charts83_coord_emb Hc kd J).some (Classical.choice inferInstance)⟩
    have : Fact (IsPadded CI) := ⟨hIp⟩
    have : Fact (IsPadded CJ) := ⟨hJp⟩
    exact N.arrow (hT.1 hμ) (hT.1 hν) CI CJ (chMap Hc kd f)
      (hIC.trans hI) (hJC.trans hJ)
  · intro μ ν hμ hν I J _ _ _ _ hIadm hJadm hI hJ α hαμ hαν v t U hU ρ
    change μ ∈ T at hμ
    change ν ∈ T at hν
    have hI0 : ℵ₀ ≤ #I := by rw [hI]; exact W.eligible_infinite μ (hT.1 hμ)
    have hJ0 : ℵ₀ ≤ #J := by rw [hJ]; exact W.eligible_infinite ν (hT.1 hν)
    have hIL : SL.L.card ≤ #I := by rw [hI]; exact (hLang μ hμ).le
    have hJL : SL.L.card ≤ #J := by rw [hJ]; exact (hLang ν hν).le
    obtain ⟨hIC, hIp⟩ := infra_83_charts_size_padded Hc I Fact.out hI0 hIL kd
    obtain ⟨hJC, hJp⟩ := infra_83_charts_size_padded Hc J Fact.out hJ0 hJL kd
    let CI := Charts83G.Ch Hc kd I
    let CJ := Charts83G.Ch Hc kd J
    have : Nonempty CI := ⟨(charts83_coord_emb Hc kd I).some (Classical.choice inferInstance)⟩
    have : Nonempty CJ := ⟨(charts83_coord_emb Hc kd J).some (Classical.choice inferInstance)⟩
    have : Fact (IsPadded CI) := ⟨hIp⟩
    have : Fact (IsPadded CJ) := ⟨hJp⟩
    let β := Σ i, Fin (fs.arity (v i) ((t i).label.term.label))
    let upos (i : α) : Fin ((t i).label.stage + 1) → ↥U :=
      fun k => ⟨(t i).pos k, hU i k⟩
    have hupos (i : α) : StrictMono (upos i) := by
      intro k l h
      exact (t i).increasing h
    let moved (i : α) : SupportTerm (ChPullLabelT Hc kd fs (v i))
        (fun a => a.stage + 1) J :=
      ⟨(t i).label, ρ ∘ upos i, ρ.strictMono.comp (hupos i)⟩
    let src (z : β) : CI :=
      (chPullTermT Hc kd fs (v z.1) (t z.1)).pos z.2
    let tgt (z : β) : CJ :=
      (chPullTermT Hc kd fs (v z.1) (moved z.1)).pos z.2
    let Uc : Set CI := Set.range src
    let choose (x : Uc) : β := Classical.choose (Set.mem_range.mp x.2)
    have hchoose (x : Uc) : src (choose x) = x.1 :=
      Classical.choose_spec (Set.mem_range.mp x.2)
    have hpatEq (z w : β) : src z = src w ↔ tgt z = tgt w := by
      rcases z with ⟨i, a⟩
      rcases w with ⟨j, b⟩
      exact (chPullPointPatternT (Hc := Hc) (kd := kd) fs v t U hU ρ a b).1
    have hpatLt (z w : β) : src z < src w ↔ tgt z < tgt w := by
      rcases z with ⟨i, a⟩
      rcases w with ⟨j, b⟩
      exact (chPullPointPatternT (Hc := Hc) (kd := kd) fs v t U hU ρ a b).2
    let gfun (x : Uc) : CJ := tgt (choose x)
    have hgfun : StrictMono gfun := by
      intro x y hxy
      apply (hpatLt (choose x) (choose y)).1
      rw [hchoose x, hchoose y]
      exact hxy
    let γ : Uc ↪o CJ := OrderEmbedding.ofStrictMono gfun hgfun
    have hγ (z : β) :
        γ ⟨src z, ⟨z, rfl⟩⟩ = tgt z := by
      change tgt (choose ⟨src z, ⟨z, rfl⟩⟩) = tgt z
      exact (hpatEq (choose ⟨src z, ⟨z, rfl⟩⟩) z).1
        (hchoose ⟨src z, ⟨z, rfl⟩⟩)
    let mappedTerms : (i : α) →
        SupportTerm (fs.Lab (v i)) (fs.arity (v i)) (Charts83G.Ch Hc kd J) :=
      fun i =>
        ⟨(chPullTermT Hc kd fs (v i) (t i)).label,
          (fun a => γ ⟨(chPullTermT Hc kd fs (v i) (t i)).pos a,
            ⟨⟨i, a⟩, rfl⟩⟩),
          γ.strictMono.comp (chPullTermT Hc kd fs (v i) (t i)).increasing⟩
    have hterms :
        (fun i => chPullTermT Hc kd fs (v i) (moved i)) =
        mappedTerms := by
      funext i
      exact SupportTerm.ext_of_label_eq rfl
        (fun a => by
          change tgt ⟨i, a⟩ = γ ⟨src ⟨i, a⟩, _⟩
          exact (hγ ⟨i, a⟩).symm)
    have hICard := hIC.trans hI
    have hJCard := hJC.trans hJ
    have hnat := N.natural (hT.1 hμ) (hT.1 hν) CI CJ hICard hJCard
      hαμ hαν v (fun i => chPullTermT Hc kd fs (v i) (t i)) Uc
      (by intro i a; exact ⟨⟨i, a⟩, rfl⟩) γ
    change W'.DiagramEq
      (X := chPullPresentationObjectT Hc kd fs N T hT hLang hμ I hI)
      (Y := chPullPresentationObjectT Hc kd fs N T hT hLang hν J hJ)
      (fun i => ⟨v i,
        chPullPresentationEquivT Hc kd fs N T hT hLang hμ I hI (v i)
          ((chPullFST Hc kd fs).realize (v i) (t i))⟩)
      (fun i => ⟨v i,
        chPullPresentationEquivT Hc kd fs N T hT hLang hν J hJ (v i)
          ((chPullFST Hc kd fs).realize (v i) (moved i))⟩)
    dsimp [chPullPresentationObjectT, chPullPresentationEquivT, chPullFST]
    have htarget :
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (fs.realize (v i) (chPullTermT Hc kd fs (v i) (moved i)))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) =
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (fs.realize (v i) (mappedTerms i))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) := by
      funext i
      congr 2
      exact congrArg (fs.realize (v i)) (congrFun hterms i)
    have hsource :
        (fun i => (⟨v i, N.e (hT.1 hμ) CI hICard (v i)
          (fs.realize (v i) (chPullTermT Hc kd fs (v i) (t i)))⟩ :
            Occurrence K S (W.asSystem (hT.1 hμ) (N.pres (hT.1 hμ) CI hICard)))) =
        (fun i => (⟨v i, N.e (hT.1 hμ) CI hICard (v i)
          (chPullRealizeT Hc kd fs (v i) (t i))⟩ :
            Occurrence K S (W.asSystem (hT.1 hμ) (N.pres (hT.1 hμ) CI hICard)))) := by
      funext i
      congr 2
      exact (chPullRealize_eqT (Hc := Hc) (kd := kd) fs (v i) (t i)).symm
    have htargetPull :
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (chPullRealizeT Hc kd fs (v i) (moved i))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) =
        (fun i => (⟨v i, N.e (hT.1 hν) CJ hJCard (v i)
          (fs.realize (v i) (chPullTermT Hc kd fs (v i) (moved i)))⟩ :
            Occurrence K S (W.asSystem (hT.1 hν) (N.pres (hT.1 hν) CJ hJCard)))) := by
      funext i
      congr 2
      exact chPullRealize_eqT (Hc := Hc) (kd := kd) fs (v i) (moved i)
    have hnat' := hnat
    rw [← htarget, hsource, ← htargetPull] at hnat'
    exact hnat'


end Charts83G
end AEC
