/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.DDFixed
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalOccGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalMarkGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalRetGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalWitGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalDdGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalSuppGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalChartlinkGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalSmallGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalRepGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalDdgenGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Evaluate the extracted term data on H: the objects, charts and expansion data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Finite-support term representatives for the base chart of the template. -/
structure Template83ChartBaseTerms {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) where
  /-- The labeled base-chart term representing a point or occurrence of the given presentation. -/
  chartBaseTerm : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (_hI : #I ∈ D.T) (v : S.Vertex),
    ((D.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
      ((W.template.present (Charts83G.Ch Hc 0 I)).obj v).carrier
  chartBaseTerm_edge : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) {i j : S.Vertex} (h : S.specified i j)
    (x : ((D.F.present I).obj (Sum.inl i)).carrier),
    (W.template.present (Charts83G.Ch Hc 0 I)).edge h (chartBaseTerm I hI i x) =
      chartBaseTerm I hI j
        ((D.F.present I).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
  chartBaseTerm_natural : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
    (hI : #I ∈ D.T) (hJ : #J ∈ D.T) (v : S.Vertex)
    (x : ((D.F.present I).obj (Sum.inl v)).carrier),
    chartBaseTerm J hJ v ((D.F.onOrder f).onVertex (Sum.inl v) x) =
      (W.template.onOrder (Charts83G.chMap Hc 0 f)).onVertex v
        (chartBaseTerm I hI v x)
  /-- The chart names the same base object, not just isomorphic vertex carriers. -/
  baseTerm_realizes : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T),
    ∃ a : SystemArrow K S
        (W.asSystem (D.hT.1 hI) (Charts83G.Xo Hc D.toEvalCol83G SL.pres I hI))
        (W.asSystem (D.hT.1 hI) (D.X I hI)),
      W.permitted _ (D.X I hI) a ∧ ∀ v x,
        a.onVertex v (Charts83G.eXo Hc D.toEvalCol83G SL.pres I hI v
          (chartBaseTerm I hI v x)) = D.eX I hI v x

/-- The upper chart identification on all nonempty orders, with its actual
permitted realization at eligible levels. -/
structure Template83ChartUpperTerms {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) where
  /-- The term of the upper chart representing a vertex occurrence. -/
  upperTerm : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((D.F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
      ((W.template.present (Charts83G.Ch Hc 1 I)).obj v).carrier
  upperTerm_natural : ∀ (I J : Type u) [LinearOrder I] [Nonempty I]
    [LinearOrder J] [Nonempty J] (f : I ↪o J) (v : S.Vertex)
    (x : ((D.F.present I).obj (Sum.inr v)).carrier),
    upperTerm J v ((D.F.onOrder f).onVertex (Sum.inr v) x) =
      (W.template.onOrder (Charts83G.chMap Hc 1 f)).onVertex v (upperTerm I v x)
  upperTerm_realizes : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T),
    ∃ a : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.Y I hI))
        (W.asSystem (D.hT.1 hI) (Charts83G.Yo Hc D.toEvalCol83G SL.pres I hI)),
      W.permitted (X := D.Y I hI)
        (Y := Charts83G.Yo Hc D.toEvalCol83G SL.pres I hI) a ∧
      ∀ v x, a.onVertex v (D.eY I hI v x) =
        Charts83G.eYo Hc D.toEvalCol83G SL.pres I hI v (upperTerm I v x)

/-- The term representatives and realization identities for the template's charts. -/
structure Template83ChartProvenance {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) : Prop where
  baseTerms : Nonempty (Template83ChartBaseTerms D)
  upperTerms : Nonempty (Template83ChartUpperTerms D)
  template_eq : D.F = Charts83G.FbT Hc

/-- English (Lemma 8.3 proof, aec.tex 3362-3370): "Write the resulting chart orders as J_H, W_H,
Z_H, and the underlying objects as X_H, Y_H, L_H. The evaluation and representation functions give
both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation
equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples.
... The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H." From an
evaluation of the colours on `H` (on a possibly smaller tail of levels) the general template whose
expanded structure is that evaluation.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): second piece of
`infra_83_evaluate_on_H_general` (the template fields other than `EvalCol83G`). It is not split
further yet: the later field groups (`hpres`/`hmark`, reducts and witness covers, distinguished
data, retractions and supports) hold only for the canonical construction of `F^b`, `eX`, `eY`
from the charts of `EH`, so they become lemmas once that construction is written as definitions.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): now proved from that construction
(`Lemma83GeneralCharts`, `Lemma83GeneralChartsObj`: `J_I, Z_I, W_I` the chart colimits of the
witness hulls, `F^b`, `X_I = N.pres J_I`, `Y_I = N.pres Z_I`, `L_I = N.pres (J_I + W_I)`) and the
leaves `infra_83_chart_order_general`, `infra_83_colMap_functor`, `infra_83_charts_size_general`,
`infra_83_XY_transport_general` and the field groups `infra_83_eval_{occ,mark,ret,wit,dd,supp,
chartlink}_general`; the field group `occTerm`/`vtxH`/`repLH` from `infra_83_eval_rep_general`
(REPAIR OF STUB DECOMPOSITION, Dec 9). -/
theorem infra_83_eval_template_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    (hSL : DDFixedAt DD SL.pres SL.ft) :
    ∃ (T' : Set Cardinal.{u}) (hT' : EligibleSubclass W.eligible T') (h : T' ⊆ A.T)
      (D : Template83G W P R DD SL Hc),
      D.toEvalCol83G = A.restrict T' hT' h ∧ Template83ChartProvenance D := by
  classical
  open Charts83G in
  obtain ⟨hinj, hrF, hrR⟩ := infra_83_eval_occ_general Hc A SL.pres
  open Charts83G in
  obtain ⟨bIdx, b, hmk, hmR, hmS⟩ := infra_83_eval_mark_general Hc A SL.pres
  open Charts83G in
  obtain ⟨ret, hrE, hrS⟩ := infra_83_eval_ret_general (_DD := DD) Hc A SL.pres
  open Charts83G in
  obtain ⟨w1, w2, w3⟩ := infra_83_eval_wit_general (_DD := DD) Hc A SL.pres
  open Charts83G in
  obtain ⟨d1, d2, d3, d4⟩ := infra_83_eval_dd_general (DD := DD) Hc A harr hSL
  open Charts83G in
  obtain ⟨hfin, rX, rL⟩ := infra_83_eval_supp_general (_DD := DD) Hc A SL.pres
  open Charts83G in
  have hlink := infra_83_eval_chartlink_general (_DD := DD) Hc A
  open Charts83G in
  obtain ⟨hoT, hvH, hrL⟩ := infra_83_eval_rep_general Hc A
  refine ⟨A.T, A.hTEligible, subset_rfl,
    { toEvalCol83G := A.restrict A.T A.hTEligible subset_rfl
      F := Charts83G.FbT Hc
      X := Charts83G.Xo Hc A SL.pres
      Y := Charts83G.Yo Hc A SL.pres
      incl := Charts83G.inclo Hc A SL.pres
      bIdx := bIdx, b := b
      eX := Charts83G.eXo Hc A SL.pres
      eY := Charts83G.eYo Hc A SL.pres
      hpres := fun I _ _ _ hI => ⟨fun v x => by
          change Charts83G.eYo Hc A SL.pres I hI v ((Charts83G.XY Hc).ι I v
            ((Charts83G.eXo Hc A SL.pres I hI v).symm (Charts83G.eXo Hc A SL.pres I hI v x))) = _
          exact congrArg (fun z => Charts83G.eYo Hc A SL.pres I hI v ((Charts83G.XY Hc).ι I v z))
            ((Charts83G.eXo Hc A SL.pres I hI v).symm_apply_apply x),
        fun i j h x => Charts83G.eXo_edge Hc A SL.pres I hI h x,
        fun i j h x => Charts83G.eYo_edge Hc A SL.pres I hI h x⟩
      hmark := hmk
      JH := fun I _ _ _ _ => ⟨Charts83G.Ch Hc 0 I⟩
      ZH := fun I _ _ _ _ => ⟨Charts83G.Ch Hc 1 I⟩
      WH := fun I _ _ _ _ => ⟨Charts83G.Ch Hc 2 I⟩
      genX := Charts83G.eXo Hc A SL.pres
      genX_edge := fun I _ _ _ hI i j h x => Charts83G.eXo_edge Hc A SL.pres I hI h x
      JHcard := fun I _ _ _ hI => (Charts83G.size Hc A I hI).1 0 |>.1
      JHpadded := fun I _ _ _ hI => (Charts83G.size Hc A I hI).1 0 |>.2
      JHmap := fun I J _ _ _ _ _ _ f _ _ => Charts83G.chMap Hc 0 f
      baseTerm := fun I _ _ _ _ v =>
        Language.Equiv.refl K.τ ((W.template.present (Charts83G.Ch Hc 0 I)).obj v).carrier
      baseTerm_edge := fun I _ _ _ hI i j h x => by
        rfl
      baseTerm_natural := fun I J _ _ _ _ _ _ f hI hJ v x => by
        rfl
      genY := Charts83G.eYo Hc A SL.pres
      LH := Charts83G.Lo Hc A SL.pres
      toLH := Charts83G.toLo Hc A SL.pres
      genL := Charts83G.eLo Hc A SL.pres
      genL_edge := fun I _ _ _ hI i j h x => Charts83G.eLo_edge Hc A SL.pres I hI h x
      ddGenX := fun hSL' I _ _ _ hI => (infra_83_eval_ddgen_general Hc A hSL').1 I hI
      ddGenL := fun hSL' I _ _ _ hI => (infra_83_eval_ddgen_general Hc A hSL').2 I hI
      genXL := fun I _ _ _ hI v x => by
        change Charts83G.eLo Hc A SL.pres I hI v ((Charts83G.XY Hc).lam I v
          ((Charts83G.eYo Hc A SL.pres I hI v).symm (Charts83G.eYo Hc A SL.pres I hI v
            ((Charts83G.XY Hc).ι I v ((Charts83G.eXo Hc A SL.pres I hI v).symm
              (Charts83G.eXo Hc A SL.pres I hI v x)))))) = _
        rw [Language.Equiv.symm_apply_apply, Language.Equiv.symm_apply_apply,
          (Charts83G.XY Hc).lam_ι]
      occH := Charts83G.occo Hc A SL.pres, occH_inj := hinj, hredF := hrF, hredR := hrR
      witIncl := w1, witL := w2, witOrd := w3
      ddIncl := d1, ddL := d2, ddOrdX := d3, ddOrdY := d4
      ret := ret, hretEval := hrE, hmarkC := hmR, markSupp := hmS
      finitary := hfin
      smallF := fun I _ _ _ hI => Charts83G.infra_83_eval_small_general Hc A I hI
      retSupp := hrS
      cJH := Charts83G.cH Hc A 0, cWH := Charts83G.cH Hc A 2, chartLink := hlink
      repX := rX, repL := rL, occTerm := hoT, vtxH := hvH, repLH := hrL }, rfl, ?_⟩
  refine ⟨?_, ?_, rfl⟩
  · refine ⟨{
      chartBaseTerm := ?_
      chartBaseTerm_edge := ?_
      chartBaseTerm_natural := ?_
      baseTerm_realizes := ?_ }⟩
    · intro I _ _ _ hI v
      exact Language.Equiv.refl K.τ
        ((W.template.present (Charts83G.Ch Hc 0 I)).obj v).carrier
    · intro I _ _ _ hI i j h x
      rfl
    · intro I J _ _ _ _ _ _ f hI hJ v x
      rfl
    · intro I _ _ _ hI
      exact ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), fun _ _ => rfl⟩
  · refine ⟨{
      upperTerm := fun I _ _ v => Language.Equiv.refl K.τ
        ((W.template.present (Charts83G.Ch Hc 1 I)).obj v).carrier
      upperTerm_natural := fun I J _ _ _ _ f v x => rfl
      upperTerm_realizes := ?_ }⟩
    intro I _ _ _ hI
    refine ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), ?_⟩
    intro v x
    rfl

end
end AEC
