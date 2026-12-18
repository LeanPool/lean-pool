/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalTemplateGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartPresentation

/-! # Infra84 strip iso -/

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

/-- In the pullback presentation used for the strip, the base chart is realized by a
permitted arrow of the original scheme. Retain the actual realization from Lemma 8.3:
an arbitrary bijective identification of the carriers could move a distinguished name. -/
theorem infra_84_strip_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    {D : Template83G W P R DD SL Hc} (chart : Template83ChartBaseTerms D)
    {T : Set Cardinal.{u}} (hT : Tail W.eligible T) (hLang : ∀ μ ∈ T, SL.L.card < μ)
    {μ : Cardinal.{u}} (hμ : μ ∈ T) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] [Fact (IsPadded I)] (hcard : #I = μ) (hI : #I ∈ D.T) :
    let N := chPullNaturalPresentation Hc SL.fs SL.pres T hT hLang
    ∃ a : SystemArrow K S (W.asSystem (hT.1 hμ) (N.pres hμ I hcard))
        (W.asSystem (D.hT.1 hI) (D.X I hI)),
      (∀ v, Function.Bijective (a.onVertex v)) ∧
      (∀ v x, a.onVertex v (N.e hμ I hcard v (chart.chartBaseTerm I hI v x)) =
        D.eX I hI v x) ∧ W.permitted _ (D.X I hI) a := by
  subst μ
  obtain ⟨a, ha, hpt⟩ := chart.baseTerm_realizes I hI
  refine ⟨a, ?_, hpt, ha⟩
  intro v
  refine ⟨(a.onVertex v).injective, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := (D.eX I hI v).surjective y
  exact ⟨_, hpt v x⟩

end AEC
