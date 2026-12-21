/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmChartDomGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmChartMonoGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: extending the partial chart matches to J_H and W_H.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A W-chart element of the sample is a value of `cL` on the `W` summand (aec.tex 3346 "sorts
for the orders and charts"; the `wSlot` test is chart 2 outside chart 0). -/
theorem infra_83_bm_w_range {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLangData83G W P R} {DD : DistinguishedData W} {M : Type u} [SL.L.Structure M]
    (E : ExpWit83 SL DD M) (x : M) :
    (Language.Structure.RelMap (SL.isChart 2) ![x] ∧
        ¬ Language.Structure.RelMap (SL.isChart 0) ![x]) ↔
      x ∈ Set.range (fun w : E.Sm.Wo.α => E.cL (toLex (Sum.inr w))) := by
  constructor
  · rintro ⟨h2, hn0⟩
    obtain ⟨p, hp⟩ := (E.chart2 x).1 h2
    cases hpL : ofLex p with
    | inl j =>
        have h0 : Language.Structure.RelMap (SL.isChart 0) ![x] := (E.chart0 x).2 ⟨j, by
          rw [← hp, ← toLex_ofLex p, hpL, E.cL_inl]⟩
        exact (hn0 h0).elim
    | inr w =>
        exact ⟨w, by rw [← hp, ← toLex_ofLex p, hpL]⟩
  · rintro ⟨w, hw⟩
    change E.cL (toLex (Sum.inr w)) = x at hw
    refine ⟨(E.chart2 x).2 ⟨toLex (Sum.inr w), hw⟩, ?_⟩
    intro h0
    obtain ⟨j, hj⟩ := (E.chart0 x).1 h0
    have hc : E.cL (toLex (Sum.inr w)) = E.cL (toLex (Sum.inl j)) := by
      rw [hw, ← hj, E.cL_inl]
    cases (show Sum.inr w = Sum.inl j by
      simpa [ofLex_toLex] using congrArg ofLex (E.cL_inj hc))

/-- English (Lemma 8.3 proof, aec.tex 3378-3381): "Choose the sample with order saturation above λ.
Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample
orders. In a recursion of at most λ steps, each next position specifies an order pattern over at
most λ earlier positions, and sample order saturation realizes it. The initial partial maps are
order embeddings by the recorded comparisons. We are not extending a map of the entire expanded term
hull." The partial maps send a chart position that is a term over the bundle of `s` (`2|s| ≤ N`,
3376 "Comparing two such positions requires at most twice a fixed finite arity") to that term in
the sample; they are well defined and order preserving by the transfer, and extend by
`OrderSat83.extend_orderEmbedding_linear`.
interpretation: `1 ≤ N`, because a closed term is read on a singleton and `BMSample83.transfer`
needs a
nonempty support (aec.tex 3376; the assembly uses `N = 2(q + 2)`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_charts_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      (hI : #I ∈ D.T)
    (N : ℕ) (hN : 1 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (hJ : #(D.JH I hI).α < κ) (hW : #(D.WH I hI).α < κ) :
    ∃ (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α),
      BMChartMatch83 D B E φJ φW := by
  let cW : E.Sm.Wo.α → B.M := fun w => E.cL (toLex (Sum.inr w))
  have hWinj : Function.Injective cW := by
    intro a b h
    have := E.cL_inj h
    exact Sum.inr_injective (congrArg ofLex this)
  have hEHJ : ∀ a, ChartTest83 (D.lstr I hI) (SL.isChart 0) none (D.cJH I hI a) :=
    fun a => ⟨(D.chartLink I hI).1 a, trivial⟩
  have hSJ : ∀ x, ChartTest83 B.str (SL.isChart 0) none x ↔ x ∈ Set.range E.cJ := by
    intro x
    rw [ChartTest83]
    simpa using E.chart0 x
  have hEHW : ∀ a, ChartTest83 (D.lstr I hI) (SL.isChart 2) (some (SL.isChart 0))
      (D.cWH I hI a) := by
    intro a
    obtain ⟨h2, h0⟩ := (D.chartLink I hI).2.1 a
    exact ⟨h2, h0⟩
  have hSW : ∀ x, ChartTest83 B.str (SL.isChart 2) (some (SL.isChart 0)) x ↔ x ∈ Set.range cW := by
    intro x
    rw [ChartTest83]
    exact infra_83_bm_w_range E x
  have hordW : ∀ a b, @Language.Structure.RelMap SL.L _ B.str 2 (SL.chartLt 2)
      ![cW a, cW b] ↔ a < b := by
    intro a b
    rw [E.lt2, Sum.Lex.inr_lt_inr_iff]
  obtain ⟨DomJ, fJ, hmemJ, hagJ⟩ :=
    infra_83_bm_chart_dom_general D I hI N hN κ B (D.cJH I hI) E.cJ E.cJ_inj
      (SL.isChart 0) none hEHJ hSJ
  obtain ⟨eJ, heJ⟩ :=
    infra_83_bm_chart_mono_general D I hI N hN κ B (D.cJH I hI) E.cJ DomJ fJ hmemJ hagJ
      (SL.chartLt 0) (D.chartLink I hI).2.2.1 E.lt0
  obtain ⟨φJ, hφJ⟩ :=
    OrderSat83.extend_orderEmbedding_linear (OrderSat83.OrderSaturated.mono B.hsat E.satJ) hJ
      DomJ eJ
  obtain ⟨DomW, fW, hmemW, hagW⟩ :=
    infra_83_bm_chart_dom_general D I hI N hN κ B (D.cWH I hI) cW hWinj
      (SL.isChart 2) (some (SL.isChart 0)) hEHW hSW
  obtain ⟨eW, heW⟩ :=
    infra_83_bm_chart_mono_general D I hI N hN κ B (D.cWH I hI) cW DomW fW hmemW hagW
      (SL.chartLt 2) (D.chartLink I hI).2.2.2 hordW
  obtain ⟨φW, hφW⟩ :=
    OrderSat83.extend_orderEmbedding_linear (OrderSat83.OrderSaturated.mono B.hsat E.satW) hW
      DomW eW
  refine ⟨φJ, φW, ?_, ?_⟩
  · intro s hs t z hz
    have hzD : z ∈ DomJ := (hmemJ z).2 ⟨s, hs, t, hz⟩
    have hval := hagJ ⟨z, hzD⟩ s hs t hz
    rw [← heJ ⟨z, hzD⟩, ← hφJ ⟨z, hzD⟩] at hval
    exact hval
  · intro s hs t z hz
    have hzD : z ∈ DomW := (hmemW z).2 ⟨s, hs, t, hz⟩
    have hval := hagW ⟨z, hzD⟩ s hs t hz
    rw [← heW ⟨z, hzD⟩, ← hφW ⟨z, hzD⟩] at hval
    exact hval

end
end AEC
