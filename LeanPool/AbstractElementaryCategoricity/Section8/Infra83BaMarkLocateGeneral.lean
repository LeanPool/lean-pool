/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmToAGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmMarkGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: G sends each mark entry of Y_H to the sample mark.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3379, 3378): "The host-order embedding identifies u with
u_*"; "Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective
sample orders." Each mark entry is the constant `markC` (`hmarkC`), supported on a singleton
(`markSupp`). `G` carries it to `toL` of the sample mark entry (`ExpWit83.markC`).
interpretation: the identification is `G : L_H → L`, not a map `Y_H → Y`. -/
theorem infra_83_ba_mark_locate_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (_hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 2 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hGdef : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x)) :
    ∃ σ : D.bIdx I hI ≃ E.Sm.M.bIdx, ∀ k,
      (⟨(D.b I hI k).1, G.onVertex (D.b I hI k).1
          ((D.toLH I hI).onVertex (D.b I hI k).1 (D.b I hI k).2)⟩ :
          Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) =
        ⟨(E.Sm.M.b (σ k)).1, E.Sm.toL.onVertex (E.Sm.M.b (σ k)).1 (E.Sm.M.b (σ k)).2⟩ := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  obtain ⟨σ, hσ⟩ := infra_83_bm_mark_general D I hI N κ B E hN
  refine ⟨σ, fun k => ?_⟩
  have hs0 : ({i0} : Finset I).Nonempty := Finset.singleton_nonempty i0
  have hcard : 2 * ({i0} : Finset I).card ≤ N := by
    simp [Finset.card_singleton, hN]
  have hs := D.markSupp I hI k {i0} hs0
  obtain ⟨ys, hGys, htv⟩ := infra_83_bm_elem_general D I hI N κ B E φJ φW hm G hGdef
    (D.b I hI k) {i0} hs0 hcard hs
  have hb := hσ k {i0} hs0 hcard ys htv
  rw [hb]
  simp [hGys]

end
end AEC
