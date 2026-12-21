/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemRepHostGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemRepImageGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart embedding sends the representation in J_H + W_H to the sample.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374): "the positions representing u in J_H + W_H." The
`J_H + W_H` representation of the entry (`repLH`) is sent by `lexSumEmb83 φJ φW` to the
representation of the matching occurrence of `Y` (`ExpWit83.repL`, `BMChartMatch83`).
Piece of `infra_83_bm_elem_general`. Proved from `infra_83_bm_elem_rep_host_general` (`repLH`)
and `infra_83_bm_elem_rep_image_general` (that term sent by `lexSumEmb83 φJ φW`). -/
theorem infra_83_bm_elem_rep_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t) :
    ∃ u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α),
      SL.fs.realize y.1 u =
        (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2) ∧
      SL.fs.realize y.1 ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
          (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ =
        (E.Sm.eL y.1).symm (E.Sm.toL.onVertex y.1 ys) := by
  obtain ⟨u, htag, hco, hH⟩ := infra_83_bm_elem_rep_host_general D I hI y
  exact ⟨u, hH, infra_83_bm_elem_rep_image_general D I hI N κ B E φJ φW hm y s hs0 hs hy ys t ht
    hys u htag hco hH⟩

end
end AEC
