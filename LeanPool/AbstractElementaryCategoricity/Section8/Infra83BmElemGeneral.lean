/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemTermGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemRepGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemArrowGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: matching one entry with an actual sample element.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378, 3382): "Coordinate functions and representations
preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of
indices per position. ... The specified positions match those representing an actual tuple
u_* ∈ Y ... The host-order embedding identifies u with u_*." An entry `y` of `Y_H` supported in `s`
(`2|s| ≤ N`) is a term over the bundle of `s` (`Template83G.occTerm`); the same term in the sample
is
an occurrence `y_*` of the sample's `Y` (`vtxH`, `ExpWit83.vtx`), whose `J + W` representation is
the
`φ`-image of that of `y` (`repLH`, `ExpWit83.repL`, `BMChartMatch83`), so `G` carries the image of
`y` in `L_H` to the image of `y_*` in `L`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`.
Proved from `infra_83_bm_elem_term_general`, `infra_83_bm_elem_rep_general`, and
`infra_83_bm_elem_arrow_general`. -/
theorem infra_83_bm_elem_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      (hI : #I ∈ D.T)
    (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hGdef : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x))
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2)) :
    ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier,
      G.onVertex y.1 ((D.toLH I hI).onVertex y.1 y.2) = E.Sm.toL.onVertex y.1 ys ∧
      ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
        D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t := by
  obtain ⟨ys, ⟨t, ht⟩, htv⟩ :=
    infra_83_bm_elem_term_general D I hI N κ B E y s hs0 hs hy
  obtain ⟨u, hH, hS⟩ :=
    infra_83_bm_elem_rep_general D I hI N κ B E φJ φW hm y s hs0 hs hy ys t ht htv
  exact ⟨ys, infra_83_bm_elem_arrow_general D I hI E φJ φW G hGdef y ys u hH hS, htv⟩

end
end AEC
