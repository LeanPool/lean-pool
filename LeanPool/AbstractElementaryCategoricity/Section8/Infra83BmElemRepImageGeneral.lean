/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemRepLabelGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemRepCoordGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart embedding sends that representation to the sample occurrence.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378, 3382): "the positions representing u in
J_H + W_H"; "The specified positions match those representing an actual tuple u_* ∈ Y"; "The
host-order embedding identifies u with u_*." The support term from `repLH` is sent by
`lexSumEmb83 φJ φW` to the `J + W` representation of the matching occurrence (`ExpWit83.repL`),
using `BMChartMatch83` and the identification `occH y = tH s t`, `E.occ ⟨y.1, ys⟩ = B.tv s t`.
Piece of `infra_83_bm_elem_rep_general`. Proved from `infra_83_bm_elem_rep_label_general` and
`infra_83_bm_elem_rep_coord_general`: the two make the pushed term equal to `ExpWit83.repL`. -/
theorem infra_83_bm_elem_rep_image_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (_hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (htag : @Language.Structure.RelMap SL.L _ (D.lstr I hI) 1 (SL.repTag 2 y.1 u.label)
        ![D.occH I hI ⟨y.1, y.2⟩])
    (hco : ∀ k : Fin (SL.fs.arity y.1 u.label),
      @Language.Structure.funMap SL.L _ (D.lstr I hI) 1 (SL.coord 2 k) ![D.occH I hI ⟨y.1, y.2⟩] =
        Sum.elim (D.cJH I hI) (D.cWH I hI) (ofLex (u.pos k)))
    (_hH : SL.fs.realize y.1 u = (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2)) :
    SL.fs.realize y.1 ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
        (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ =
      (E.Sm.eL y.1).symm (E.Sm.toL.onVertex y.1 ys) := by
  obtain ⟨t', -, huniq', hco', hreal'⟩ := E.repL y.1 ys
  have hlab := infra_83_bm_elem_rep_label_general D I hI N κ B E y s hs0 hs ys t ht hys u htag t'
    huniq'
  have hpos := infra_83_bm_elem_rep_coord_general D I hI N κ B E φJ φW hm y s hs0 hs ys t ht hys u
    hco t' hlab hco'
  have htEq : t' = ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
      (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ :=
    SupportTerm.ext_of_label_eq hlab.symm hpos
  rw [← htEq]
  exact hreal'

end
end AEC
