/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmTrArrowGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmTrStrongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmTrDdGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmTrCommGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrows X_H → X and L_H → L of the matched sample.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382, 3368): "The host-order embedding identifies u with u_*
  and
embeds X_H into X"; "They also prove this for maps induced by order embeddings of H, including mixed
sizes ... Since arrows of C are componentwise, these are underlying arrows." The chart embeddings
`φJ`, `φW` induce, through the presentations `X_H = F(J_H)`, `L_H = F(J_H + W_H)` and the sample's
`X = F(J)`, `L = F(J + W)`, arrows of `C` `toA : X_H → X` and `G : L_H → L` commuting with
`X_H → Y_H → L_H` and `X → Y → L` (`genXL`, `Sample83G.overX`). An arrow of `C` is a componentwise
strong system arrow preserving the distinguished data (aec.tex 3301; `Section8Arrows`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`
(as `infra_83_toA_arrow` for one vertex; strongness and specified maps as in `transport83`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hSL : DDFixedAt DD SL.pres SL.ft` is the
hypothesis of `infra_83_evaluate_on_H_general` (Definition 5.2(2), aec.tex 2103 "Fixed distinguished
data are included in this request").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hElab : E.lab = hSL.choose` is not a paper
hypothesis. `ExpWit83.ofExpands` is the only constructor of `E`, and it sets `lab := hSL.choose`. -/
theorem infra_83_bm_toA_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hcompIso : ComponentwiseIso W) {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (hElab : E.lab = hSL.choose)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α) :
    ∃ (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem E.Sm.M.hμ E.Sm.M.X))
      (_htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
      (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
      (_hG : W.permitted (X := D.LH I hI) (Y := E.Sm.L) G),
      (∀ v x, toA.onVertex v (D.genX I hI v x) =
        E.Sm.eJ v ((W.template.onOrder φJ).onVertex v x)) ∧
      (∀ v x, G.onVertex v (D.genL I hI v x) =
        E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x)) ∧
      ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
        E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)) := by
  obtain ⟨toA, hA⟩ := infra_83_bm_tr_arrow_general W (D.X I hI) E.Sm.M.X φJ
    (D.genX I hI) E.Sm.eJ (D.genX_edge I hI) (fun i j h x => E.Sm.eJ_edge h x)
  have hsA := infra_83_bm_tr_strong_general D hLS toA
  have hdA := infra_83_bm_tr_dd_general W hSL φJ (D.genX I hI) E.Sm.eJ toA hA
    (D.ddGenX hSL I hI) (hElab ▸ E.ddX)
  obtain ⟨G, hGeq⟩ := infra_83_bm_tr_arrow_general W (D.LH I hI) E.Sm.L
    (Charts83G.lexSumEmb83 φJ φW) (D.genL I hI) E.Sm.eL
    (D.genL_edge I hI) (fun i j h x => E.Sm.eL_edge h x)
  have hsG := infra_83_bm_tr_strong_general D hLS G
  have hdG := infra_83_bm_tr_dd_general W hSL (Charts83G.lexSumEmb83 φJ φW)
    (D.genL I hI) E.Sm.eL G hGeq (D.ddGenL hSL I hI) (hElab ▸ E.ddL)
  have hcomm := infra_83_bm_tr_comm_general D I hI E φJ φW toA G hA hGeq
  exact ⟨toA, (harr _ _ toA).2 ⟨hsA, hdA⟩, G, (harr _ _ G).2 ⟨hsG, hdG⟩, hA, hGeq, hcomm⟩

end
end AEC
