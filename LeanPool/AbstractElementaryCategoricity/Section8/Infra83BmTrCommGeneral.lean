/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrows commute with the inclusions.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Sum

/-- The chart embedding on `J_H` and the inclusion of `J` into `J + W` agree, on the left
summand, with the inclusion of `J_H` into `J_H + W_H` followed by `lexSumEmb83`. -/
theorem lexSumEmb83_left {A A' B B' : Type u}
    [LinearOrder A] [LinearOrder A'] [LinearOrder B] [LinearOrder B']
    (f : A ↪o A') (g : B ↪o B') :
    (sumLexEmbedLeftIncl A B).trans (Charts83G.lexSumEmb83 f g) =
      f.trans (sumLexEmbedLeftIncl A' B') := by
  refine RelEmbedding.ext fun a => ?_
  simp [sumLexEmbedLeftIncl, Charts83G.lexSumEmb83, OrderEmbedding.coe_ofStrictMono,
    RelEmbedding.trans_apply, ofLex_toLex]

/-- English (Lemma 8.3 proof, aec.tex 3382): "The host-order embedding identifies u with u_* and
embeds X_H into X." The two host-order arrows commute with `X_H → Y_H → L_H` and `X → Y → L`:
on generators this is `genXL` and `Sample83G.overX` together with naturality of substitution
along `φJ` and `lexSumEmb83 φJ φW`, and the presentations are bijective.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_bm_toA_general`. -/
theorem infra_83_bm_tr_comm_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hA : ∀ v x, toA.onVertex v (D.genX I hI v x) =
      E.Sm.eJ v ((W.template.onOrder φJ).onVertex v x))
    (hG : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x)) :
    ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
      E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)) := by
  intro v x
  obtain ⟨z, rfl⟩ := (D.genX I hI v).surjective x
  rw [D.genXL I hI v z, hG, hA, E.Sm.overX]
  rw [← W.template.onOrder_comp (sumLexEmbedLeftIncl (D.JH I hI).α (D.WH I hI).α)
      (Charts83G.lexSumEmb83 φJ φW),
    ← W.template.onOrder_comp φJ (sumLexEmbedLeftIncl E.Sm.J.α E.Sm.Wo.α),
    lexSumEmb83_left φJ φW]

end
end AEC
