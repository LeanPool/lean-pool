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
- step: G carries the entry in L_H to the sample occurrence in L.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382): "The host-order embedding identifies u with u_*."
`G` is substitution along `lexSumEmb83 φJ φW`, read through `genL` and `eL` (`hGdef`). Realization
commutes with that substitution (`realize_map`), so `G` carries `toLH y` to `toL` of the
occurrence whose representation is the image of the representation of `y`.
Piece of `infra_83_bm_elem_general`. -/
theorem infra_83_bm_elem_arrow_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hGdef : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x))
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (hH : SL.fs.realize y.1 u =
      (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2))
    (hS : SL.fs.realize y.1 ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
        (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ =
      (E.Sm.eL y.1).symm (E.Sm.toL.onVertex y.1 ys)) :
    G.onVertex y.1 ((D.toLH I hI).onVertex y.1 y.2) = E.Sm.toL.onVertex y.1 ys := by
  rw [← (D.genL I hI y.1).apply_symm_apply ((D.toLH I hI).onVertex y.1 y.2), ← hH, hGdef,
    SL.fs.realize_map, hS, (E.Sm.eL y.1).apply_symm_apply]

end
end AEC
