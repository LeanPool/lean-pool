/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83InsuppInclGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmImgSampleGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the retraction images of a matched entry lie in the embedded X_H.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3383): "The images of u_* under the λ selected actual
retractions belong to the embedded X_H, because their representing positions were included in the
partial matching." For a matched entry `y_*` of `y` (supported in `s`, `2(|s| + 1) ≤ N`) and a
distinguished retraction index `i`, `r_(jdx i)(y_*)` is the `toA`-image of `r_i(y)`: the latter is
supported in `s ∪ {i}` (`Template83G.retSupp`), its evaluation is `retFn` at the `i`-th index
(`hretEval`, `ExpWit83.retEval`), and `infra_83_bm_elem_general` matches it through `G` with the
image of `toA(r_i(y))` (`hcomm`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`.
Proved from `infra_83_insupp_incl_general` and `infra_83_bm_img_sample_general`. -/
theorem infra_83_bm_img_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (hcomm : ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
      E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)))
    (jdx : I → E.AR.index) (hjdx : ∀ i, E.ix (jdx i) = B.base (B.φ i) SL.retSlot)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * (s.card + 1) ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t) :
    ∀ i, ∃ x, toA.onVertex y.1 x = (E.AR.retr (jdx i)).onVertex y.1 ys := by
  intro i
  let s' : Finset I := insert i s
  have hs' : 2 * s'.card ≤ N := by
    have hle : s'.card ≤ s.card + 1 := Finset.card_insert_le i s
    omega
  have hs0' : s'.Nonempty := ⟨i, Finset.mem_insert_self i s⟩
  let xH := D.ret I hI i y.1 y.2
  let yH : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)) :=
    ⟨y.1, (D.incl I hI).onVertex y.1 xH⟩
  have hsuppY := infra_83_insupp_incl_general D I hI y.1 s' xH (D.retSupp I hI i y.1 y.2 s hy)
  obtain ⟨ys', hG, hmatch⟩ :=
    infra_83_bm_elem_general D I hI N κ B E φJ φW hm G hGdef yH s' hs0' hs' hsuppY
  obtain ⟨tr, hocc, htv⟩ :=
    infra_83_bm_img_sample_general D I hI N κ B E jdx hjdx y s hs0 hs hy ys hys i
  have hpair := E.occ_inj ((hmatch tr hocc).trans htv)
  have hys' : ys' = E.Sm.M.incl.onVertex y.1 ((E.AR.retr (jdx i)).onVertex y.1 ys) :=
    eq_of_heq (Sigma.mk.inj hpair).2
  have htoL : E.Sm.M.incl.onVertex y.1 (toA.onVertex y.1 xH) =
      E.Sm.M.incl.onVertex y.1 ((E.AR.retr (jdx i)).onVertex y.1 ys) :=
    (E.Sm.toL.onVertex y.1).injective (by
      rw [← hcomm y.1 xH, hG, hys'])
  exact ⟨xH, (E.Sm.M.incl.onVertex y.1).injective htoL⟩

end
end AEC
