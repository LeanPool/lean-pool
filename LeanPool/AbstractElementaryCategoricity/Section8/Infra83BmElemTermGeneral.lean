/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemTermExistsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemTermTransferGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: a supported entry is a term, and that term is an occurrence of the sample.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378): "The specified positions match those representing an
actual tuple u_* ∈ Y." An entry of `Y_H` supported in `s` with `2|s| ≤ N` is a term over the
bundle of `s` (`occTerm`, read by `tH`), of vertex sort `vtxH`. The same term, read in the sample
(`B.tv`), is an occurrence of `Y` (`ExpWit83.vtx`).
Piece of `infra_83_bm_elem_general`. Proved from `infra_83_bm_elem_term_exists_general` and
`infra_83_bm_elem_term_transfer_general`: the vertex sort and equality of terms are the one
transfer of formulas over the bundle of `s`. -/
theorem infra_83_bm_elem_term_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2)) :
    ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier,
      (∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), D.occH I hI y = D.tH I hI s t) ∧
        ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t := by
  obtain ⟨t, ht⟩ := infra_83_bm_elem_term_exists_general D I hI N y s hs hy
  have htr := infra_83_bm_elem_term_transfer_general D I hI N κ B s hs0 hs
  have hvtx : Language.Structure.RelMap (SL.vtx y.1) ![B.tv s t] := by
    have hψ := htr ((SL.vtx y.1).formula₁ t)
    simp only [Language.Formula.realize_rel₁] at hψ
    exact hψ.mp (by simpa [EvalCol83G.tH, ht] using D.vtxH I hI y.1 y.2)
  obtain ⟨ys, hys⟩ := (E.vtx y.1 (B.tv s t)).mp hvtx
  refine ⟨ys, ⟨t, ht⟩, fun t' ht' => ?_⟩
  have hEq := htr (t.equal t')
  simp only [Language.Formula.realize_equal] at hEq
  exact hys.symm.trans (hEq.mp (by simpa [EvalCol83G.tH] using ht.symm.trans ht'))

end
end AEC
