/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemTermTransferGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the representation label of the entry is the label of the sample occurrence.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378): "the positions representing u in J_H + W_H";
"The specified positions match those representing an actual tuple u_* ∈ Y." The representation tag
of the entry (`repLH`, read on `occH y`) transfers along the term `t` to the sample, and the sample
representation has a unique label (`ExpWit83.repL`).
Piece of `infra_83_bm_elem_rep_image_general`. -/
theorem infra_83_bm_elem_rep_label_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N)
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (htag : @Language.Structure.RelMap SL.L _ (D.lstr I hI) 1 (SL.repTag 2 y.1 u.label)
        ![D.occH I hI ⟨y.1, y.2⟩])
    (t' : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) (E.Sm.J.α ⊕ₗ E.Sm.Wo.α))
    (huniq : ∀ l, Language.Structure.RelMap (SL.repTag 2 y.1 l) ![E.occ ⟨y.1, ys⟩] → l = t'.label) :
    u.label = t'.label := by
  have htr := infra_83_bm_elem_term_transfer_general D I hI N κ B s hs0 hs
    ((SL.repTag 2 y.1 u.label).formula₁ t)
  simp only [Language.Formula.realize_rel₁] at htr
  have hSamp := htr.mp (by simpa [EvalCol83G.tH, ht] using htag)
  have htv : B.tv s t = Language.Term.realize (fun p => B.base (B.φ p.1.val) p.2) t := rfl
  rw [← htv, ← hys t ht] at hSamp
  exact huniq u.label hSamp

end
end AEC
