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
- step: the J_H + W_H representation of an entry of Y_H.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374): "the positions representing u in J_H + W_H."
`repLH` is that representation: a support term on `J_H + W_H` whose tag and coordinates are the
representation data of the entry, and whose realization is the preimage of `toLH y` under `genL`.
Piece of `infra_83_bm_elem_rep_general`. -/
theorem infra_83_bm_elem_rep_host_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) :
    ∃ u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α),
      @Language.Structure.RelMap SL.L _ (D.lstr I hI) 1 (SL.repTag 2 y.1 u.label)
          ![D.occH I hI ⟨y.1, y.2⟩] ∧
        (∀ k : Fin (SL.fs.arity y.1 u.label),
          @Language.Structure.funMap SL.L _ (D.lstr I hI) 1 (SL.coord 2 k)
              ![D.occH I hI ⟨y.1, y.2⟩] =
            Sum.elim (D.cJH I hI) (D.cWH I hI) (ofLex (u.pos k))) ∧
        SL.fs.realize y.1 u = (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2) := by
  exact D.repLH I hI y.1 y.2

end
end AEC
