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
- step: a supported entry is a term over the bundle of its support.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378): "The specified positions match those representing an
actual tuple u_* ∈ Y." An entry of `Y_H` supported in `s` (`InSupp83`, and `2|s| ≤ N`) is a term
over the bundle of `s` (`occTerm`), read in the evaluation by `tH`.
Piece of `infra_83_bm_elem_term_general`. -/
theorem infra_83_bm_elem_term_exists_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I)
    (_hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2)) :
    ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), D.occH I hI y = D.tH I hI s t := by
  obtain ⟨t, ht⟩ := D.occTerm I hI y s hy
  exact ⟨t, by simpa [EvalCol83G.tH] using ht⟩

end
end AEC
