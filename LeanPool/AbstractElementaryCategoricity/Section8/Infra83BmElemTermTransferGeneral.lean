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
- step: a formula over the bundle of s transfers from the evaluation to the sample.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3377-3378): "Take an actual sample homogeneous at these
arities, with a horizontal index set containing an order copy of H. The specified positions match
those representing an actual tuple u_* ∈ Y." Any formula over the bundle of `s` (`2|s| ≤ N`) holds
in the evaluation iff it holds in the sample at the `φ`-images (`BMSample83.transfer`). The vertex
sort of a term (`vtxH`, `ExpWit83.vtx`) and equality of two such terms are this fact.
Piece of `infra_83_bm_elem_term_general`. -/
theorem infra_83_bm_elem_term_transfer_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (s : Finset I) (hs0 : s.Nonempty) (hs : 2 * s.card ≤ N)
    (ψ : SL.L.Formula ({a // a ∈ s} × Fin SL.r)) :
    @Language.Formula.Realize SL.L _ (D.lstr I hI) _ ψ (fun p => D.seq I hI p.1.val p.2) ↔
      ψ.Realize (fun p => B.base (B.φ p.1.val) p.2) := by
  have hc : s.card ≤ N := by omega
  exact B.transfer s hs0 hc ψ

end
end AEC
