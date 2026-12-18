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
- step: support on X_H passes along the inclusion to Y_H.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376, 3383): "The positions representing r_i(u) in J_H ...
require only the additional index i"; "their representing positions were included in the partial
matching." `retSupp` places `r_i(y)` in the `X_H` presentation (`Sum.inl`). The inclusion
`X_H → Y_H` is the presentation's specified inclusion, so the same finite suborder supports
`(incl).onVertex` on the `Y_H` side (`Sum.inr`).
Piece of `infra_83_bm_img_general`. -/
theorem infra_83_insupp_incl_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (v : S.Vertex) (s : Finset I)
    (x : ((W.asSystem (D.hT.1 hI) (D.X I hI)).obj v).carrier)
    (hx : InSupp83 D.F I s (Sum.inl v) ((D.eX I hI v).symm x)) :
    InSupp83 D.F I s (Sum.inr v)
      ((D.eY I hI v).symm ((D.incl I hI).onVertex v x)) := by
  obtain ⟨hne, z, hz⟩ := hx
  let hspec : S.doubled.specified (Sum.inl v) (Sum.inr v) := by rfl
  refine ⟨hne, ((D.F.present {a // a ∈ s}).edge hspec) z, ?_⟩
  have hnat := DFunLike.congr_fun ((D.F.onOrder (OrderEmbedding.subtype (· ∈ s))).comm hspec) z
  simp only [Language.Embedding.comp_apply] at hnat
  rw [hz] at hnat
  have hpres := (D.hpres I hI).1 v ((D.eX I hI v).symm x)
  rw [Language.Equiv.apply_symm_apply] at hpres
  rw [← hnat] at hpres
  exact (D.eY I hI v).eq_symm_apply.2 hpres.symm

end
end AEC
