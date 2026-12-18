/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalDdInclGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalDdMapsGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the distinguished data are carried by the evaluated maps.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3301 "C is a working scheme whose arrows are precisely the
  componentwise strong embeddings preserving its specified maps and distinguished data"; Definition
  5.2(2) "Fixed distinguished data are included in this request". The inclusion, `Y_H → L_H` and
  the transported `F^b(f)` carry the distinguished data (they are term-defined, and the data are
  named in the template language).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): takes the standing assumption 3301 "C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data" (`Section8Arrows W DD`, already a hypothesis of
`infra_83_eval_template_general`); without it `DD` is unrelated to the arrows and the clauses are
false in general.
Proved from `infra_83_eval_dd_incl_general` and `infra_83_eval_dd_maps_general`. -/
theorem infra_83_eval_dd_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    (harr : Section8Arrows W DD) (hSL : DDFixedAt DD SL.pres SL.ft) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
      DD.Preserves (inclo Hc A SL.pres I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        DD.Preserves (toLo Hc A SL.pres I hI)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
        [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Xo Hc A SL.pres I hI) ≃ DD.idx (Xo Hc A SL.pres J hJ), ∀ i,
          DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eXo Hc A SL.pres J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inl _)
            ((eXo Hc A SL.pres I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) =
              DD.dat _ (σ i)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
        [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Yo Hc A SL.pres I hI) ≃ DD.idx (Yo Hc A SL.pres J hJ), ∀ i,
          DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eYo Hc A SL.pres J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inr _)
            ((eYo Hc A SL.pres I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) =
              DD.dat _ (σ i)) := by
  obtain ⟨h1, h2⟩ := infra_83_eval_dd_incl_general Hc A harr hSL
  obtain ⟨h3, h4⟩ := infra_83_eval_dd_maps_general (DD := DD) Hc A SL.pres harr
  exact ⟨h1, h2, h3, h4⟩

end Charts83G
end AEC
