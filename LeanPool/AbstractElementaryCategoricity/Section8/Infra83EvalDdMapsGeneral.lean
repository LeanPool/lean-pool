/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartsObj

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the order maps of the evaluation carry the distinguished data.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3301 "C is a working scheme whose arrows are precisely the
  componentwise strong embeddings preserving its specified maps and distinguished data"; Definition
  5.2(2) "Substitution of positions along an order embedding induces an arrow ... Fixed
  distinguished data are included in this request". The order maps `F^b(f)` of the evaluation on
  `X` and on `Y` are the presentation arrows of the order embeddings of the chart orders
  (`N.arrow`), which are permitted, so they carry the distinguished data.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_eval_dd_general` (the
order-map clauses).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): takes the standing assumption 3301 "C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data" (`Section8Arrows W DD`, already a hypothesis of
`infra_83_eval_template_general`); without it `DD` is unrelated to the arrows and the clauses are
false in general. -/
theorem infra_83_eval_dd_maps_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (harr : Section8Arrows W DD) :
(∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
    [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Xo Hc A N I hI) ≃ DD.idx (Xo Hc A N J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eXo Hc A N J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inl _)
            ((eXo Hc A N I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
        [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Yo Hc A N I hI) ≃ DD.idx (Yo Hc A N J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eYo Hc A N J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inr _)
            ((eYo Hc A N I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)) := by
  classical
  have key : ∀ (t : Fin 3) (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
      ∃ arr : SystemArrow K S (W.asSystem (A.hT.1 hI)
          (@General.NaturalPresentation.pres _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc t I) _ _
            ⟨((size Hc A I hI).1 t).2⟩ ((size Hc A I hI).1 t).1))
          (W.asSystem (A.hT.1 hJ) (@General.NaturalPresentation.pres _ _ _ _ _ N _ (A.hT.1 hJ)
            (Ch Hc t J) _ _ ⟨((size Hc A J hJ).1 t).2⟩ ((size Hc A J hJ).1 t).1)),
        W.permitted (X := _) (Y := _) arr ∧ ∀ v x,
          arr.onVertex v (@General.NaturalPresentation.e _ _ _ _ _ N _
          (A.hT.1 hI) (Ch Hc t I) _ _ ⟨((size Hc A I hI).1 t).2⟩ ((size Hc A I hI).1 t).1 v x) =
          @General.NaturalPresentation.e _ _ _ _ _ N _ (A.hT.1 hJ) (Ch Hc t J) _ _
            ⟨((size Hc A J hJ).1 t).2⟩ ((size Hc A J hJ).1 t).1 v
            ((W.template.onOrder (chMap Hc t f)).onVertex v x) := by
    intro t I J _ _ _ _ _ _ f hI hJ
    have : Fact (IsPadded (Ch Hc t I)) := ⟨((size Hc A I hI).1 t).2⟩
    have : Fact (IsPadded (Ch Hc t J)) := ⟨((size Hc A J hJ).1 t).2⟩
    exact N.arrow (A.hT.1 hI) (A.hT.1 hJ) (Ch Hc t I) (Ch Hc t J) (chMap Hc t f)
      ((size Hc A I hI).1 t).1 ((size Hc A J hJ).1 t).1
  refine ⟨fun I J _ _ _ _ _ _ f hI hJ => ?_, fun I J _ _ _ _ _ _ f hI hJ => ?_⟩
  · obtain ⟨arr, hp, he⟩ := key 0 I J f hI hJ
    obtain ⟨-, σ, hσ⟩ := (harr _ _ arr).1 hp
    refine ⟨σ, fun i => ⟨(hσ i).1, Eq.trans ?_ (hσ i).2⟩⟩
    change (⟨_, eXo Hc A N J hJ _ _⟩ : Occurrence K S _) = ⟨_, arr.onVertex _ _⟩
    have h := he _ ((eXo Hc A N I hI _).symm (DD.dat _ i).2)
    exact congrArg _ (h.symm.trans (congrArg (arr.onVertex _)
      ((eXo Hc A N I hI _).apply_symm_apply _)))
  · obtain ⟨arr, hp, he⟩ := key 1 I J f hI hJ
    obtain ⟨-, σ, hσ⟩ := (harr _ _ arr).1 hp
    refine ⟨σ, fun i => ⟨(hσ i).1, Eq.trans ?_ (hσ i).2⟩⟩
    change (⟨_, eYo Hc A N J hJ _ _⟩ : Occurrence K S _) = ⟨_, arr.onVertex _ _⟩
    have h := he _ ((eYo Hc A N I hI _).symm (DD.dat _ i).2)
    exact congrArg _ (h.symm.trans (congrArg (arr.onVertex _)
      ((eYo Hc A N I hI _).apply_symm_apply _)))

end Charts83G
end AEC
