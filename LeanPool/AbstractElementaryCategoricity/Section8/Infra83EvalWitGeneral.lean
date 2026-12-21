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
- step: the vertex LS witness covers of the evaluated maps.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3368 "The vertex LS witnesses prove X_H → Y_H → L_H componentwise
  strong over X_H → L_H. They also prove this for maps induced by order embeddings of H, including
  mixed sizes. Each witness model is an isomorphic copy of its sample model, and the full component
  map is a directed union of these strong maps"; 3352-3354.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
Proof: the finite levels `F(G_k)` over the finite supports of `I` cover each value
(`OCol83.template_level_cover`, shared with `OCol83.template_glue_strong`), and on each level the
map is a composite of strong maps (the transports are strong, `F` of an order map is strong). -/
theorem infra_83_eval_wit_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {_DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
     :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v,
      StrongCover83 ((inclo Hc A N I hI).onVertex v)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v,
        StrongCover83 ((toLo Hc A N I hI).onVertex v)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J]
        [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T), ∀ v,
        StrongCover83 (((eYo Hc A N J hJ v).toEmbedding.comp (((FbT Hc).onOrder f).onVertex
          (Sum.inr v))).comp
          (eYo Hc A N I hI v).symm.toEmbedding)) := by
  classical
  refine ⟨fun I _ _ _ hI v => ?_, fun I _ _ _ hI v => ?_, fun I J _ _ _ _ _ _ f hI hJ v => ?_⟩
  · unfold StrongCover83
    refine OCol83.template_level_cover W.template SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v
      (eXo Hc A N I hI v) _ (fun s => ?_)
    have e : ((inclo Hc A N I hI).onVertex v).comp ((eXo Hc A N I hI v).toEmbedding.comp
        ((W.template.onOrder (chι Hc 0 I s)).onVertex v)) =
        (eYo Hc A N I hI v).toEmbedding.comp (((XY Hc).ι I v).comp
          ((W.template.onOrder (chι Hc 0 I s)).onVertex v)) := by
      ext y
      simp [inclo]
    rw [e]
    exact K.strong_trans _ _
      (K.strong_trans _ _ ((W.template.onOrder _).onVertex_strong v) ((XY Hc).ι_strong I v))
      (strong_equiv83 ((W.template.present _).inK v) _)
  · unfold StrongCover83
    refine OCol83.template_level_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
      (eYo Hc A N I hI v) _ (fun s => ?_)
    have e : ((toLo Hc A N I hI).onVertex v).comp ((eYo Hc A N I hI v).toEmbedding.comp
        ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) =
        (eLo Hc A N I hI v).toEmbedding.comp (((XY Hc).lam I v).comp
          ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) := by
      ext y
      simp [toLo]
    rw [e]
    exact K.strong_trans _ _
      (K.strong_trans _ _ ((W.template.onOrder _).onVertex_strong v) ((XY Hc).lam_strong I v))
      (strong_equiv83 ((W.template.present _).inK v) _)
  · unfold StrongCover83
    refine OCol83.template_level_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
      (eYo Hc A N I hI v) _ (fun s => ?_)
    have e : ((((eYo Hc A N J hJ v).toEmbedding.comp (((FbT Hc).onOrder f).onVertex (Sum.inr
      v))).comp
        (eYo Hc A N I hI v).symm.toEmbedding)).comp ((eYo Hc A N I hI v).toEmbedding.comp
        ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) =
        (eYo Hc A N J hJ v).toEmbedding.comp (((W.template.onOrder (chMap Hc 1 f)).onVertex v).comp
          ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) := by
      ext y
      change eYo Hc A N J hJ v (((FbT Hc).onOrder f).onVertex (Sum.inr v) ((eYo Hc A N I hI v).symm
        (eYo Hc A N I hI v ((W.template.onOrder (chι Hc 1 I s)).onVertex v y)))) = _
      rw [Language.Equiv.symm_apply_apply]
      rfl
    rw [e]
    exact K.strong_trans _ _
      (K.strong_trans _ _ ((W.template.onOrder _).onVertex_strong v)
        ((W.template.onOrder _).onVertex_strong v))
      (strong_equiv83 ((W.template.present _).inK v) _)

end Charts83G
end AEC
