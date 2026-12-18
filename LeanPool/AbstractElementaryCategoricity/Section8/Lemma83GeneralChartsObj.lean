/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYTransportGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ChartsSizeGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ColMapFunctor
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83VertexLsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
# Lemma 8.3, any scheme: the objects of the evaluation (definitions)

aec.tex 3362-3364: "Write the resulting chart orders as J_H, W_H, Z_H, and the underlying objects as
X_H, Y_H, L_H. The evaluation and representation functions give both directions of generation:
X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)." The objects are the natural presentation `N` of
the old template at the chart orders (`X := N.pres J_H`, `Y := N.pres Z_H`, `L := N.pres (J_H +
W_H)`),
the inclusions are the transports of `infra_83_XY_transport_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): definitional part of
`infra_83_eval_template_general`.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))

theorem hfun : (∀ (I : Type u) [LinearOrder I],
        chMap Hc 0 (OrderIso.refl I).toOrderEmbedding = (OrderIso.refl _).toOrderEmbedding ∧
        chMap Hc 1 (OrderIso.refl I).toOrderEmbedding = (OrderIso.refl _).toOrderEmbedding) ∧
      (∀ (I I' I'' : Type u) [LinearOrder I] [LinearOrder I'] [LinearOrder I'']
        (f : I ↪o I') (g : I' ↪o I''),
        chMap Hc 0 (f.trans g) = (chMap Hc 0 f).trans (chMap Hc 0 g) ∧
        chMap Hc 1 (f.trans g) = (chMap Hc 1 f).trans (chMap Hc 1 g)) :=
  ⟨fun I _ => ⟨(infra_83_colMap_functor _ (hG_id Hc 0) (hG_comp Hc 0)).1 I,
      (infra_83_colMap_functor _ (hG_id Hc 1) (hG_comp Hc 1)).1 I⟩,
    fun _I _I' _I'' _ _ _ f g =>
      ⟨(infra_83_colMap_functor _ (hG_id Hc 0) (hG_comp Hc 0)).2 _ _ _ f g,
      (infra_83_colMap_functor _ (hG_id Hc 1) (hG_comp Hc 1)).2 _ _ _ f g⟩⟩

/-- The chosen transports. -/
noncomputable def XY : XYTrans83G Hc := Classical.choose (infra_83_XY_transport_general Hc)

/-- The chosen transports are the term-defined ones (REPAIR OF STUB DECOMPOSITION, Dec 9). -/
theorem XY_spec : IsXYι Hc (XY Hc).ι ∧ IsXYlam Hc (XY Hc).lam :=
  Classical.choose_spec (infra_83_XY_transport_general Hc)

/-- **The new template `F^b`.** -/
noncomputable def FbT : TermTemplate K S.doubled := Fb Hc (XY Hc) (hfun Hc)

theorem size (I : Type u) [LinearOrder I] [WellFoundedLT I] (hI : #I ∈ A.T) :
    (∀ t, #(Ch Hc t I) = #I ∧ IsPadded (Ch Hc t I)) ∧
    #(Ch Hc 0 I ⊕ₗ Ch Hc 2 I) = #I ∧ IsPadded (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) :=
  infra_83_charts_size_general Hc I (A.hTL _ hI).1.le (A.hTL _ hI).2.1.le

/-- `X_I = F(J_I)`. -/
noncomputable def Xo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) :
    W.Object #I (A.hT.1 hI) :=
  @General.NaturalPresentation.pres _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 0 I) _ _
    ⟨((size Hc A I hI).1 0).2⟩ ((size Hc A I hI).1 0).1

/-- `Y_I ≃ F(Z_I)`. -/
noncomputable def Yo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) :
    W.Object #I (A.hT.1 hI) :=
  @General.NaturalPresentation.pres _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 1 I) _ _
    ⟨((size Hc A I hI).1 1).2⟩ ((size Hc A I hI).1 1).1

/-- `L_I = F(J_I + W_I)`. -/
noncomputable def Lo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) :
    W.Object #I (A.hT.1 hI) :=
  @General.NaturalPresentation.pres _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) _ _
    ⟨(size Hc A I hI).2.2⟩ (size Hc A I hI).2.1

/-- The vertexwise comparison isomorphism for the base chart. -/
noncomputable def eXo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (v : S.Vertex) : ((W.template.present (Ch Hc 0 I)).obj v).carrier ≃[K.τ]
      ((W.asSystem (A.hT.1 hI) (Xo Hc A N I hI)).obj v).carrier :=
  @General.NaturalPresentation.e _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 0 I) _ _
    ⟨((size Hc A I hI).1 0).2⟩ ((size Hc A I hI).1 0).1 v

/-- The vertexwise comparison isomorphism for the upper chart. -/
noncomputable def eYo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (v : S.Vertex) : ((W.template.present (Ch Hc 1 I)).obj v).carrier ≃[K.τ]
      ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier :=
  @General.NaturalPresentation.e _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 1 I) _ _
    ⟨((size Hc A I hI).1 1).2⟩ ((size Hc A I hI).1 1).1 v

/-- The vertexwise comparison isomorphism for the enlarged chart. -/
noncomputable def eLo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (v : S.Vertex) : ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).obj v).carrier ≃[K.τ]
      ((W.asSystem (A.hT.1 hI) (Lo Hc A N I hI)).obj v).carrier :=
  @General.NaturalPresentation.e _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) _ _
    ⟨(size Hc A I hI).2.2⟩ (size Hc A I hI).2.1 v

theorem eXo_edge (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    {i j : S.Vertex} (h : S.specified i j) x :
    (W.asSystem (A.hT.1 hI) (Xo Hc A N I hI)).edge h (eXo Hc A N I hI i x) =
      eXo Hc A N I hI j ((W.template.present (Ch Hc 0 I)).edge h x) :=
  @General.NaturalPresentation.e_edge _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 0 I) _ _
    ⟨((size Hc A I hI).1 0).2⟩ ((size Hc A I hI).1 0).1 _ _ h x

theorem eYo_edge (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    {i j : S.Vertex} (h : S.specified i j) x :
    (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).edge h (eYo Hc A N I hI i x) =
      eYo Hc A N I hI j ((W.template.present (Ch Hc 1 I)).edge h x) :=
  @General.NaturalPresentation.e_edge _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 1 I) _ _
    ⟨((size Hc A I hI).1 1).2⟩ ((size Hc A I hI).1 1).1 _ _ h x

theorem eLo_edge (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    {i j : S.Vertex} (h : S.specified i j) x :
    (W.asSystem (A.hT.1 hI) (Lo Hc A N I hI)).edge h (eLo Hc A N I hI i x) =
      eLo Hc A N I hI j ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h x) :=
  @General.NaturalPresentation.e_edge _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) _ _
    ⟨(size Hc A I hI).2.2⟩ (size Hc A I hI).2.1 _ _ h x

/-- The inclusion `X_I → Y_I` (the transport `ι` read through the presentations). -/
noncomputable def inclo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ A.T) :
    SystemArrow K S (W.asSystem (A.hT.1 hI) (Xo Hc A N I hI)) (W.asSystem (A.hT.1 hI)
      (Yo Hc A N I hI)) where
  onVertex v := (eYo Hc A N I hI v).toEmbedding.comp (((XY Hc).ι I v).comp
    (eXo Hc A N I hI v).symm.toEmbedding)
  onVertex_strong v := K.strong_trans _ _
    (K.strong_trans _ _ (strong_equiv83 ((W.asSystem _ _).inK v) _) ((XY Hc).ι_strong I v))
    (strong_equiv83 ((W.template.present _).inK v) _)
  comm {i j} h := by
    ext x
    obtain ⟨x0, rfl⟩ := (eXo Hc A N I hI i).surjective x
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
      Language.Equiv.symm_apply_apply, eXo_edge, eYo_edge]
    exact congrArg (eYo Hc A N I hI j) (congrArg (fun g => g x0) ((XY Hc).ι_edge I h))

/-- The map `Y_I → L_I` (the transport `λ` read through the presentations). -/
noncomputable def toLo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ A.T) :
    SystemArrow K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)) (W.asSystem (A.hT.1 hI)
      (Lo Hc A N I hI)) where
  onVertex v := (eLo Hc A N I hI v).toEmbedding.comp (((XY Hc).lam I v).comp
    (eYo Hc A N I hI v).symm.toEmbedding)
  onVertex_strong v := K.strong_trans _ _
    (K.strong_trans _ _ (strong_equiv83 ((W.asSystem _ _).inK v) _) ((XY Hc).lam_strong I v))
    (strong_equiv83 ((W.template.present _).inK v) _)
  comm {i j} h := by
    ext x
    obtain ⟨x0, rfl⟩ := (eYo Hc A N I hI i).surjective x
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
      Language.Equiv.symm_apply_apply, eYo_edge, eLo_edge]
    exact congrArg (eLo Hc A N I hI j) (congrArg (fun g => g x0) ((XY Hc).lam_edge I h))

end Charts83G
end AEC
