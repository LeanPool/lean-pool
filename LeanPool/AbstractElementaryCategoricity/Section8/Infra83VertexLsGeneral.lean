/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A `τ`-isomorphism is a strong embedding (reflexivity transported along it). -/
theorem strong_equiv83 {K : AbstractElementaryClass.{u}} {A B : Model K.τ} (hA : K.Mem A)
    (e : A.carrier ≃[K.τ] B.carrier) : K.Strong e.toEmbedding := by
  have h := K.transport_strong (Language.Embedding.refl K.τ A.carrier) e (K.strong_refl A hA)
  have he : e.toEmbedding.comp (Language.Embedding.refl K.τ A.carrier) = e.toEmbedding := by
    ext x; rfl
  rwa [he] at h

/-- One side of a doubled system, with the specified maps of that side. -/
def restrictSide83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (A : SystemObject K S.doubled) : SystemObject K S where
  obj v := A.obj (side v)
  inK v := A.inK (side v)
  edge h := A.edge (hs h)
  edge_strong h := A.edge_strong (hs h)

/-- A doubled-shape arrow, read on one side. -/
def restrictSideArrow83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    {A B : SystemObject K S.doubled} (g : SystemArrow K S.doubled A B) :
    SystemArrow K S (restrictSide83 side hs A) (restrictSide83 side hs B) where
  onVertex v := g.onVertex (side v)
  onVertex_strong v := g.onVertex_strong (side v)
  comm h := g.comm (hs h)

/-- Read a system arrow through vertexwise `τ`-isomorphisms that carry the specified maps. -/
def conjugate83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y A B : SystemObject K S} (g : SystemArrow K S A B)
    (eA : ∀ v, (A.obj v).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj v).carrier ≃[K.τ] (Y.obj v).carrier)
    (hA : ∀ i j (h : S.specified i j) x, X.edge h (eA i x) = eA j (A.edge h x))
    (hB : ∀ i j (h : S.specified i j) x, Y.edge h (eB i x) = eB j (B.edge h x)) :
    SystemArrow K S X Y where
  onVertex v := ((eB v).toEmbedding.comp (g.onVertex v)).comp (eA v).symm.toEmbedding
  onVertex_strong v :=
    K.strong_trans _ _ (strong_equiv83 (X.inK v) (eA v).symm)
      (K.transport_strong _ (eB v) (g.onVertex_strong v))
  comm {i j} h := by
    ext y
    obtain ⟨x, rfl⟩ := (eA i).surjective y
    have hg := DFunLike.congr_fun (g.comm h) x
    simp only [Language.Embedding.comp_apply] at hg ⊢
    rw [hA i j h x]
    simp only [Language.Equiv.coe_toEmbedding, Language.Equiv.symm_apply_apply]
    rw [hg, hB i j h]

theorem conjugate83_apply {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y A B : SystemObject K S} (g : SystemArrow K S A B)
    (eA : ∀ v, (A.obj v).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj v).carrier ≃[K.τ] (Y.obj v).carrier) hA hB v x :
    (conjugate83 g eA eB hA hB).onVertex v (eA v x) = eB v (g.onVertex v x) := by
  unfold conjugate83
  rw [Language.Embedding.comp_apply, Language.Embedding.comp_apply]
  rw [Language.Equiv.coe_toEmbedding (eA v).symm]
  rw [Language.Equiv.symm_apply_apply (eA v)]
  rw [Language.Equiv.coe_toEmbedding (eB v)]

/-- **Transport of a doubled-shape arrow along vertexwise presentations** (shared by both
components of the transported `F^b(f)`): read one side `side` of `g : A → B` through the
isomorphisms `eA`, `eB` that carry the specified maps. -/
def transport83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} {A B : SystemObject K S.doubled}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (g : SystemArrow K S.doubled A B)
    (eA : ∀ v, (A.obj (side v)).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj (side v)).carrier ≃[K.τ] (Y.obj v).carrier)
    (hA : ∀ i j (h : S.specified i j) x, X.edge h (eA i x) = eA j (A.edge (hs h) x))
    (hB : ∀ i j (h : S.specified i j) x, Y.edge h (eB i x) = eB j (B.edge (hs h) x)) :
    SystemArrow K S X Y :=
  conjugate83 (restrictSideArrow83 side hs g) eA eB hA hB

theorem transport83_apply {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} {A B : SystemObject K S.doubled}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (g : SystemArrow K S.doubled A B)
    (eA : ∀ v, (A.obj (side v)).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj (side v)).carrier ≃[K.τ] (Y.obj v).carrier) hA hB v x :
    (transport83 side hs g eA eB hA hB).onVertex v (eA v x) = eB v (g.onVertex (side v) x) :=
  conjugate83_apply (restrictSideArrow83 side hs g) eA eB hA hB v x

/-- English (Lemma 8.3 proof, 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H,
including mixed sizes." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stage stub
of the general `Template83G`. Proof: the inclusions and the transported `F^b(f)` (`transport83`)
are componentwise strong system arrows carrying the distinguished data (`ddIncl`, `ddL`, `ddOrdX`,
`ddOrdY`), hence arrows of `C` (`Section8Arrows`). -/
theorem infra_83_vertex_ls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc) :
    D.VertexLS := by
  classical
  -- arrows of C: componentwise strong (system arrows) and carrying the distinguished data
  refine ⟨fun I _ _ _ hI => ⟨(harr _ _ _).2 ⟨(D.incl I hI).onVertex_strong, D.ddIncl I hI⟩,
    (harr _ _ _).2 ⟨(D.toLH I hI).onVertex_strong, D.ddL I hI⟩⟩, ?_⟩
  intro I J _ _ _ _ _ _ f hI hJ
  constructor
  · -- the `X` component of `F^b(f)` through the presentations
    let gX := transport83 Sum.inl (fun h => h) (D.F.onOrder f) (D.eX I hI) (D.eX J hJ)
      (fun i j h x => (D.hpres I hI).2.1 i j h x) (fun i j h x => (D.hpres J hJ).2.1 i j h x)
    obtain ⟨σ, hσ⟩ := D.ddOrdX I J f hI hJ
    refine ⟨gX, (harr _ _ _).2 ⟨gX.onVertex_strong, σ, fun i => ⟨(hσ i).1, ?_⟩⟩,
      fun v x => transport83_apply _ _ _ _ _ _ _ v x⟩
    exact (hσ i).2
  · let gY := transport83 Sum.inr (fun h => h) (D.F.onOrder f) (D.eY I hI) (D.eY J hJ)
      (fun i j h x => (D.hpres I hI).2.2 i j h x) (fun i j h x => (D.hpres J hJ).2.2 i j h x)
    obtain ⟨σ, hσ⟩ := D.ddOrdY I J f hI hJ
    refine ⟨gY, (harr _ _ _).2 ⟨gY.onVertex_strong, σ, fun i => ⟨(hσ i).1, ?_⟩⟩,
      fun v x => transport83_apply _ _ _ _ _ _ _ v x⟩
    exact (hσ i).2

end
end AEC
