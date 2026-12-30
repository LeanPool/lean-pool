/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.OrderPlacementRel
public import LeanPool.AbstractElementaryCategoricity.Section12.PlacedMatch
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:473-476
- step: (i5) two outputs with the placed comparison through a test size have the same natural
  diagram jointly with every boundary query of that size (they both have the joint K-diagram of the
  source tuple with the query).
- excerpt: aec.tex 4782 "Choose the test size at least the bound from Lemma 12.5, including the old
  tuple as fixed data. Any two such outputs agree on that bound, so the lemma identifies their full
  placed comparisons."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_ident` (levels closed
  under the Lemma 12.5 bound `infra_12_2_id_levels`, the tiled order as Lemma 12.5's rationally
  tiled order `infra_12_2_id_bridge`, boundary occurrences as designated-part terms
  `infra_12_2_id_query_out`, designated-part terms as boundary occurrences
  `infra_12_2_id_query_in`, agreement of two outputs on a bounded query `infra_12_2_id_agree`,
  transfer of the prescribed value `infra_12_2_id_back`, and the assembly, which amalgamates the
  two enlargements over J and applies Lemma 12.5); no hypothesis beyond `infra_12_2_fw_ident`'s
  own, except the outputs of the earlier steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_id_agree {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
    (pY : TiledPresentation Tm d PY) (μ : Cardinal.{u}) {ζ : Type u}
    (x : ζ → (X.vertex Finset.univ).carrier) {J₁ J₂ : Type u} [LinearOrder J₁] [Nonempty J₁]
    [LinearOrder J₂] [Nonempty J₂] (incl₁ : d.Vertex Finset.univ ↪o J₁)
    (incl₂ : d.Vertex Finset.univ ↪o J₂) (z₁ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₁)
    (z₂ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₂) (κ : Cardinal.{u})
    (h₁ : PlacedMatch SD h μ Tm.E incl₁ (pY.iso Finset.univ) x z₁ κ)
    (h₂ : PlacedMatch SD h μ Tm.E incl₂ (pY.iso Finset.univ) x z₂ κ)
    {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier)
    (rq : γ → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrq : ∀ i, Tm.E.realize (rq i) = pY.iso Finset.univ
      (Y.le (Finset.subset_univ _) (h.onFace (occ i).1.val (occ i).1.property (occ i).2)))
    (hγ : #γ ≤ κ) (hlt : #(ζ ⊕ γ) < μ)
    (hX : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (X.vertex Finset.univ))
    (hJ : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ))) :
    Tm.E.NatDiagAll SD (Sum.elim z₁ (fun i => SupportTerm.along incl₁ (rq i)))
      (Sum.elim z₂ (fun i => SupportTerm.along incl₂ (rq i))) := by
  have hσinf : aleph0 ≤ #(ζ ⊕ γ) ⊔ aleph0 := le_sup_right
  have hσ : #(ζ ⊕ γ) ≤ #(ζ ⊕ γ) ⊔ aleph0 := le_sup_left
  have hJ₁ : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (Tm.E.obj J₁) :=
    hJ.trans (Cardinal.mk_le_of_injective (Tm.E.map incl₁).injective)
  have hJ₂ : SD.t (#(ζ ⊕ γ) ⊔ aleph0) ≤ Model.card (Tm.E.obj J₂) :=
    hJ.trans (Cardinal.mk_le_of_injective (Tm.E.map incl₂).injective)
  have hM₁ := orderPresentation_obj_mem Tm.E J₁
  have hM₂ := orderPresentation_obj_mem Tm.E J₂
  have S1 := h₁ occ rq hrq hγ hlt _ hσ hσinf hX hJ₁
  have S2 := h₂ occ rq hrq hγ hlt _ hσ hσinf hX hJ₂
  have S12 := SD.trans hσ hM₁ (X.inK _) hM₂ hJ₁ hX hJ₂ _ _ _
    (SD.symm hσ (X.inK _) hM₁ hX hJ₁ _ _ S1) S2
  exact OrderPresentation.NatDiagAll.of_one hσinf
    (sameNaturalDiagram_of_same_realize (E := Tm.E) (D := SD) hσinf incl₁ incl₂ _ _ hJ₁ hJ₂ hM₁ hM₂
      S12)

end
end AEC
