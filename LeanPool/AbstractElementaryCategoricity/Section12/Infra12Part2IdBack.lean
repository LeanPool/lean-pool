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
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:476-479
- step: (i6) transfer of the prescribed value: if a second output has the placed comparison at a
  boundary query and the same natural diagram as the first jointly with it, the first output has
  the prescribed joint K-diagram there.
- excerpt: aec.tex 4782 "Fix one output. For any bounded query choose another output at a test size
  including that query; their equality proves that the fixed output also has the prescribed value
  there."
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

theorem infra_12_2_id_back {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
    (pY : TiledPresentation Tm d PY) (μ : Cardinal.{u}) {ζ : Type u}
    (x : ζ → (X.vertex Finset.univ).carrier) {J₁ J₂ : Type u} [LinearOrder J₁] [Nonempty J₁]
    [LinearOrder J₂] [Nonempty J₂] (incl₁ : d.Vertex Finset.univ ↪o J₁)
    (incl₂ : d.Vertex Finset.univ ↪o J₂) (z₁ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₁)
    (z₂ : ζ → SupportTerm Tm.E.lab Tm.E.arity J₂) (κ : Cardinal.{u})
    (h₂ : PlacedMatch SD h μ Tm.E incl₂ (pY.iso Finset.univ) x z₂ κ)
    (hXJ : Model.card (X.vertex Finset.univ) ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)))
    {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier)
    (rq : γ → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrq : ∀ i, Tm.E.realize (rq i) = pY.iso Finset.univ
      (Y.le (Finset.subset_univ _) (h.onFace (occ i).1.val (occ i).1.property (occ i).2)))
    (hγ : #γ ≤ κ) (hlt : #(ζ ⊕ γ) < μ)
    (hN : Tm.E.NatDiagAll SD (Sum.elim z₁ (fun i => SupportTerm.along incl₁ (rq i)))
      (Sum.elim z₂ (fun i => SupportTerm.along incl₂ (rq i))))
    (σ : Cardinal.{u}) (hσ : #(ζ ⊕ γ) ≤ σ) (hσinf : aleph0 ≤ σ)
    (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ)) (hJ : SD.t σ ≤ Model.card (Tm.E.obj J₁)) :
    SD.same hσ (X.inK Finset.univ) (orderPresentation_obj_mem Tm.E J₁) hX hJ
      (Sum.elim x (fun i => X.le (Finset.subset_univ _) (occ i).2))
      (fun k => Tm.E.realize (Sum.elim z₁ (fun i => SupportTerm.along incl₁ (rq i)) k)) := by
  have hJJ : Model.card (Tm.E.obj (d.Vertex Finset.univ)) ≤ Model.card (Tm.E.obj J₂) :=
    Cardinal.mk_le_of_injective (Tm.E.map incl₂).injective
  have hJ₂ : SD.t σ ≤ Model.card (Tm.E.obj J₂) := hX.trans (hXJ.trans hJJ)
  have hM₁ := orderPresentation_obj_mem Tm.E J₁
  have hM₂ := orderPresentation_obj_mem Tm.E J₂
  have S2 := h₂ occ rq hrq hγ hlt σ hσ hσinf hX hJ₂
  have S1 := (hN σ hσinf hσ).same hσinf hJ hJ₂ hM₁ hM₂
  exact SD.trans hσ (X.inK _) hM₂ hM₁ hX hJ₂ hJ _ _ _ S2 (SD.symm hσ hM₁ hM₂ hJ hJ₂ _ _ S1)

end
end AEC
