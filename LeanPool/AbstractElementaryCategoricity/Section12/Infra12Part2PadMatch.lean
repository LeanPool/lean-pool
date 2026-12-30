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
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-473
- step: (p4) the placed comparison from natural diagrams: if, for every boundary query of size at
  most κ, the placed tuple with the query's representing terms has the natural diagram of the
  representing terms of the source tuple with the source query, then the placed tuple has the
  prescribed placed comparison through κ.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old
  tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with
  the coherent locally possible prescriptions on every bounded subset. For each bounded desired
  test size, closure under the full profile-count recursion in that lemma supplies a placement in
  an enlargement of this E-order realizing all prescriptions through that size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_pad` (levels closed
  under the profile-count recursion `infra_12_2_pad_levels`, local possibility read as natural
  diagrams over the target's E-order `infra_12_2_pad_local`, Lemma 6.4's padded clause over the
  boundary parameter set `infra_12_2_pad_compact`, the placed comparison from natural diagrams
  `infra_12_2_pad_match`, and the assembly); no hypothesis beyond `infra_12_2_fw_pad`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_pad_match (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (pX : TiledPresentation Tm d PX)
      (pY : TiledPresentation Tm d PY)
    {α β : Type u} (a : α → (X.vertex Finset.univ).carrier) (v : β → (X.vertex Finset.univ).carrier)
    (repX : (X.vertex Finset.univ).carrier → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrepX : ∀ x, Tm.E.realize (repX x) = pX.iso Finset.univ x)
    (rep : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) ⊕ α →
      SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrep : ∀ o, Tm.E.realize (rep (Sum.inl o)) =
      pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.val o.1.property o.2)))
    (μ : Cardinal.{u}) {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar]
    (incl : d.Vertex Finset.univ ↪o Jstar)
    (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar) (κ : Cardinal.{u})
    (H : ∀ {γ : Type u} (occ : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier)), #γ ≤ κ → #((α ⊕ β) ⊕ γ) < μ →
      Tm.E.NatDiagAll SD
        (Sum.elim zStar (fun j => SupportTerm.along incl (rep (Sum.inl (occ j)))))
        (Sum.elim (fun i => repX (Sum.elim a v i))
          (fun j => repX (X.le (Finset.subset_univ _) (occ j).2)))) :
    PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ := by
  intro γ occ rq hrq hγ hlt σ hσ hσinf hX hJ
  have N0 := H occ hγ hlt
  have N1 : Tm.E.NatDiagAll SD (Sum.elim zStar (fun j => SupportTerm.along incl (rq j)))
      (Sum.elim (fun i => repX (Sum.elim a v i))
        (fun j => repX (X.le (Finset.subset_univ _) (occ j).2))) :=
    (Tm.E.natPlacementRel SD).trans _ _ _ (OrderPresentation.NatDiagAll.of_realize_eq _ _ (by
      rintro (i | j)
      · rfl
      · change Tm.E.realize (SupportTerm.along incl (rq j)) =
          Tm.E.realize (SupportTerm.along incl (rep (Sum.inl (occ j))))
        rw [← Tm.E.realize_along, ← Tm.E.realize_along, hrq j, hrep])) N0
  have hEc : Model.card (Tm.E.obj (d.Vertex Finset.univ)) = Model.card (X.vertex Finset.univ) :=
    (Cardinal.mk_congr (pX.iso Finset.univ).toEquiv).symm
  have hEt : SD.t σ ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)) := hEc ▸ hX
  have hME := orderPresentation_obj_mem Tm.E (d.Vertex Finset.univ)
  have S1 := (N1 σ hσinf hσ).same hσinf hJ hEt (orderPresentation_obj_mem Tm.E Jstar) hME
  let xs := Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2)
  have S2 := SD.of_strong hσ (X.inK _) hME hX hEt xs
    (fun k => (pX.iso Finset.univ).toEmbedding (xs k)) (pX.iso Finset.univ).toEmbedding hσinf
    (strong_of_equiv K _ (X.inK _)) (fun _ => rfl)
  have e : (fun k => (pX.iso Finset.univ).toEmbedding (xs k)) = fun k => Tm.E.realize
      (Sum.elim (fun i => repX (Sum.elim a v i))
        (fun j => repX (X.le (Finset.subset_univ _) (occ j).2)) k) := by
    funext k; rcases k with i | j <;> simp [xs, hrepX]
  rw [e] at S2
  exact SD.trans hσ (X.inK _) hME _ hX hEt hJ _ _ _ S2 (SD.symm hσ _ hME hJ hEt _ _ S1)

end
end AEC
