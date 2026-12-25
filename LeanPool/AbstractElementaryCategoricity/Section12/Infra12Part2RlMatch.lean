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
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:489-491
- step: (r3) the realized tuple satisfies (15): a tuple of E(J) retaining the old representations
  and having the natural diagram of the placement jointly with every bounded boundary query, read
  in the target top through the tiled presentation, satisfies (15) for the larger tuple.
- excerpt: aec.tex 4784 "It realizes the placed comparison by a tuple v⁺ inside the actual target,
  retaining a⁺ and satisfying (15) for the larger tuple."; 4776 "D^K(a⁻, b) = D^K(a⁺, h(b)) for
  every bounded occurrence-tagged b in B⁻. (15)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_realize` (representing
  terms of the boundary occurrences avoiding the top-only tile `infra_12_2_rl_layout`, the testing
  bound of Lemma 12.5 for this layout `infra_12_2_rl_bound`, the K-diagram match (15) from the
  realized placement `infra_12_2_rl_match`, and the assembly, which applies Lemma 12.6 to the
  strip); no hypothesis beyond `infra_12_2_fw_realize`'s own, except the outputs of the earlier
  steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_rl_match {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ} (d : TiledOrders Tm.J₀ σ')
    {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
    (pY : TiledPresentation Tm d PY) (μ : Cardinal.{u}) (hω : aleph0 < μ) {α β : Type u}
    (a : α → (X.vertex Finset.univ).carrier) (b : α → (Y.vertex Finset.univ).carrier)
    (v : β → (X.vertex Finset.univ).carrier)
    (rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrb : ∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i))
    {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar] (incl : d.Vertex Finset.univ ↪o Jstar)
    (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar)
    (hpl : PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ)
    (q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) →
      SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hq0 : ∀ o, Tm.E.realize (q0 o) =
      pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.val o.1.property o.2)))
    (z : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hzold : ∀ i, SupportTerm.along incl (z (Sum.inl i)) = SupportTerm.along incl (rb i))
    (hz : ∀ {ι : Type u} (q : ι → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier)) (κ : Cardinal.{u})
      (hq : #((α ⊕ β) ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
        SameNaturalDiagram K Tm.E SD κ hq (Sum.elim z (fun k => q0 (q k)))
          (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k))))) :
    BoundaryMatch SD h μ (Sum.elim a v)
      (Sum.elim b (fun j => (pY.iso Finset.univ).symm (Tm.E.realize (z (Sum.inr j))))) := by
  intro γ occ hlt σ hσ hσinf hX hY
  have hMJ := orderPresentation_obj_mem Tm.E (d.Vertex Finset.univ)
  have hMJs := orderPresentation_obj_mem Tm.E Jstar
  have hEc : Model.card (Tm.E.obj (d.Vertex Finset.univ)) = Model.card (Y.vertex Finset.univ) :=
    (Cardinal.mk_congr (pY.iso Finset.univ).toEquiv).symm
  have hJ : SD.t σ ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)) := hEc ▸ hY
  have hJs : SD.t σ ≤ Model.card (Tm.E.obj Jstar) :=
    hJ.trans (Cardinal.mk_le_of_injective (Tm.E.map incl).injective)
  have hγ : #γ ≤ μ := ((Cardinal.mk_le_of_injective Sum.inr_injective).trans_lt hlt).le
  have S1 := hpl occ (fun i => q0 (occ i)) (fun i => hq0 (occ i)) hγ hlt σ hσ hσinf hX hJs
  have hκ : #((α ⊕ β) ⊕ γ) ⊔ aleph0 < μ := max_lt hlt hω
  have N0 := hz occ _ le_sup_left le_sup_right hκ
  have N1 := OrderPresentation.NatDiagAll.of_one le_sup_right N0
  have S2 := (N1 σ hσinf hσ).same hσinf hJ hJs hMJ hMJs
  have S3 := SD.trans hσ (X.inK _) hMJs hMJ hX hJs hJ _ _ _ S1 (SD.symm hσ hMJ hMJs hJ hJs _ _ S2)
  have hzr : ∀ i, Tm.E.realize (z (Sum.inl i)) = Tm.E.realize (rb i) := fun i =>
    (Tm.E.map incl).injective (by rw [Tm.E.realize_along, Tm.E.realize_along, hzold i])
  have S4 := SD.of_strong hσ hMJ (Y.inK _) hJ hY
    (fun k => Tm.E.realize (Sum.elim z (fun k => q0 (occ k)) k))
    (Sum.elim (Sum.elim b (fun j => (pY.iso Finset.univ).symm (Tm.E.realize (z (Sum.inr j)))))
      (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.val (occ i).1.property (occ i).2)))
    (pY.iso Finset.univ).symm.toEmbedding hσinf (strong_of_equiv K _ hMJ) (by
      rintro ((i | j) | i)
      · change (pY.iso Finset.univ).symm (Tm.E.realize (z (Sum.inl i))) = b i
        rw [hzr, hrb]
        simp
      · rfl
      · change (pY.iso Finset.univ).symm (Tm.E.realize (q0 (occ i))) = _
        rw [hq0]
        simp)
  exact SD.trans hσ (X.inK _) hMJ (Y.inK _) hX hJ hY _ _ _ S3 S4

end
end AEC
