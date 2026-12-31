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
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:457-459
- step: (p2) local possibility read in the E-order: for each bounded list of boundary parameters
  and old coordinates, the local possibility hypothesis gives terms over J whose joint natural
  diagram with the parameters' representing terms equals that of the representing terms of the
  source tuple with the source parameters.
- excerpt: aec.tex 4778 "Prescribe its joint comparisons with B⁺ by transport along h, and
  prescribe the actual values a⁺ for the old coordinates."; aec.tex 4782 "Apply Lemma 6.4 to the
  chosen boundary parameter set, keeping the old tuple fixed. The underlying E-order need not be
  well-ordered, so use its padded-order clause with the coherent locally possible prescriptions on
  every bounded subset. For each bounded desired test size, closure under the full profile-count
  recursion in that lemma supplies a placement in an enlargement of this E-order realizing all
  prescriptions through that size."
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

theorem infra_12_2_pad_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
    (b : α → (Y.vertex Finset.univ).carrier) (rb : α →
      SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ))
    (hrb : ∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) (hrepr : ∀ i,
      rep (Sum.inr i) = rb i)
    (μ : Cardinal.{u}) (hμ0 : aleph0 < μ) (ht : ∀ σ, σ < μ → SD.t σ < μ)
    (hls : ls K < μ) (hcard : #(d.Vertex Finset.univ) = μ)
    (hloc : ∀ {γ : Type u} (occ : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier)), #((α ⊕ β) ⊕ γ) < μ →
          ∃ c : β → (Y.vertex Finset.univ).carrier,
            ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (_hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                (Sum.elim (Sum.elim b c) (fun i =>
                  Y.le (Finset.subset_univ _)
                    (h.onFace (occ i).1.val (occ i).1.property (occ i).2)))) :
    ∀ {γ : Type u} (p : γ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier) ⊕ α), #((α ⊕ β) ⊕ γ) < μ →
      ∃ c : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
        Tm.E.NatDiagAll SD
          (Sum.elim (fun i => repX (Sum.elim a v i))
            (fun j => repX (Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a (p j))))
          (Sum.elim c (fun j => rep (p j))) := by
  classical
  intro γ p hp
  let I := d.Vertex Finset.univ
  -- the boundary entries of the list
  let γ₀ := {j : γ // (p j).isLeft = true}
  let occ : γ₀ → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) :=
    fun j => Sum.getLeft (p j.val) j.property
  have hγ₀ : #((α ⊕ β) ⊕ γ₀) < μ :=
    (mk_le_of_injective (f := Sum.map id Subtype.val)
      (Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩)).trans_lt hp
  obtain ⟨c, hc⟩ := hloc occ hγ₀
  -- cardinalities: both tops are presented by E(J), of size µ
  have hEc : Model.card (Tm.E.obj I) = μ := orderPresentation_obj_card Tm.E hcard hls.le hμ0.le
  have hXc : Model.card (X.vertex Finset.univ) = μ :=
    (Cardinal.mk_congr (pX.iso Finset.univ).toEquiv).trans hEc
  have hYc : Model.card (Y.vertex Finset.univ) = μ :=
    (Cardinal.mk_congr (pY.iso Finset.univ).toEquiv).trans hEc
  let σ₀ : Cardinal.{u} := max #((α ⊕ β) ⊕ γ₀) aleph0
  have hσ₀μ : σ₀ < μ := max_lt hγ₀ hμ0
  have htσ : SD.t σ₀ ≤ μ := (ht σ₀ hσ₀μ).le
  have hs := hc σ₀ (le_max_left _ _) (le_max_right _ _) (hXc ▸ htσ) (hYc ▸ htσ)
  have hME : K.Mem (Tm.E.obj I) := orderPresentation_obj_mem Tm.E I
  have hEt : SD.t σ₀ ≤ Model.card (Tm.E.obj I) := hEc ▸ htσ
  -- transport both lists into E(J)
  let XL := Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2)
  let YL := Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _)
    (h.onFace (occ i).1.val (occ i).1.property (occ i).2))
  have hsX := SD.of_strong (le_max_left _ _) (X.inK _) hME (hXc ▸ htσ) hEt XL
    (fun k => (pX.iso Finset.univ).toEmbedding (XL k)) (pX.iso Finset.univ).toEmbedding
      (le_max_right _ _) (strong_of_equiv K _ (X.inK _))
    (fun _ => rfl)
  have hsY := SD.of_strong (le_max_left _ _) (Y.inK _) hME (hYc ▸ htσ) hEt YL
    (fun k => (pY.iso Finset.univ).toEmbedding (YL k)) (pY.iso Finset.univ).toEmbedding
      (le_max_right _ _) (strong_of_equiv K _ (Y.inK _))
    (fun _ => rfl)
  have hsE := SD.trans _ hME (X.inK _) hME hEt (hXc ▸ htσ) hEt _ _ _
    (SD.symm _ (X.inK _) hME _ _ _ _ hsX) (SD.trans _ (X.inK _) (Y.inK _) hME _ _ hEt _ _ _ hs hsY)
  choose cT hcT using fun j => Tm.E.realize_surjective (pY.iso Finset.univ (c j))
  let L1 : (α ⊕ β) ⊕ γ₀ → SupportTerm Tm.E.lab Tm.E.arity I :=
    Sum.elim (fun i => repX (Sum.elim a v i)) (fun j =>
      repX (X.le (Finset.subset_univ _) (occ j).2))
  let L2 : (α ⊕ β) ⊕ γ₀ → SupportTerm Tm.E.lab Tm.E.arity I :=
    Sum.elim (Sum.elim rb cT) (fun j => rep (Sum.inl (occ j)))
  have hL : SD.same (le_max_left _ _) hME hME hEt hEt (fun k => Tm.E.realize (L1 k))
      (fun k => Tm.E.realize (L2 k)) := by
    have e1 : (fun k => Tm.E.realize (L1 k)) = fun k => (pX.iso Finset.univ).toEmbedding
        ((Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2)) k) := by
      funext k; rcases k with (i | i) | j <;> simp [L1, hrepX]
    have e2 : (fun k => Tm.E.realize (L2 k)) = fun k => (pY.iso Finset.univ).toEmbedding
        ((Sum.elim (Sum.elim b c) (fun i => Y.le (Finset.subset_univ _)
          (h.onFace (occ i).1.val (occ i).1.property (occ i).2))) k) := by
      funext k; rcases k with (i | i) | j <;> simp [L2, hrb, hcT, hrep]
    rw [e1, e2]; exact hsE
  have hN : Tm.E.NatDiagAll SD L1 L2 :=
    OrderPresentation.NatDiagAll.of_one (le_max_right _ _)
      (sameNaturalDiagram_of_D_same Tm.E SD (le_max_left _ _) L1 L2 hEt hME hL)
  -- reindex: old coordinates among the parameters point to the old tuple
  let ι : (α ⊕ β) ⊕ γ → (α ⊕ β) ⊕ γ₀ := Sum.elim Sum.inl (fun j =>
    if hj : (p j).isLeft = true then Sum.inr ⟨j, hj⟩
    else Sum.inl (Sum.inl (Sum.getRight (p j) (by cases hq : p j <;> simp_all))))
  have hN' := (Tm.E.natPlacementRel SD).reindex L1 L2 ι hN
  refine ⟨Sum.elim rb cT, ?_⟩
  have h1 : ∀ k, Tm.E.realize (Sum.elim (fun i => repX (Sum.elim a v i))
      (fun j => repX (Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a (p j))) k) =
      Tm.E.realize (L1 (ι k)) := by
    rintro (i | j)
    · rfl
    · by_cases hj : (p j).isLeft = true
      · have hpj : p j = Sum.inl (Sum.getLeft (p j) hj) := (Sum.inl_getLeft _ hj).symm
        simp only [ι, Sum.elim_inr, hj, ↓reduceDIte, L1]
        exact congrArg (fun x => Tm.E.realize (repX (Sum.elim (fun o =>
          X.le (Finset.subset_univ _) o.2) a x))) hpj
      · have hr : (p j).isRight = true := by cases hq : p j <;> simp_all
        have hpj : p j = Sum.inr (Sum.getRight (p j) hr) := (Sum.inr_getRight _ hr).symm
        simp only [ι, Sum.elim_inr, hj, L1]
        exact congrArg (fun x => Tm.E.realize (repX (Sum.elim (fun o =>
          X.le (Finset.subset_univ _) o.2) a x))) hpj
  have h2 : ∀ k, Tm.E.realize (L2 (ι k)) =
      Tm.E.realize (Sum.elim (Sum.elim rb cT) (fun j => rep (p j)) k) := by
    rintro (i | j)
    · rfl
    · by_cases hj : (p j).isLeft = true
      · have hpj : p j = Sum.inl (Sum.getLeft (p j) hj) := (Sum.inl_getLeft _ hj).symm
        simp only [ι, Sum.elim_inr, hj, ↓reduceDIte, L2]
        exact (congrArg (fun x => Tm.E.realize (rep x)) hpj).symm
      · have hr : (p j).isRight = true := by cases hq : p j <;> simp_all
        have hpj : p j = Sum.inr (Sum.getRight (p j) hr) := (Sum.inr_getRight _ hr).symm
        simp only [ι, Sum.elim_inr, hj, L2]
        change Tm.E.realize (rb _) = _
        rw [← hrepr]
        exact congrArg (fun x => Tm.E.realize (rep x)) hpj.symm
  exact (Tm.E.natPlacementRel SD).trans _ _ _ (OrderPresentation.NatDiagAll.of_realize_eq _ _ h1)
    ((Tm.E.natPlacementRel SD).trans _ _ _ hN' (OrderPresentation.NatDiagAll.of_realize_eq _ _ h2))

end
end AEC
