/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActCard
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActTclosed
public import LeanPool.AbstractElementaryCategoricity.Section4.Prop43BAF
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:459-464
- step: (f4) local possibility: for a match satisfying (15), a bounded request v and one bounded
  boundary list, some tuple of the actual target top realizes the transported joint comparison over
  the list and the old tuple.
- excerpt: aec.tex 4778–4780 "Every bounded local request is possible in the target top. To see
  this, collect all its boundary parameters into one bounded list. The invariant matches that list
  jointly with a⁻. Bounded diagram homogeneity, or the equivalent saturation clause, then realizes
  the requested extension v⁻ over its target copy and the actual old tuple."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum
  `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with
  `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility
  `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at
  the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`,
  and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier
  steps of the same proof. INTERPRETATION: "possible in the target top" is realization by a tuple
  of the target top for that one list (the witness may depend on the list).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_fw_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {n : ℕ} {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), BoundaryMatch SD h μ a b →
        ∀ (v : β → (X.vertex Finset.univ).carrier) {γ : Type u} (occ : γ →
          Σ s : {s : Finset (Fin (n + 1)) // s ≠ Finset.univ}, (X.vertex s.val).carrier),
          #((α ⊕ β) ⊕ γ) < μ →
          ∃ c : β → (Y.vertex Finset.univ).carrier,
            ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (_hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                (Sum.elim (Sum.elim b c) (fun i =>
                  Y.le (Finset.subset_univ _)
                    (h.onFace (occ i).1.val (occ i).1.property (occ i).2))) := by
  classical
  have : ArbitrarilyLarge K := arbitrarilyLarge_of_categoricalUnbounded K
  obtain ⟨Tc, hTc, hcard⟩ := infra_12_2_act_card K D hD hD0 hls0 hL
  refine ⟨_, ((hTc.inter (infra_12_2_act_tclosed SD)).tail
    (Order.succ (ls K ⊔ aleph0))).countableCofinality, ?_⟩
  rintro μ ⟨⟨⟨hμc, hμt⟩, hμl⟩, hcof⟩ X Y PX PY hXu hYu h hPt α β a b hab v γ occ hlt
  have hlμ : ls K ⊔ aleph0 < μ := Order.succ_le_iff.mp hμl
  have hω : aleph0 < μ := le_sup_right.trans_lt hlμ
  have hls : ls K < μ := le_sup_left.trans_lt hlμ
  have hXc : Model.card (X.vertex Finset.univ) = μ := hcard μ hμc X PX hXu
  have hYc : Model.card (Y.vertex Finset.univ) = μ := hcard μ hμc Y PY hYu
  -- the boundary parameters of the request with the old tuple form one bounded list
  have hαγ : #(α ⊕ γ) < μ :=
    (Cardinal.mk_le_of_injective (f := Sum.map (Sum.inl : α → α ⊕ β) (id : γ → γ))
      (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩)).trans_lt hlt
  have hσ0 : #(α ⊕ γ) ⊔ aleph0 < μ := max_lt hαγ hω
  have htσ : SD.t (#(α ⊕ γ) ⊔ aleph0) ≤ μ := (hμt _ hσ0).le
  -- the invariant matches that list jointly with the old tuple (15)
  have H := hab occ hαγ (#(α ⊕ γ) ⊔ aleph0) le_sup_left le_sup_right
    (htσ.trans_eq hXc.symm) (htσ.trans_eq hYc.symm)
  -- bounded diagram homogeneity (Proposition 4.3) gives an isomorphism of the tops over it
  obtain ⟨e, he⟩ := (prop43_hull_back_and_forth K SD μ hls hcof (fun σ _ hσ => hμt σ hσ)).2
    (X.vertex Finset.univ) (Y.vertex Finset.univ) _ _ (X.inK _) (Y.inK _) hαγ hXc hYc
    ⟨_, le_sup_left, le_sup_right, _, _, H⟩
  refine ⟨fun j => e (v j), fun σ hσ hσinf hX hY => ?_⟩
  refine SD.of_strong hσ (X.inK _) (Y.inK _) hX hY _ _ e.toEmbedding hσinf
    (strong_of_equiv K e (X.inK _)) ?_
  rintro ((i | j) | k)
  · simpa using he (Sum.inl i)
  · rfl
  · simpa using he (Sum.inr k)

end
end AEC
