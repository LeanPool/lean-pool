/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.LayoutTestingBound
public import LeanPool.AbstractElementaryCategoricity.Section12.TopOnlyTile
public import LeanPool.AbstractElementaryCategoricity.Section12.PrescribedBoundaryIso
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation
public import LeanPool.AbstractElementaryCategoricity.Section12.OrderPlacementRel
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Remaining
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdLevels
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdBridge
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdQueryOut
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdQueryIn

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:439-443
- step: (r2) the testing bound of Lemma 12.5 for the boundary layout: a permitted parameter layout
  given by representing terms of the boundary occurrences has the testing bound of Lemma 12.5
  (Definition of a layout testing bound used by Lemma 12.6).
- excerpt: aec.tex 4770 "The finite family of these designated parts is exactly a parameter layout
  covered by Lemma 12.5. That lemma also allows the bounded old matched tuple as fixed data. Use
  its testing bound for this layout in the following placement and realization arguments."; 4750
  (Lemma 12.6) "a permitted parameter layout B"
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

theorem infra_12_2_rl_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) :
    ∃ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u},
      EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (σ' : ActiveLabel L ↪ ℕ)
        (d : TiledOrders Tm.J₀ σ'), d.IsRationallyTiledAt μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PY : Y.IsPointed D) (h : PrescribedBoundaryIso K X Y)
        (pY : TiledPresentation Tm d PY)
        (q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) →
          SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ)),
        (∀ o, Tm.E.realize (q0 o) =
          pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.val o.1.property o.2))) →
        LayoutTestingBound K Tm.E SD q0 μ g := by
  classical
  obtain ⟨g, -, T5, hT5, h125⟩ := infra_12_5_remaining K Tm.E SD Tm.J₀
  obtain ⟨T6, hT6, hlev⟩ := infra_12_2_id_levels K SD g (#Tm.J₀ ⊔ aleph0)
  refine ⟨g, T5 ∩ T6, hT5.inter hT6, ?_⟩
  rintro μ ⟨hμ5, hμ6⟩ n L σ' d hdRat hdcard X Y PY h pY q0 hq0
  obtain ⟨hcμ, -, hgμ⟩ := hlev μ hμ6
  have hJ0 : #Tm.J₀ < μ := le_sup_left.trans_lt hcμ
  obtain ⟨m, 𝒜, H, _, _, φ, hface, hpart⟩ := infra_12_2_id_bridge d μ hdRat
  have hTcard : #(TiledOrder Tm.J₀ H) = μ := (Cardinal.mk_congr φ.toEquiv).symm.trans hdcard
  unfold LayoutTestingBound
  intro Istar _ _ incl α β σ τ hσinf hα hβ hσμ hτμ t s c hyp ι q κ hq hκinf hκμ
  let N := Tm.E.natPlacementRel SD
  let incl' : TiledOrder Tm.J₀ H ↪o Istar := φ.symm.toOrderEmbedding.trans incl
  let c' : β → SupportTerm Tm.E.lab Tm.E.arity (TiledOrder Tm.J₀ H) :=
    fun b => SupportTerm.along φ.toOrderEmbedding (c b)
  have hφ : φ.toOrderEmbedding.trans incl' = incl := by
    ext x; simp [incl']
  have hc : ∀ b, SupportTerm.along incl' (c' b) = SupportTerm.along incl (c b) := by
    intro b
    change SupportTerm.along (φ.toOrderEmbedding.trans incl') (c b) = _
    rw [hφ]
  -- realizations of designated-part terms read in Istar
  have hpr : ∀ (A : Finset (Fin m))
      (r : SupportTerm Tm.E.lab Tm.E.arity ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A))
      (o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier)),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.val o.1.property o.2)) →
      Tm.E.realize (SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar)) r) =
        Tm.E.realize (SupportTerm.along incl (q0 o)) := by
    intro A r o hr
    change Tm.E.realize (SupportTerm.along incl (SupportTerm.along
      ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) r)) = _
    rw [← Tm.E.realize_along incl, hr, ← hq0 o, Tm.E.realize_along]
  have key := h125 μ hμ5 m 𝒜 H hTcard incl' σ τ hα hβ hσinf hσμ hτμ hJ0 (hgμ σ τ hσμ hτμ) t s c'
    ?hyp
  case hyp =>
    intro ι' q' hq' hquery
    have hocc : ∀ i : ι', ∃ o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier),
        Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q' i).2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.val o.1.property o.2)) := by
      intro i
      obtain ⟨s0, hs0, hA⟩ := hpart (q' i).1.val (q' i).1.property
      obtain ⟨x, hx⟩ := infra_12_2_id_query_in Tm d h pY φ s0 hs0 (q' i).1.val hA (q' i).2
      exact ⟨⟨⟨s0, hs0⟩, x⟩, hx⟩
    choose occ' hocc' using hocc
    have H1 : N.R _ _ := OrderPresentation.NatDiagAll.of_one
      ((hσinf.trans le_self_add).trans le_self_add) (hyp occ' hq' hquery)
    have L0 : N.R (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c' b)))
          (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar))
            (q' i).2))
        (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (occ' i)))) := by
      refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
      rintro ((j | b) | i)
      · rfl
      · exact congrArg Tm.E.realize (hc b)
      · exact hpr _ _ _ (hocc' i)
    have L1 : N.R (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
          (fun i => SupportTerm.along incl (q0 (occ' i))))
        (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c' b)))
          (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar))
            (q' i).2)) := by
      refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
      rintro ((j | b) | i)
      · rfl
      · exact congrArg Tm.E.realize (hc b).symm
      · exact (hpr _ _ _ (hocc' i)).symm
    exact (N.trans _ _ _ (N.trans _ _ _ L0 H1) L1) _
      ((hσinf.trans le_self_add).trans le_self_add) hquery
  -- the query of the goal, represented in designated parts
  have hout : ∀ i : ι, ∃ q'' : Σ A : 𝒜, SupportTerm Tm.E.lab Tm.E.arity
      ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A.val),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) q''.2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _)
          (h.onFace (q i).1.val (q i).1.property (q i).2)) := by
    intro i
    obtain ⟨A, hA𝒜, hA⟩ := hface (q i).1.val (q i).1.property
    obtain ⟨r, hr⟩ := infra_12_2_id_query_out Tm d h pY φ (q i).1.val (q i).1.property A hA (q i).2
    exact ⟨⟨⟨A, hA𝒜⟩, r⟩, hr⟩
  choose q'' hq'' using hout
  have hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + κ := hq.trans le_add_self
  have K1 := key κ ι q'' hquery hκμ
  have K2 : N.R _ _ := OrderPresentation.NatDiagAll.of_one
    ((hσinf.trans le_self_add).trans le_self_add) K1
  have L0 : N.R (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
        (fun i => SupportTerm.along incl (q0 (q i))))
      (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c' b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar))
          (q'' i).2)) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((j | b) | i)
    · rfl
    · exact congrArg Tm.E.realize (hc b).symm
    · exact (hpr _ _ _ (hq'' i)).symm
  have L1 : N.R (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c' b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Istar))
          (q'' i).2))
      (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
        (fun i => SupportTerm.along incl (q0 (q i)))) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((j | b) | i)
    · rfl
    · exact congrArg Tm.E.realize (hc b)
    · exact hpr _ _ _ (hq'' i)
  exact (N.trans _ _ _ (N.trans _ _ _ L0 K2) L1) κ hκinf hq

end
end AEC
