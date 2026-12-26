/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.PlacedMatch
public import LeanPool.AbstractElementaryCategoricity.Section12.TopOnlyTile
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Remaining
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdLevels
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdBridge
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdQueryOut
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdQueryIn
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdAgree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2IdBack

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:473-481
- step: (f6) identification at the Lemma 12.5 bound: if placements exist at every bounded test
  size, one placement has the prescribed comparison on every bounded query (Lemma 12.5 with the old
  tuple as fixed data).
- excerpt: aec.tex 4782 "Choose the test size at least the bound from Lemma 12.5, including the old
  tuple as fixed data. Any two such outputs agree on that bound, so the lemma identifies their full
  placed comparisons. Fix one output. For any bounded query choose another output at a test size
  including that query; their equality proves that the fixed output also has the prescribed value
  there. Thus a bounded tuple v* has the required placed comparison on every bounded query, with
  the previous coordinate equalities included."
- note: Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_2_id_levels`,
  `infra_12_2_id_bridge`, `infra_12_2_id_query_out`, `infra_12_2_id_query_in`,
  `infra_12_2_id_agree`, `infra_12_2_id_back`; the assembly below is proved: take the Lemma 12.5
  bound g at J₀, fix an output at test size g(σ, τ) (σ = |β| + ℵ₀ new coordinates, τ = |α| old
  coordinates as fixed data), and for a bounded query take a second output at a test size including
  it, amalgamate the two enlargements over J, read the boundary queries as designated-part queries
  through the tiled order, and apply Lemma 12.5. REPAIR OF STUB DECOMPOSITION (Dec 15): the top
  cardinalities |X_top| = |Y_top| = µ (output of `infra_12_2_act_card` in the same proof) are taken
  as hypotheses. Original note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of
  `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present`
  with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility
  `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at
  the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`,
  and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier
  steps of the same proof. The placements of `infra_12_2_fw_pad` are taken as the hypothesis (that
  step's output).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_fw_ident (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) (htop : (Finset.univ : Finset (Fin n)) ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (σ' : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ'), d.IsAt μ →
        d.IsRationallyTiledAt μ → d.HasTopOnlyTile htop μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        #(X.vertex Finset.univ).carrier = μ → #(Y.vertex Finset.univ).carrier = μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ (pY : TiledPresentation Tm d PY)
          {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
        ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
          (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
        (∀ κ < μ, ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ) →
        ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ := by
  classical
  obtain ⟨g, -, T5, hT5, h125⟩ := infra_12_5_remaining K Tm.E SD Tm.J₀
  obtain ⟨T6, hT6, hlev⟩ := infra_12_2_id_levels K SD g (#Tm.J₀ ⊔ aleph0)
  refine ⟨T5 ∩ T6, hT5.inter hT6, ?_⟩
  rintro μ ⟨hμ5, hμ6⟩ σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu hXc hYc h hPt pY α β a b ha
    hab v hv rb hrb hpl
  obtain ⟨hcμ, htμ, hgμ⟩ := hlev μ hμ6
  have hJ0 : #Tm.J₀ < μ := le_sup_left.trans_lt hcμ
  have hω : aleph0 < μ := le_sup_right.trans_lt hcμ
  obtain ⟨m, 𝒜, H, _, _, φ, hface, hpart⟩ := infra_12_2_id_bridge d μ hdRat
  have hTcard : #(TiledOrder Tm.J₀ H) = μ := (Cardinal.mk_congr φ.toEquiv).symm.trans hdcard
  have hEJ : Model.card (Tm.E.obj (d.Vertex Finset.univ)) = μ :=
    (Cardinal.mk_congr (pY.iso Finset.univ).toEquiv).symm.trans hYc
  have hXJ : Model.card (X.vertex Finset.univ) ≤ Model.card (Tm.E.obj (d.Vertex Finset.univ)) :=
    le_of_eq (hXc.trans hEJ.symm)
  have hsum3 : ∀ {A B C : Type u}, #A < μ → #B < μ → #C < μ → #((A ⊕ B) ⊕ C) < μ := by
    intro A B C hA hB hC
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact add_lt_of_lt hω.le (add_lt_of_lt hω.le hA hB) hC
  set σ : Cardinal.{u} := #β ⊔ aleph0 with hσdef
  set τ : Cardinal.{u} := #α with hτdef
  have hσμ : σ < μ := max_lt hv hω
  have hgστ : g σ τ < μ := hgμ σ τ hσμ ha
  obtain ⟨J0s, _, _, incl0, z0, hold0, hpl0⟩ := hpl (g σ τ) hgστ
  refine ⟨J0s, inferInstance, inferInstance, incl0, z0, hold0, ?_⟩
  intro γ occ rq hrq hγμ hlt σ₁ hσ₁ hσ₁inf hX hJ
  have hγlt : #γ < μ := (Cardinal.mk_le_of_injective Sum.inr_injective).trans_lt hlt
  obtain ⟨J1s, _, _, incl1, z1, hold1, hpl1⟩ := hpl (max (g σ τ) #γ) (max_lt hgστ hγlt)
  obtain ⟨Is, _, F0, F1, hF⟩ := exists_linearOrder_amalgam incl0 incl1
  have : Nonempty Is := ⟨F0 (Classical.arbitrary _)⟩
  let incl : d.Vertex Finset.univ ↪o Is := incl0.trans F0
  have hincl1 : incl1.trans F1 = incl := by
    ext x; exact (hF x).symm
  let incl' : TiledOrder Tm.J₀ H ↪o Is := φ.symm.toOrderEmbedding.trans incl
  let c : α → SupportTerm Tm.E.lab Tm.E.arity (TiledOrder Tm.J₀ H) :=
    fun i => SupportTerm.along φ.toOrderEmbedding (rb i)
  have hφ : φ.toOrderEmbedding.trans incl' = incl := by
    ext x; simp [incl']
  have hc : ∀ i, SupportTerm.along incl' (c i) = SupportTerm.along incl (rb i) := by
    intro i
    change SupportTerm.along (φ.toOrderEmbedding.trans incl') (rb i) = _
    rw [hφ]
  have hz0 : ∀ i, SupportTerm.along F0 (z0 (Sum.inl i)) = SupportTerm.along incl (rb i) := by
    intro i; rw [hold0 i]; rfl
  have hz1 : ∀ i, SupportTerm.along F1 (z1 (Sum.inl i)) = SupportTerm.along incl (rb i) := by
    intro i; rw [hold1 i, SupportTerm.along_trans, hincl1]
  let t : β → SupportTerm Tm.E.lab Tm.E.arity Is := fun j => SupportTerm.along F0 (z0 (Sum.inr j))
  let s : β → SupportTerm Tm.E.lab Tm.E.arity Is := fun j => SupportTerm.along F1 (z1 (Sum.inr j))
  let N := Tm.E.natPlacementRel SD
  let ρ : ∀ {ι : Type u}, (β ⊕ α) ⊕ ι → (α ⊕ β) ⊕ ι := fun k => Sum.map Sum.swap id k
  have key := h125 μ hμ5 m 𝒜 H hTcard incl' σ τ (le_max_left _ _) le_rfl (le_max_right _ _) hσμ
    ha hJ0 hgστ t s c ?hyp
  case hyp =>
    intro ι q hq hquery
    -- each designated-part query term is the transport of a boundary occurrence
    have hocc : ∀ i : ι, ∃ o : Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier,
        Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q i).2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.val o.1.property o.2)) := by
      intro i
      obtain ⟨s0, hs0, hA⟩ := hpart (q i).1.val (q i).1.property
      obtain ⟨x, hx⟩ := infra_12_2_id_query_in Tm d h pY φ s0 hs0 (q i).1.val hA (q i).2
      exact ⟨⟨⟨s0, hs0⟩, x⟩, hx⟩
    choose occ' hocc' using hocc
    let rq' : ι → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ) := fun i =>
      SupportTerm.along ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q i).2
    have hιμ : #ι < μ := hq.trans_lt hgστ
    have hlt' : #((α ⊕ β) ⊕ ι) < μ := hsum3 ha hv hιμ
    have hlt'' : #((α ⊕ β) ⊕ ι) ⊔ aleph0 < μ := max_lt hlt' hω
    have ht' : SD.t (#((α ⊕ β) ⊕ ι) ⊔ aleph0) < μ := htμ _ hlt''
    have N1 := infra_12_2_id_agree SD Tm d h pY μ (Sum.elim a v) incl0 incl1 z0 z1 (g σ τ) hpl0
      (fun {γ'} occ'' rq'' hrq'' hγ'' => hpl1 occ'' rq'' hrq'' (hγ''.trans (le_max_left _ _)))
      occ' rq' hocc' hq hlt' (by rw [Model.card, hXc]; exact ht'.le)
      (by rw [hEJ]; exact ht'.le)
    have N2 := N.along _ _ F0 F1 N1
    have N3 := N.reindex _ _ (fun k => ρ k) N2
    have e1 : (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)) =
        fun k => SupportTerm.along F0
          (Sum.elim z0 (fun i => SupportTerm.along incl0 (rq' i)) (ρ k)) := by
      funext k
      rcases k with (j | i) | i
      · rfl
      · exact (hc i).trans (hz0 i).symm
      · rfl
    have e2 : (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)) =
        fun k => SupportTerm.along F1
          (Sum.elim z1 (fun i => SupportTerm.along incl1 (rq' i)) (ρ k)) := by
      funext k
      rcases k with (j | i) | i
      · rfl
      · exact (hc i).trans (hz1 i).symm
      · change _ = SupportTerm.along (incl1.trans F1) (rq' i)
        rw [hincl1]; rfl
    rw [e1, e2]
    exact N3 _ ((le_max_right _ _).trans (le_self_add.trans le_self_add)) hquery
  -- the query of the goal, represented in designated parts
  have hout : ∀ i : γ, ∃ q : Σ A : 𝒜, SupportTerm Tm.E.lab Tm.E.arity
      ↥(TiledOrder.part (J₀ := Tm.J₀) (H := H) A.val),
      Tm.E.realize (SupportTerm.along
          ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) q.2) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _)
          (h.onFace (occ i).1.val (occ i).1.property (occ i).2)) := by
    intro i
    obtain ⟨A, hA𝒜, hA⟩ := hface (occ i).1.val (occ i).1.property
    obtain ⟨r, hr⟩ := infra_12_2_id_query_out Tm d h pY φ (occ i).1.val
      (occ i).1.property A hA (occ i).2
    exact ⟨⟨⟨A, hA𝒜⟩, r⟩, hr⟩
  choose q hq using hout
  have hquery : #((β ⊕ α) ⊕ γ) ≤ σ + τ + #γ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact add_le_add (add_le_add (le_max_left _ _) le_rfl) le_rfl
  have K1 := key #γ γ q hquery hγlt
  have K2 : N.R _ _ := OrderPresentation.NatDiagAll.of_one
    ((le_max_right _ _).trans (le_self_add.trans le_self_add)) K1
  have K3 := N.reindex _ _ (fun k : (α ⊕ β) ⊕ γ => Sum.map Sum.swap id k) K2
  have hreal : ∀ i, Tm.E.realize (SupportTerm.along
      (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2) =
      Tm.E.realize (SupportTerm.along incl (rq i)) := by
    intro i
    change Tm.E.realize (SupportTerm.along incl (SupportTerm.along
      ((OrderEmbedding.subtype _).trans φ.symm.toOrderEmbedding) (q i).2)) = _
    rw [← Tm.E.realize_along incl, hq i, ← hrq i, Tm.E.realize_along]
  have L0 : N.R (fun k => SupportTerm.along F0
      (Sum.elim z0 (fun i => SupportTerm.along incl0 (rq i)) k))
      (fun k => Sum.elim (Sum.elim t (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)
        (Sum.map Sum.swap id k)) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((i | j) | i)
    · exact congrArg Tm.E.realize ((hz0 i).trans (hc i).symm)
    · rfl
    · exact (hreal i).symm
  have L1 : N.R (fun k => Sum.elim (Sum.elim s (fun b => SupportTerm.along incl' (c b)))
        (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl' : _ ↪o Is)) (q i).2)
        (Sum.map Sum.swap id k))
      (fun k => SupportTerm.along F1
        (Sum.elim z1 (fun i => SupportTerm.along incl1 (rq i)) k)) := by
    refine OrderPresentation.NatDiagAll.of_realize_eq _ _ ?_
    rintro ((i | j) | i)
    · exact congrArg Tm.E.realize ((hc i).trans (hz1 i).symm)
    · rfl
    · refine (hreal i).trans ?_
      change _ = Tm.E.realize (SupportTerm.along (incl1.trans F1) (rq i))
      rw [hincl1]
  have L2 := N.trans _ _ _ (N.trans _ _ _ L0 K3) L1
  have L3 := N.of_along _ _ F0 F1 L2
  exact infra_12_2_id_back SD Tm d h pY μ (Sum.elim a v) incl0 incl1 z0 z1 (max (g σ τ) #γ) hpl1
    hXJ occ rq hrq (le_max_right _ _) hlt L3 σ₁ hσ₁ hσ₁inf hX hJ

end
end AEC
