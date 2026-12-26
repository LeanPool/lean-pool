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
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2PadLevels
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2PadCompact
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2PadLocal
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2PadMatch

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:466-473
- step: (f5) padded placement at one test size: from locally possible prescriptions on every
  bounded boundary list, Lemma 6.4's padded-order clause gives, for each bounded test size κ, a
  placement of the requested tuple in an enlargement of the target's E-order, keeping the old tuple
  fixed, with the prescribed comparison on every boundary query of size at most κ.
- excerpt: aec.tex 4782 "Apply Lemma 6.4 to the chosen boundary parameter set, keeping the old
  tuple fixed. The underlying E-order need not be well-ordered, so use its padded-order clause with
  the coherent locally possible prescriptions on every bounded subset. For each bounded desired
  test size, closure under the full profile-count recursion in that lemma supplies a placement in
  an enlargement of this E-order realizing all prescriptions through that size."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum
  `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with
  `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility
  `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at
  the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`,
  and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier
  steps of the same proof. The local possibility of `infra_12_2_fw_local` is taken as the
  hypothesis (it is that step's output). Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into
  `infra_12_2_pad_levels`, `infra_12_2_pad_local`, `infra_12_2_pad_compact`, `infra_12_2_pad_match`
  and the assembly below; the tiled presentation `pX` of the source (the output of
  `infra_12_2_fw_present` for X) is added as a hypothesis, so that the source's diagrams are read
  in the same E-order.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_fw_pad (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) (htop : (Finset.univ : Finset (Fin n)) ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (σ' : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ'), d.IsAt μ →
        d.IsRationallyTiledAt μ → d.HasTopOnlyTile htop μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ (pY : TiledPresentation Tm d PY) (_pX : TiledPresentation Tm d PX)
          {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
        ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
          (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
        (∀ {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
          (X.vertex s.val).carrier), #((α ⊕ β) ⊕ γ) < μ →
          ∃ c : β → (Y.vertex Finset.univ).carrier,
            ∀ (σ : Cardinal.{u}) (hσ : #((α ⊕ β) ⊕ γ) ≤ σ) (_hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (Sum.elim (Sum.elim a v) (fun i => X.le (Finset.subset_univ _) (occ i).2))
                (Sum.elim (Sum.elim b c) (fun i =>
                  Y.le (Finset.subset_univ _)
                    (h.onFace (occ i).1.val (occ i).1.property (occ i).2)))) →
        ∀ κ < μ, ∃ (Jstar : Type u) (_ : LinearOrder Jstar) (_ : Nonempty Jstar)
            (incl : d.Vertex Finset.univ ↪o Jstar)
            (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
            (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) ∧
            PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar κ := by
  classical
  obtain ⟨T, hT, hTμ⟩ := infra_12_2_pad_levels K SD
  refine ⟨T, hT, ?_⟩
  intro μ hμ σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu h hPt pY pX α β a b ha hab v hv rb hrb
    hloc κ hκ
  obtain ⟨hls, hμ0, ht, hrec⟩ := hTμ μ hμ
  choose repX hrepX using fun x : (X.vertex Finset.univ).carrier =>
    Tm.E.realize_surjective (pX.iso Finset.univ x)
  choose repB hrepB using fun o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
    (X.vertex s.val).carrier) =>
    Tm.E.realize_surjective (pY.iso Finset.univ (Y.le (Finset.subset_univ _)
      (h.onFace o.1.val o.1.property o.2)))
  let rep := Sum.elim repB rb
  let src : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) ⊕ α →
      (X.vertex Finset.univ).carrier := Sum.elim (fun o => X.le (Finset.subset_univ _) o.2) a
  have hζμ : #(α ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le ha hv
  let σ : Cardinal.{u} := max #(α ⊕ β) aleph0
  let bb : Cardinal.{u} := max (ls K) aleph0
  let κ' : Cardinal.{u} := max (max (max κ #α) σ) bb
  have hσμ : σ < μ := max_lt hζμ hμ0
  have hbbμ : bb < μ := max_lt hls hμ0
  have hκ'μ : κ' < μ := max_lt (max_lt (max_lt hκ ha) hσμ) hbbμ
  have hσκ' : σ ≤ κ' := le_max_of_le_left (le_max_right _ _)
  have hbbκ' : bb ≤ κ' := le_max_right _ _
  have hκ'inf : aleph0 ≤ κ' := (le_max_right _ _).trans hσκ'
  have hlab : #Tm.E.lab ≤ κ' :=
    (Tm.E.lab_small.trans Tm.E.ell_eq.le).trans ((le_max_left _ _).trans hbbκ')
  have hclosed : infra69PadRecursion σ bb κ' (Order.succ σ).ord < μ :=
    hrec σ κ' (le_max_right _ _) hσμ hκ'μ
  obtain ⟨P, hP⟩ := infra_12_2_pad_compact Tm.E SD rep (fun x => repX (src x))
    (fun i => repX (Sum.elim a v i)) σ bb κ' (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
    hσκ' hbbκ' hlab (fun {β'} hβ' p => infra_12_2_pad_local K D SD Tm d X Y PX PY h pX pY a v
      repX hrepX rep
      (fun o => hrepB o) b rb hrb (fun i => rfl) μ hμ0 ht hls hdcard hloc p (by
      rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμ0.le hζμ (hβ'.trans_lt hclosed)))
  have : Nonempty P.J := ⟨P.f (Classical.arbitrary _)⟩
  -- the old coordinates are realized at their old values (aec.tex 4782 "keeping the old tuple
  -- fixed")
  have hακ' : #α ≤ κ' := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hold : ∀ i, Tm.E.realize (P.z (Sum.inl i)) = Tm.E.realize (SupportTerm.along P.f (rb i))
    := by
    intro i
    have H := hP hακ' (Sum.inr : α → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      (X.vertex s.val).carrier) ⊕ α)
    exact OrderPresentation.NatDiagAll.realize_eq H (c₁ := Sum.inl (Sum.inl i)) (c₂ :=
      Sum.inr i) rfl
  let zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity P.J :=
    Sum.elim (fun i => SupportTerm.along P.f (rb i)) (fun j => P.z (Sum.inr j))
  refine ⟨P.J, inferInstance, inferInstance, P.f, zStar, fun i => rfl, ?_⟩
  refine infra_12_2_pad_match K D SD Tm d X Y PX PY h pX pY a v repX hrepX rep (fun o => hrepB o)
    μ P.f zStar κ ?_
  intro γ occ hγ hγμ
  let p : γ ⊕ α → (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) ⊕ α :=
    Sum.elim (fun j => Sum.inl (occ j)) Sum.inr
  have hp : #(γ ⊕ α) ≤ κ' := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hγ.trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
      hακ').trans
      (add_eq_self hκ'inf).le
  have H := (Tm.E.natPlacementRel SD).reindex _ _
    (Sum.map id Sum.inl : (α ⊕ β) ⊕ γ → (α ⊕ β) ⊕ (γ ⊕ α)) (hP hp p)
  have hR : (fun c => Sum.elim (fun i => repX (Sum.elim a v i)) (fun j => repX (src (p j)))
      (Sum.map id Sum.inl c)) = Sum.elim (fun i => repX (Sum.elim a v i))
        (fun j => repX (X.le (Finset.subset_univ _) (occ j).2)) := by
    funext c; rcases c with c | c <;> rfl
  have hL : ∀ c, Tm.E.realize (Sum.elim zStar (fun j =>
    SupportTerm.along P.f (rep (Sum.inl (occ j)))) c) =
      Tm.E.realize (P.joint (fun j => rep (p j)) (Sum.map id Sum.inl c)) := by
    rintro ((i | j) | g)
    · exact (hold i).symm
    · rfl
    · rfl
  exact (Tm.E.natPlacementRel SD).trans _ _ _
    (OrderPresentation.NatDiagAll.of_realize_eq _ _ hL) (hR ▸ H)

end
end AEC
