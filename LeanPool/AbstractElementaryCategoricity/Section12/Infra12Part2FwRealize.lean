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
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6Remaining
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2RlLayout
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2RlBound
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2RlMatch

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:488-492
- step: (f7) realization: a placement with the prescribed comparison on every bounded query,
  retaining the old tuple whose representations avoid an unoccupied convex strip of cardinality µ
  in the top-only tile, is realized by Lemma 12.6 by a tuple of the actual target top satisfying
  (15) for the larger tuple.
- excerpt: aec.tex 4784 "Apply Lemma 12.6 to this substrip. It realizes the placed comparison by a
  tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15) for the larger tuple. This
  completes the forward step."
- note: Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_2_rl_layout`,
  `infra_12_2_rl_bound`, `infra_12_2_rl_match`; the assembly below is proved: take the boundary
  layout (representing terms of the boundary occurrences, outside the top-only tile, hence outside
  the strip), its testing bound g from Lemma 12.5, apply Lemma 12.6 (`infra_12_6_remaining` at g)
  to the strip with the old coordinates retained, and read the realized tuple in the target top.
  REPAIR OF STUB DECOMPOSITION (Dec 15): the stub also takes `d.IsRationallyTiledAt μ` (output of
  `infra_12_2_fw_datum` in the same proof, needed to read the layout as Lemma 12.5's) and
  `CategoricalUnbounded K` (a standing hypothesis of Theorem 12.2's proof); no paper hypothesis
  added. Original note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of
  `infra_12_2_act_forward` (tiled datum `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present`
  with `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility
  `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at
  the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`,
  and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier
  steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_fw_realize (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (SD : StableDiagram K) (Tm : PointedOrderTemplate D) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (σ' : ActiveLabel L ↪ ℕ)
        (htop : (Finset.univ : Finset (Fin n)) ∈ L) (d : TiledOrders Tm.J₀ σ'),
        d.IsRationallyTiledAt μ → #(d.Vertex Finset.univ) = μ →
      ∀ (X Y : GeometricSystem K n L) (_PX : X.IsPointed D) (PY : Y.IsPointed D)
        (h : PrescribedBoundaryIso K X Y) (pY : TiledPresentation Tm d PY)
        {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
        (b : α → (Y.vertex Finset.univ).carrier) (v : β → (X.vertex Finset.univ).carrier),
        #α < μ → #β < μ →
      ∀ rb : α → SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
        (∀ i, Tm.E.realize (rb i) = pY.iso Finset.univ (b i)) →
      ∀ V : Set (d.Vertex Finset.univ), V.OrdConnected → #V = μ →
        (∀ p ∈ V, d.tileOf p.val = some (topSlot σ' htop)) → (∀ i k, (rb i).pos k ∉ V) →
      ∀ {Jstar : Type u} [LinearOrder Jstar] [Nonempty Jstar] (incl : d.Vertex Finset.univ ↪o Jstar)
        (zStar : α ⊕ β → SupportTerm Tm.E.lab Tm.E.arity Jstar),
        (∀ i, zStar (Sum.inl i) = SupportTerm.along incl (rb i)) →
        PlacedMatch SD h μ Tm.E incl (pY.iso Finset.univ) (Sum.elim a v) zStar μ →
        ∃ w : β → (Y.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
  classical
  obtain ⟨g, T1, hT1, hbound⟩ := infra_12_2_rl_bound K D SD Tm
  obtain ⟨T2, hT2, h126⟩ := infra_12_6_remaining K Tm.E SD g
  refine ⟨eligibleTail (T1 ∩ T2) (Order.succ aleph0), (hT1.inter hT2).tail _, ?_⟩
  rintro μ ⟨⟨hμ1, hμ2⟩, hμω⟩ n L σ' htop d hdRat hdcard X Y PX PY h pY α β a b v ha hb rb hrb
    V hVc hVcard hVtop hrbV Jstar _ _ incl zStar hold hpl
  have hω : aleph0 < μ := Order.succ_le_iff.mp hμω
  obtain ⟨q0, hq0, hq0top⟩ := infra_12_2_rl_layout Tm htop d h pY
  have hq0V : ∀ o k, (q0 o).pos k ∉ V := fun o k hk => hq0top o k (hVtop _ hk)
  have hLTB : LayoutTestingBound K Tm.E SD q0 μ g :=
    hbound μ hμ1 σ' d hdRat hdcard X Y PY h pY q0 hq0
  have hσ : #(α ⊕ β) < μ := by
    rw [Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact add_lt_of_lt hω.le ha hb
  obtain ⟨z, hzold, hz⟩ := h126 μ hμ2 (J := d.Vertex Finset.univ) (Jstar :=
    Jstar) incl V hdcard hVc hVcard q0 hq0V hLTB #(α ⊕ β) le_rfl hσ
    zStar (Set.range Sum.inl) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨rb i, hrbV i, hold i⟩)
  exact ⟨_, infra_12_2_rl_match SD Tm d h pY μ hω a b v rb hrb incl zStar hpl q0 hq0 z
    (fun i => (hzold _ ⟨i, rfl⟩).symm.trans (hold i)) hz⟩

end
end AEC
