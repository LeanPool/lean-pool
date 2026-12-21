/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftProj
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sCfProjectMixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sFiniteBaseChangeMixed

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the mixed-level reading of the first assertion's products: the finite projections of a tied
  free lift from level `μ` to a larger level `μ'` are tied finite products of the projections of
  the factors
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types. Applying witnessed uniqueness at the receiving base proves the first assertion, including
  its mixed-level interpretation."
- proof: as `infra_713s_lift_proj`: the projections are tied free lifts
  (`infra_713s_cf_project_mixed`); the product of product independence, read on a level copy at `μ`
  (`infra_713s_finite_to_level`), base-changes to the receiving base at `μ'`
  (`infra_713s_finite_base_change_mixed`, aec.tex 2733 "(p ⊗ q)^B = p_B ⊗ q^B").
- note: interpretation (not a repair): the mixed-level form of `infra_713s_lift_proj`, piece of
  `infra_713s_cont_whole`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Tied freeness depends on the lower type only through its Galois type (mixed levels; the
mixed form of `infra_713s_tiedFree_base_sameGalois`). -/
theorem infra_713s_tiedFree_base_sameGalois_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {hμ : μ ∈ W.eligible} {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (p p' : TupleOver K S W hν A) (hlt : #p.idx < ν) (e : p'.idx ≃ p.idx)
    (hS : SameGaloisType p' p e (Equiv.refl _))
    (r : TupleOver K S W hμ B) (er : p.idx ≃ r.idx)
    (hT : General.IsTiedFreeMixed f p r er) : General.IsTiedFreeMixed f p' r (e.trans er) := by
  have H := infra_79s_tiedFreeMixed_left_congr f er e hT (q' := p')
    (fun {β} Z hβ => by
      have hs : #(p.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlt hβ
      have D := infra_79s_diagramEq_of_sameGalois hS Z
        (infra_79s_lt_host p' (alignJoint e (typeJoint (p := p') Z)) hs)
        (infra_79s_lt_host p (alignJoint (Equiv.refl _) (typeJoint (p := p) Z)) hs)
      refine infra_79s_dEq_transport D (Equiv.sumCongr e (Equiv.refl β)) ?_ ?_
      · rintro (k | x)
        · change typeJoint (p := p') Z (Sum.inl k) = typeJoint (p := p') Z (Sum.inl (e.symm (e k)))
          rw [Equiv.symm_apply_apply]
        · rfl
      · rintro (k | x) <;> rfl)
  exact H

/-- **Finite products from tied free factor and selection lifts across levels** (mixed form of
`infra_713s_pi_core`). -/
theorem infra_713s_pi_core_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ μ', μ ∈ T → μ' ∈ T → ∀ (hμ : μ ∈ W.eligible) (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
      ∀ (X : W.Object μ hμ)
        (L : TupleList W hμ X) [L.FiniteEach],
        General.ProductIndependentTied L →
        ∀ (B : W.Object μ' hμ')
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
          (_hf : W.permitted (X := X) (Y := B) f)
          (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
          ∀ (qs : Fin n → TupleOver K S W hμ' B) (es : ∀ s, L.indexAt (ix s) ≃ (qs s).idx),
            (∀ s, (qs s).ν = μ') →
            (∀ s, General.IsTiedFreeMixed f (L.one (ix s)) (qs s) (es s)) →
          ∀ (qJ : TupleOver K S W hμ' B) (eJ : (Σ s, L.indexAt (ix s)) ≃ qJ.idx),
            qJ.ν = μ' → General.IsTiedFreeMixed f (L.subConcat n ix) qJ eJ →
            General.IsFiniteProductTied n qs qJ ((Equiv.sigmaCongrRight es).symm.trans eJ) := by
  classical
  obtain ⟨T2, h2, Hbc⟩ := infra_713s_finite_base_change_mixed W hW T5 hT5
  refine ⟨T2, h2, ?_⟩
  intro μ μ' m2 m2' hμ hμ' hle X L _ hPI B f hf n ix hinj qs es hqs hTs qJ eJ hqJ hTJ
  have h0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hfin : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
  -- the product over `X`, read on a level copy
  obtain ⟨joint0, E0, hF0, hS0⟩ := hPI n ix hinj
  have hfS : Finite (Σ s : Fin n, L.indexAt (ix s)) := inferInstance
  have hfJ0 : Finite joint0.idx := Finite.of_equiv (Σ s : Fin n, L.indexAt (ix s)) E0
  obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ := infra_713s_level_copy hW joint0
    ((Cardinal.lt_aleph0_of_finite _).le.trans h0)
  have hQ1 := infra_713s_sameGalois_pull hr0 hR0 hS0.symm
  have hlev0 := infra_713s_finite_to_level hW n (fun s => L.one (ix s)) hfin joint0 E0 hF0
    joint0' eJ0 r0 hr0 hR0
  have hQ2 : SameGaloisType joint0' (L.subConcat n ix) (eJ0.trans E0.symm) (Equiv.refl _) :=
    infra_713s_sg_congr (infra_612s_sameGalois_trans_equiv hQ1 E0.symm)
      (Equiv.ext fun t => rfl) (Equiv.ext fun t => E0.symm_apply_apply t)
  have hsub : #(L.subConcat n ix).idx < μ :=
    (Cardinal.lt_aleph0_of_finite (Σ s : Fin n, L.indexAt (ix s))).trans_le h0
  have hTJ' := infra_713s_tiedFree_base_sameGalois_mixed f (L.subConcat n ix) joint0' hsub
    (eJ0.trans E0.symm) hQ2 _ _ hTJ
  have H := Hbc μ μ' m2 m2' hμ hμ' hle f hf n (fun s => L.one (ix s)) (fun s => ⟨rfl, hfin s⟩)
    joint0' (E0.trans eJ0.symm) hJ0ν hlev0 qs es hqs hTs qJ _ hqJ hTJ'
  have hE : (Equiv.sigmaCongrRight es).symm.trans
      ((E0.trans eJ0.symm).trans ((eJ0.trans E0.symm).trans eJ)) =
      (Equiv.sigmaCongrRight es).symm.trans eJ := by
    ext t
    change eJ (E0.symm (eJ0 (eJ0.symm (E0 _)))) = eJ _
    exact congrArg eJ ((congrArg E0.symm (eJ0.apply_symm_apply _)).trans (E0.symm_apply_apply _))
  exact hE ▸ H.toPlain n _ _ _

/-- **The finite projections of a tied free lift across levels are tied finite products.** -/
theorem infra_713s_lift_proj_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ μ', μ ∈ T → μ' ∈ T → ∀ (hμ : μ ∈ W.eligible) (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
      ∀ (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ' hμ')
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (_hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ' B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFreeMixed f L.whole q eq → q.ν = μ' →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K S W hμ' B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, Hcf⟩ := infra_713s_cf_project_mixed W hW T5 hT5
  obtain ⟨T2, h2, Hpi⟩ := infra_713s_pi_core_mixed W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ μ' ⟨m1, m2⟩ ⟨n1, n2⟩ hμ hμ' hle X L _ _ _ hPI hS B f hf q eq htied hqν n ix hinj
  -- the projections of `q` are tied free lifts of the factors and of the selection
  have hTs : ∀ s, General.IsTiedFreeMixed f (L.one (ix s))
      (q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (Equiv.refl _) := fun s =>
    Hcf μ μ' m1 n1 hμ hμ' hle f hf L.whole q eq rfl hS hqν htied
      (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i)) sigma_mk_injective
  have hTJ : General.IsTiedFreeMixed f (L.subConcat n ix)
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) :=
    Hcf μ μ' m1 n1 hμ hμ' hle f hf L.whole q eq rfl hS hqν htied _
      (infra_713s_sel_injective ix hinj)
  exact ⟨_, _, Hpi μ μ' m2 n2 hμ hμ' hle X L hPI B f hf n ix hinj
    (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (fun s => Equiv.refl _)
    (fun s => hqν) hTs
    (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) hqν hTJ,
    infra_713s_sg_congr (SameGaloisType.refl _) (Equiv.ext fun t => rfl) rfl⟩

end
end AEC
