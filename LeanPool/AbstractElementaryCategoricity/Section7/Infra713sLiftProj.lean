/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sCfProject
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sToLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sFiniteBaseChange

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: The finite projections of a tied-free lift are tied finite products (Prop 6.12).
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types."
- note: piece of `infra_713s_lift`. Any-scheme port of `infra_713_lift_pi_permitted`
  (`AEC/Section7/Theorem713.lean`): the projections of `q` to the factors and to the selection are
  tied free lifts (`infra_713s_cf_project`, "the finite projections of a free lift are the free
  lifts
  of the finite projections"); the product given by product independence is read on a level copy
  (`infra_713s_finite_to_level`), and base change of level finite products
  (`infra_713s_finite_base_change`, Proposition 6.12 "(p ⊗ q)^B = p_B ⊗ q^B") makes the projection
  of `q` the product of the factor projections. Label: interpretation (not a REPAIR OF ENGLISH
  PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Tied freeness depends on the lower type only through its Galois type (one level, any
scheme; port of `infra_712u_tiedFree_base_sameGalois`). -/
theorem infra_713s_tiedFree_base_sameGalois {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (p p' : TupleOver K S W hμ A) (hlt : #p.idx < μ) (e : p'.idx ≃ p.idx)
    (hS : SameGaloisType p' p e (Equiv.refl _))
    (r : TupleOver K S W hμ B) (er : p.idx ≃ r.idx)
    (hT : General.IsTiedFree f p r er) : General.IsTiedFree f p' r (e.trans er) := by
  have hT' : General.IsTiedFreeMixed f p r er := hT
  have H := infra_79s_tiedFreeMixed_left_congr f er e hT' (q' := p')
    (fun {β} Z hβ => by
      have hs : #(p.idx ⊕ β) < μ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hlt hβ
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

/-- The coordinates of an injective selection embed into the whole list. -/
theorem infra_713s_sel_injective {δ : Type u} {I : δ → Type u} {n : ℕ} (ix : Fin n → δ)
    (hinj : Function.Injective ix) :
    Function.Injective (fun p : Σ s : Fin n, I (ix s) => (⟨ix p.1, p.2⟩ : Σ i, I i)) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  obtain rfl := hinj h1
  simp only [heq_eq_eq] at h2
  subst h2; rfl

/-- **Finite products from tied free factor and selection lifts (any scheme; port of
`infra_713_pi_core`).** For a PI list over `X` and an injective selection `ix`, if `qs s` are tied
free lifts of the factors `L.one (ix s)` and `qJ` one of the selection `L.subConcat n ix` along a
permitted `f : X → B` (all at the level), then `qJ` is the finite tied product of the `qs s`. -/
theorem infra_713s_pi_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [L.FiniteEach],
        General.ProductIndependentTied L →
        ∀ (B : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
          (_hf : W.permitted (X := X) (Y := B) f)
          (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
          ∀ (qs : Fin n → TupleOver K S W hμ B) (es : ∀ s, L.indexAt (ix s) ≃ (qs s).idx),
            (∀ s, (qs s).ν = μ) → (∀ s, General.IsTiedFree f (L.one (ix s)) (qs s) (es s)) →
          ∀ (qJ : TupleOver K S W hμ B) (eJ : (Σ s, L.indexAt (ix s)) ≃ qJ.idx),
            qJ.ν = μ → General.IsTiedFree f (L.subConcat n ix) qJ eJ →
            General.IsFiniteProductTied n qs qJ ((Equiv.sigmaCongrRight es).symm.trans eJ) := by
  classical
  obtain ⟨T2, h2, Hbc⟩ := infra_713s_finite_base_change W hW T5 hT5
  refine ⟨T2, h2, ?_⟩
  intro μ m2 hμ X L _ hPI B f hf n ix hinj qs es hqs hTs qJ eJ hqJ hTJ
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
  have hTJ' := infra_713s_tiedFree_base_sameGalois f (L.subConcat n ix) joint0' hsub
    (eJ0.trans E0.symm) hQ2 _ _ hTJ
  have H := Hbc μ m2 hμ f hf n (fun s => L.one (ix s)) (fun s => ⟨rfl, hfin s⟩) joint0'
    (E0.trans eJ0.symm) hJ0ν hlev0 qs es hqs hTs qJ _ hqJ hTJ'
  have hE : (Equiv.sigmaCongrRight es).symm.trans
      ((E0.trans eJ0.symm).trans ((eJ0.trans E0.symm).trans eJ)) =
      (Equiv.sigmaCongrRight es).symm.trans eJ := by
    ext t
    change eJ (E0.symm (eJ0 (eJ0.symm (E0 _)))) = eJ _
    exact congrArg eJ ((congrArg E0.symm (eJ0.apply_symm_apply _)).trans (E0.symm_apply_apply _))
  exact hE ▸ H.toPlain n _ _ _

/-- The finite projections of a tied-free lift are tied finite products (Prop 6.12). -/
theorem infra_713s_lift_proj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (_hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K S W hμ B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, Hcf⟩ := infra_713s_cf_project W hW T5 hT5
  obtain ⟨T2, h2, Hpi⟩ := infra_713s_pi_core W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hS B f hf q eq htied hqν n ix hinj
  -- the projections of `q` are tied free lifts of the factors and of the selection
  have hTs : ∀ s, General.IsTiedFree f (L.one (ix s))
      (q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (Equiv.refl _) := fun s =>
    Hcf μ m1 hμ f hf L.whole q eq rfl hS hqν htied
      (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i)) sigma_mk_injective
  have hTJ : General.IsTiedFree f (L.subConcat n ix)
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) :=
    Hcf μ m1 hμ f hf L.whole q eq rfl hS hqν htied _ (infra_713s_sel_injective ix hinj)
  exact ⟨_, _, Hpi μ m2 hμ X L hPI B f hf n ix hinj
    (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (fun s => Equiv.refl _)
    (fun s => hqν) hTs
    (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1,
      p.2⟩)) (Equiv.refl _) hqν hTJ, infra_713s_sg_congr (SameGaloisType.refl _)
        (Equiv.ext fun t => rfl) rfl⟩

end
end AEC
