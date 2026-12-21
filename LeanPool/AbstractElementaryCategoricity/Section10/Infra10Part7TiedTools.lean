/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Theorem713Products

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:355-356
- step: The base-change identity in Proposition 6.12 therefore says that x_j has product with Z
  over M₀.
- excerpt: Binary products are symmetric and associative.
- note: two formal consequences of Proposition 6.12 for bounded types at one level, used to move
  the test `Z` past a point of a product:
  * `infra_10_7_product_unique`: `p ⊗ q` depends only on the Galois type of `p` (independence
    of choices);
  * `infra_10_7_product_exchange`: from `a ⊗ p`, `(a ⊗ p) ⊗ z` and `a ⊗ z`, the same joint is
    `(a ⊗ z) ⊗ p` (symmetry of `p ⊗ z` and associativity twice).
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- **Independence of the product from the realization of the first factor.** -/
theorem infra_10_7_product_unique
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hrec : μ ∈ recursionClosedLevels P σ) (hσμ : Order.succ σ ≤ μ)
    {A : P.scheme.Object μ hμ}
    (l l' q j j' : TupleOver K oneVertexShape P.scheme hμ A)
    (el : l.idx ≃ l'.idx) (e : l.idx ⊕ q.idx ≃ j.idx) (e' : l'.idx ⊕ q.idx ≃ j'.idx)
    (hl' : l'.ν = μ) (hlν : l.ν = μ) (hq : q.ν = μ) (hj : j.ν = μ) (hj' : j'.ν = μ)
    (hlσ : #l.idx ≤ σ) (hqσ : #q.idx ≤ σ)
    (hL : SameGaloisType l l' el (Equiv.refl _))
    (h : IsProductTied l q j e) (h' : IsProductTied l' q j' e') :
    SameGaloisType j j' e.symm ((Equiv.sumCongr el (Equiv.refl q.idx)).trans e').symm := by
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h'
  have hS' : SameGaloisType l' x (Equiv.refl _) ex.symm := by
    have h := infra_612_sameGalois_trans_equiv hS ex.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  have hX := infra_612_galois_trans_cross_level_of_base_end P σ hσ hμ hrec hσμ A l l' x el
    ex.symm hlσ hl' (Or.inl hlν) hL hS'
  have h'' : IsProductTied l q j' ((Equiv.sumCongr el (Equiv.refl q.idx)).trans e') := by
    refine ⟨x, el.trans ex, by simpa using hX, y, ey, hT, ?_⟩
    have heq : ((Equiv.sumCongr el (Equiv.refl q.idx)).trans e').symm.trans
        (Equiv.sumCongr (el.trans ex) ey) = e'.symm.trans (Equiv.sumCongr ex ey) := by
      ext k
      rcases hk : e'.symm k with a | b <;> simp [hk]
    rw [heq]
    exact hJ
  exact infra_612_tied_indep_level_joints P σ hσ hμ hrec hσμ l q hq hlσ hqσ j j' e _ h h'' hj hj'

/-- **Exchange.** If `ap = a ⊗ p`, `J = ap ⊗ z` and `az = a ⊗ z` (all at the level), then
`J = az ⊗ p`, with the evident identification of coordinates. -/
theorem infra_10_7_product_exchange
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hrec : μ ∈ recursionClosedLevels P σ) (hσμ : Order.succ σ ≤ μ)
    (h0 : μ ∈ recursionClosedLevels P ℵ₀)
    {A : P.scheme.Object μ hμ}
    (a p z ap az J : TupleOver K oneVertexShape P.scheme hμ A)
    (e1 : a.idx ⊕ p.idx ≃ ap.idx) (e2 : ap.idx ⊕ z.idx ≃ J.idx) (e3 : a.idx ⊕ z.idx ≃ az.idx)
    (e4 : az.idx ⊕ p.idx ≃ J.idx)
    (ha : a.ν = μ) (hp : p.ν = μ) (hz : z.ν = μ) (hap : ap.ν = μ) (haz : az.ν = μ)
    (hJ : J.ν = μ) (haσ : #a.idx ≤ σ) (hpσ : #p.idx ≤ σ) (hzσ : #z.idx ≤ σ)
    (h4a : ∀ i, e4 (Sum.inl (e3 (Sum.inl i))) = e2 (Sum.inl (e1 (Sum.inl i))))
    (h4z : ∀ t, e4 (Sum.inl (e3 (Sum.inr t))) = e2 (Sum.inr t))
    (h4p : ∀ s, e4 (Sum.inr s) = e2 (Sum.inl (e1 (Sum.inr s))))
    (h1 : IsProductTied a p ap e1) (h2 : IsProductTied ap z J e2)
    (h3 : IsProductTied a z az e3) : IsProductTied az p J e4 := by
  classical
  have hσlt : σ < μ := (Order.lt_succ σ).trans_le hσμ
  have hsum2 : ∀ {U V : Type u}, #U ≤ σ → #V ≤ σ → #(U ⊕ V) ≤ σ := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hσ hU hV
  have hapσ : #ap.idx ≤ σ := (Cardinal.mk_congr e1).symm.trans_le (hsum2 haσ hpσ)
  have hazσ : #az.idx ≤ σ := (Cardinal.mk_congr e3).symm.trans_le (hsum2 haσ hzσ)
  have hJσ : #J.idx ≤ σ := (Cardinal.mk_congr e2).symm.trans_le (hsum2 hapσ hzσ)
  -- `p ⊗ z`, also read as `z ⊗ p` by symmetry
  obtain ⟨pz, epz, hpz, hpzν⟩ := infra_713_tied_exists_level P σ hσ hμ hrec hσμ p z hp hz hzσ
  obtain ⟨zp, ezp, hzp, hzpν⟩ := infra_713_tied_exists_level P σ hσ hμ hrec hσμ z p hz hp hpσ
  have hpzσ : #pz.idx ≤ σ := (Cardinal.mk_congr epz).symm.trans_le (hsum2 hpσ hzσ)
  have hsym := infra_612_tied_symm_level_joints P σ hσ hμ hrec hσμ p z hp hz hpσ hzσ pz zp
    epz ezp hpz hzp hpzν hzpν
  let g0 : pz.idx ≃ zp.idx := epz.symm.trans ((Equiv.sumComm _ _).symm.trans ezp)
  have hg0 : SameGaloisType pz zp g0 (Equiv.refl _) := by
    have := infra_612_sameGalois_trans_equiv hsym ((Equiv.sumComm _ _).symm.trans ezp)
    refine infra_712u_sg_congr_right (infra_712_sg_congr_left this (fun t => rfl)) (fun t => ?_)
    simp
  have hzp' : IsProductTied z p pz ((Equiv.sumComm _ _).trans epz) := by
    have R := infra_713_productTied_congr_joint σ hσ hrec hσμ ezp g0 hg0 hpzν hzpν hpzσ hzp
    refine infra_713_productTied_congr_e R (fun t => ?_)
    rcases t with t | t <;> simp [g0]
  -- `a ⊗ (p ⊗ z)` and `(a ⊗ z) ⊗ p`
  obtain ⟨j2, e2', hj2, hj2ν⟩ :=
    infra_713_tied_exists_level P σ hσ hμ hrec hσμ a pz ha hpzν hpzσ
  obtain ⟨j3, e3', hj3, hj3ν⟩ :=
    infra_713_tied_exists_level P σ hσ hμ hrec hσμ az p haz hp hpσ
  have A1 := infra_612_tied_assoc_level_joints P σ hσ hμ hrec hσμ a p z ha hp hz haσ hpσ hzσ
    ap pz J j2 e1 epz e2 e2' h1 h2 hpz hj2 hap hpzν hJ hj2ν
  have A2 := infra_612_tied_assoc_level_joints P σ hσ hμ hrec hσμ a z p ha hz hp haσ hzσ hpσ
    az pz j3 j2 e3 ((Equiv.sumComm _ _).trans epz) e3' e2' h3 hj3 hzp' hj2 haz hpzν hj3ν hj2ν
  let EJ : J.idx ≃ a.idx ⊕ (p.idx ⊕ z.idx) :=
    e2.symm.trans ((Equiv.sumCongr e1.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  let E2 : j2.idx ≃ a.idx ⊕ (p.idx ⊕ z.idx) :=
    e2'.symm.trans (Equiv.sumCongr (Equiv.refl _) epz.symm)
  let E3 : j3.idx ≃ a.idx ⊕ (p.idx ⊕ z.idx) :=
    (e3'.symm.trans ((Equiv.sumCongr e3.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))
  have A2' : SameGaloisType j3 j2 E3 E2 := by
    have := infra_612_sameGalois_trans_equiv A2
      (Equiv.sumCongr (Equiv.refl a.idx) (Equiv.sumComm z.idx p.idx))
    refine infra_712u_sg_congr_right this (fun t => ?_)
    change (Equiv.sumCongr (Equiv.refl a.idx) (Equiv.sumComm z.idx p.idx))
        ((Equiv.sumCongr (Equiv.refl a.idx) ((Equiv.sumComm z.idx p.idx).trans epz).symm)
          (e2'.symm t)) =
      (Equiv.sumCongr (Equiv.refl a.idx) epz.symm) (e2'.symm t)
    rcases e2'.symm t with u | u
    · rfl
    · change Sum.inr ((Equiv.sumComm z.idx p.idx)
          (((Equiv.sumComm z.idx p.idx).trans epz).symm u)) = Sum.inr (epz.symm u)
      congr 1
      simp
  have T : SameGaloisType J j3 EJ E3 :=
    infra_712_trans_level P hμ h0 EJ E2 E3 hJ hj2ν hj3ν A1 A2'.symm
  let g : J.idx ≃ j3.idx := EJ.trans E3.symm
  have hg : SameGaloisType J j3 g (Equiv.refl _) := by
    have := infra_612_sameGalois_trans_equiv T E3.symm
    refine infra_712u_sg_congr_right this (fun t => ?_)
    simp
  have R := infra_713_productTied_congr_joint σ hσ hrec hσμ e3' g hg hJ hj3ν hJσ hj3
  refine infra_713_productTied_congr_e R (fun t => ?_)
  change g.symm (e3' t) = e4 t
  rw [Equiv.symm_apply_eq]
  rcases t with u | s
  · obtain ⟨w, rfl⟩ := e3.surjective u
    rcases w with i | t
    · rw [h4a]
      simp [g, EJ, E3]
    · rw [h4z]
      simp [g, EJ, E3]
  · rw [h4p]
    simp [g, EJ, E3]

end
end AEC
